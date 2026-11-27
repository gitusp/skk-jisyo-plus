#!/usr/bin/env python3
"""実文の語彙で辞書の抜けを調べ、読みを組み立てる。外部パッケージは不要。

scan   : 日本語版 Wikipedia のダンプ（展開済み XML を標準入力）から、記事ごとに
         漢字・カタカナの連なりと送り仮名入りの連結語を取り出し、L が丸ごと持たない
         語の文書頻度を data/corpus.tsv に書く。
report : corpus.tsv の語のうち、L と plus で丸ごと引けない語を数え、多い順に示す。

  curl -sL https://dumps.wikimedia.org/jawiki/latest/jawiki-latest-pages-articles.xml.bz2 \\
    | bzip2 -dc | python3 corpus.py scan --l SKK-JISYO.L
  python3 corpus.py report --l SKK-JISYO.L --plus dist/skk-jisyo-plus.zip
"""
import argparse
import gzip
import html
import json
import multiprocessing as mp
import os
import re
import sys
import tempfile
import zipfile
import zlib
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent
KANA = re.compile(r"[ぁ-ゖー]+")
KANJI = re.compile(r"[一-龯々]")
NOMINAL = re.compile(r"[一-龯々〆ヵヶァ-ヺーぁ-ゖ]+")

# ---- 取り出し -------------------------------------------------------------
N = r"[一-龯々〆ヵヶァ-ヺー]"
RUN = re.compile(N + r"+")
# 引き継ぎ資料・取り扱い説明書・承認待ち・確認済み。助詞になりやすい仮名では切る。
OKURI = r"[ぁぃいぅうぇえぉおきぎくぐけげこごさざしじすずせぜそぞちぢっつづてどぬばぱびぴぶぷべぺぼぽまみむめゃゅょらりるれろん]"
TRAIL = r"[ちみりきぎけげえめれべじびい]"
OKU = re.compile(N + r"+(?:" + OKURI + r"{1,2}" + N + r"+)+" + TRAIL + r"?|" + N + r"+" + TRAIL)
NUMBER = re.compile(r"[0-9A-Za-z０-９Ａ-Ｚａ-ｚ]")


def clean(text):
    """wikitext から本文らしい部分を残す。"""
    text = re.sub(r"<!--.*?-->", "", text, flags=re.S)
    text = re.sub(r"<ref[^>]*/>", "", text)
    text = re.sub(r"<ref[^>]*>.*?</ref>", "", text, flags=re.S)
    for _ in range(3):
        text = re.sub(r"\{\{[^{}]*\}\}", "", text)
    text = re.sub(r"\{\|.*?\|\}", "", text, flags=re.S)
    text = re.sub(r"\[\[(?:ファイル|画像|File|Image|Category|カテゴリ):[^\]]*\]\]", "", text)
    text = re.sub(r"\[\[(?:[^\]|]*\|)?([^\]]*)\]\]", r"\1", text)
    text = re.sub(r"\[https?://\S+ ([^\]]*)\]", r"\1", text)
    return re.sub(r"<[^>]+>", "", text)


def tokens(text):
    """記事中の語の候補。数字・英字に続く「年以降」のような連なりは数えない。"""
    found = set()
    for pattern in (RUN, OKU):
        for m in pattern.finditer(text):
            word = m.group().lstrip("ー")
            if m.start() > 0 and NUMBER.match(text[m.start() - 1]):
                continue
            if 2 <= len(word) <= 14 and KANJI.search(word):
                found.add(word)
    return found


# ---- 辞書 -----------------------------------------------------------------
def read_dictionary(path):
    """SKK 辞書（gzip、配布 ZIP も可）の (読み, 表記) を返す。"""
    path = Path(path)
    data = path.read_bytes()
    if data[:2] == b"\x1f\x8b":
        data = gzip.decompress(data)
    if data[:2] == b"PK":
        # 配布 ZIP は同梱の辞書（plus と propernoun）をすべて読む。
        with zipfile.ZipFile(path) as archive:
            parts = [archive.read(n) for n in archive.namelist() if n.startswith("SKK-JISYO.")]
    else:
        parts = [data]
    for data in parts:
        yield from _entries(data)


def _entries(data):
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        text = data.decode("euc_jis_2004")
    for line in text.splitlines():
        if line.startswith(";") or " /" not in line or not line.endswith("/"):
            continue
        key, body = line.split(" /", 1)
        for item in body[:-1].split("/"):
            if item.startswith("["):
                break
            word = item.partition(";")[0]
            if word and not word.startswith("("):
                yield key, word


# ---- 読みの組み立て --------------------------------------------------------
VOICED = dict(zip("かきくけこさしすせそたちつてとはひふへほ", "がぎぐげござじずぜぞだぢづでどばびぶべぼ"))
SEMIVOICED = dict(zip("はひふへほ", "ぱぴぷぺぽ"))


def index(pairs):
    """表記 → 読みの集合。"""
    readings = defaultdict(set)
    for key, word in pairs:
        if KANA.fullmatch(key):
            readings[word].add(key)
    return readings


def positional(pairs, readings, maxlen=6):
    """読みの分かっている連結語から、部品が後ろに付くとき・前に付くときの読みを数える。
    例：人手不足 ひとでぶそく → 後部の「不足」は ぶそく。"""
    tail, head = defaultdict(Counter), defaultdict(Counter)
    for key, word in pairs:
        if len(word) < 3 or not KANA.fullmatch(key) or not NOMINAL.fullmatch(word):
            continue
        for cut in range(max(1, len(word) - maxlen), len(word)):
            left, right = word[:cut], word[cut:]
            if len(left) >= 2:
                for r in readings.get(left, ()):
                    if key.startswith(r) and len(key) > len(r):
                        tail[right][key[len(r):]] += 1
            if len(right) >= 2 and cut <= maxlen:
                for r in readings.get(right, ()):
                    if key.endswith(r) and len(key) > len(r):
                        head[left][key[:-len(r)]] += 1
    return tail, head


def variants(reading, position):
    """継ぎ目の音変化。後部の連濁（ふそく→ぶそく）、前部の促音化（いち→いっ）。"""
    out = {reading}
    if position > 0 and reading[0] in VOICED:
        out.add(VOICED[reading[0]] + reading[1:])
        if reading[0] in SEMIVOICED:
            out.add(SEMIVOICED[reading[0]] + reading[1:])
    if position == 0 and len(reading) >= 2 and reading[-1] in "つちくき":
        out.add(reading[:-1] + "っ")
    return out


def part_readings(part, position, readings, tail, head):
    """部品の読みと、その位置での割合。根拠が足りなければ空。"""
    stats = (tail if position else head).get(part)
    if stats and len(part) > 1 and part in readings:
        # 語の部品は、その語自身の読みに音変化を加えたものだけを認める。
        allowed = set().union(*(variants(r, position) for r in readings[part]))
        stats = Counter({r: c for r, c in stats.items() if r in allowed})
    if stats:
        # 1字の部品は読みが割れやすい（時：じ／どき、後：ご／あと）ので強い根拠を求める。
        total = sum(stats.values())
        ranked = stats.most_common()
        need, share = (10, 0.7) if len(part) == 1 else (3, 0.5)
        if total >= need and ranked[0][1] >= total * share:
            return [(r, c / total) for r, c in ranked if c >= total / 5][:2]
    known = readings.get(part, ())
    if len(part) > 1 and len(known) == 1:
        return [(next(iter(known)), 1.0)]
    return []   # 1字の部品と、読みの割れる語は位置ごとの実例が要る


def segmentations(word, readings, maxpieces=4, maxlen=10):
    """辞書の表記への分け方のうち、部品数が最少のもの。"""
    best = [None] * (len(word) + 1)
    best[0] = [()]
    for i in range(len(word)):
        for seg in best[i] or ():
            for j in range(i + 1, min(len(word), i + maxlen) + 1):
                piece = word[i:j]
                if piece not in readings and not (j - i == 1 and KANJI.match(piece)):
                    continue
                cand = seg + (piece,)
                if len(cand) > maxpieces:
                    continue
                if best[j] is None or len(cand) < len(best[j][0]):
                    best[j] = [cand]
                elif len(cand) == len(best[j][0]) and len(best[j]) < 8:
                    best[j].append(cand)
    return best[len(word)] or []


def compose(word, readings, tail, head):
    """word の読みと分け方。各部品の読みの割合の積が最も大きい分け方を使う。"""
    best = None
    for seg in segmentations(word, readings):
        if len(seg) < 2:
            continue
        options = [part_readings(p, i, readings, tail, head) for i, p in enumerate(seg)]
        if not all(options):
            continue
        score = 1.0
        for option in options:
            score *= option[0][1]
        rank = score, -sum(len(p) == 1 for p in seg)
        if best is None or rank > best[0]:
            out = [""]
            for option in options:
                out = [a + r for a in out for r, _ in option]
            best = rank, out[:4], seg
    return (best[1], best[2]) if best else ([], ())


# ---- scan -----------------------------------------------------------------
BUCKETS = 32


def worker(index_, known, work, queue, results):
    files = [gzip.open(work / f"{index_:02}-{b:02}.gz", "wt", encoding="utf-8", compresslevel=3)
             for b in range(BUCKETS)]
    docs = covered = uncovered = 0
    while True:
        batch = queue.get()
        if batch is None:
            break
        for raw in batch:
            docs += 1
            for word in tokens(clean(html.unescape(raw))):
                if word in known:
                    covered += 1
                else:
                    uncovered += 1
                    files[zlib.crc32(word.encode()) % BUCKETS].write(word + "\n")
    for f in files:
        f.close()
    results.put((docs, covered, uncovered))


def articles(stream):
    """MediaWiki XML の標準名前空間の本文を順に返す。"""
    ns, text, inside = None, [], False
    for line in stream:
        if inside:
            end = line.find("</text>")
            if end < 0:
                text.append(line)
                continue
            text.append(line[:end])
            inside = False
            if ns == "0":
                yield "".join(text)
            continue
        s = line.lstrip()
        if s.startswith("<ns>"):
            ns = s[4:s.find("</ns>")]
        elif s.startswith("<redirect"):
            ns = "redirect"
        elif s.startswith("<text") and not s.rstrip().endswith("/>"):
            body = s[s.find(">") + 1:]
            end = body.find("</text>")
            if end >= 0:
                if ns == "0":
                    yield body[:end]
            else:
                inside, text = True, [body]


def scan(args):
    known = {word for _, word in read_dictionary(args.l)}
    with tempfile.TemporaryDirectory(dir=args.work) as tmp:
        work = Path(tmp)
        ctx = mp.get_context("fork")
        queue, results = ctx.Queue(maxsize=args.workers * 4), ctx.Queue()
        procs = [ctx.Process(target=worker, args=(i, known, work, queue, results))
                 for i in range(args.workers)]
        for p in procs:
            p.start()
        batch, pages = [], 0
        for text in articles(sys.stdin):
            batch.append(text)
            pages += 1
            if len(batch) == 200:
                queue.put(batch)
                batch = []
                if pages % 100000 == 0:
                    print(f"{pages:,} 記事", file=sys.stderr, flush=True)
        queue.put(batch)
        for _ in procs:
            queue.put(None)
        totals = [sum(t) for t in zip(*(results.get() for _ in procs))]
        for p in procs:
            p.join()
        rows = []
        for b in range(BUCKETS):
            counts = Counter()
            for part in work.glob(f"*-{b:02}.gz"):
                with gzip.open(part, "rt", encoding="utf-8") as f:
                    counts.update(line.rstrip("\n") for line in f)
            rows.extend((w, c) for w, c in counts.items() if c >= args.min_df)
    rows.sort(key=lambda r: (-r[1], r[0]))
    with open(args.output, "w", encoding="utf-8", newline="\n") as f:
        f.write(f"# 日本語版 Wikipedia {totals[0]:,} 記事のうち、SKK-JISYO.L が丸ごと持たない語の文書頻度"
                f"（{args.min_df} 以上）。L 収録語の出現 {totals[1]:,}、未収録語の出現 {totals[2]:,}。\n")
        for word, count in rows:
            f.write(f"{word}\t{count}\n")
    print(f"{len(rows):,} 語を {args.output} に書いた", file=sys.stderr)


# ---- report ---------------------------------------------------------------
def load_corpus(path):
    rows = []
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        if line and not line.startswith("#"):
            word, count = line.split("\t")
            rows.append((word, int(count)))
    return rows


def report(args):
    """corpus.tsv の語（L 未収録）を、plus で丸ごと引けるか、部品に分けられるかで数える。"""
    rows = [(w, c) for w, c in load_corpus(args.corpus) if c >= args.min_df]
    pairs = list(read_dictionary(args.l))
    if args.plus:
        pairs += read_dictionary(args.plus)
    spellings = {word for _, word in pairs}
    readings = index(pairs)
    total = sum(c for _, c in rows)
    kinds, examples = Counter(), defaultdict(list)
    for word, count in rows:
        if word in spellings:
            kind = "丸ごと"
        else:
            segs = segmentations(word, readings)
            if not segs:
                kind = "部品なし"
            elif any(len(p) == 1 for p in segs[0]):
                kind = "1字の部品を含む"
            else:
                kind = f"{min(len(segs[0]), 3)}語以上に分かれる" if len(segs[0]) >= 3 else "2語に分かれる"
        kinds[kind] += count
        if len(examples[kind]) < args.top:
            examples[kind].append(f"{word}({count})")
    name = "L+plus" if args.plus else "L"
    print(f"L が丸ごと持たない {len(rows):,} 語（文書頻度 {args.min_df} 以上、のべ {total:,} 記事）を {name} で引く")
    for kind, count in kinds.most_common():
        print(f"  {kind}: {count / total:.1%}")
    for kind, words in examples.items():
        if kind != "丸ごと":
            print(f"[{kind}] " + " ".join(words))


def check(args):
    """手元の文章で抜けを調べる。L+plus で丸ごと引けない語を出現の多い順に示す。"""
    pairs = list(read_dictionary(args.l))
    if args.plus:
        pairs += read_dictionary(args.plus)
    spellings = {word for _, word in pairs}
    counts = Counter()
    for path in args.files:
        counts.update(tokens(Path(path).read_text(encoding="utf-8", errors="replace")))
    missing = [(w, c) for w, c in counts.most_common() if w not in spellings]
    covered = sum(c for w, c in counts.items() if w in spellings)
    total = sum(counts.values()) or 1
    print(f"{len(counts):,} 語のうち丸ごと引ける語 {covered / total:.1%}、引けない語 {len(missing):,}")
    for word, count in missing[:args.top]:
        print(f"{word}\t{count}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    s = sub.add_parser("scan", help="ダンプから語の文書頻度を数える")
    s.add_argument("--l", required=True, help="SKK-JISYO.L（gzip 可）")
    s.add_argument("--output", default=ROOT / "data" / "corpus.tsv")
    s.add_argument("--min-df", type=int, default=3)
    s.add_argument("--workers", type=int, default=max(1, (os.cpu_count() or 2) - 1))
    s.add_argument("--work", default=None, help="一時ファイルの置き場所")
    r = sub.add_parser("report", help="corpus.tsv の語の抜けを数える")
    r.add_argument("--l", required=True)
    r.add_argument("--plus", help="dist/skk-jisyo-plus.zip など")
    r.add_argument("--corpus", default=ROOT / "data" / "corpus.tsv")
    r.add_argument("--min-df", type=int, default=5)
    r.add_argument("--top", type=int, default=100)
    c = sub.add_parser("check", help="手元の文章（UTF-8）の語の抜けを調べる")
    c.add_argument("files", nargs="+")
    c.add_argument("--l", required=True)
    c.add_argument("--plus", default=ROOT / "dist" / "skk-jisyo-plus.zip")
    c.add_argument("--top", type=int, default=100)
    args = parser.parse_args()
    {"scan": scan, "report": report, "check": check}[args.command](args)


if __name__ == "__main__":
    main()
