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
import shutil
import sys
import tempfile
import zipfile
import zlib
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent
KANA = re.compile(r"[ぁ-ゖー]+")
KANJI = re.compile(r"[一-龯々]")
KATAKANA = re.compile(r"[ァ-ヺー]+")
NOMINAL = re.compile(r"[一-龯々〆ヵヶァ-ヺーぁ-ゖ]+")

# ---- 取り出し -------------------------------------------------------------
N = r"[一-龯々〆ヵヶァ-ヺー]"
RUN = re.compile(N + r"+")
# 引き継ぎ資料・取り扱い説明書・承認待ち・確認済み・全消し。助詞になりやすい仮名では切る。
OKURI = r"[ぁぃいぅうぇえぉおきぎくぐけげこごさざしじすずせぜそぞちぢっつづてどぬばぱびぴぶぷべぺぼぽまみむめゃゅょらりるれろん]"
# 語末の送り仮名（承認待ち・確認済み・全消し・取り寄せ）。「記載し|た」のような活用の途中は、
# 後ろに続く文字の偏り（corpus.tsv の4列目）で除く。
TRAIL = r"[ちみりきぎけげえめれべじびいしせ]"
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


SPACES = str.maketrans("\t\n\r", "   ")


def contexts(text):
    """記事中の語の候補と、その直前2字・直後1字。数字・英字に続く「年以降」のような
    連なりは数えない。"""
    found = set()
    for pattern in (RUN, OKU):
        for m in pattern.finditer(text):
            word = m.group().lstrip("ー")
            start = m.end() - len(word)
            if start > 0 and NUMBER.match(text[start - 1]):
                continue
            if 2 <= len(word) <= 14 and KANJI.search(word):
                left = text[max(0, start - 2):start].translate(SPACES)
                right = text[m.end():m.end() + 1].translate(SPACES)
                found.add((word, left, right))
    return found


def tokens(text):
    """記事中の語の候補。"""
    return {word for word, _, _ in contexts(text)}


# 記事冒頭で太字の見出し語に添えた読み：'''最低賃金'''（さいていちんぎん）
LEAD = re.compile(r"'''([^'\n]{2,30}?)'''\s*[（(]([^）)\n]{1,80})[）)]")


def leads(text):
    for m in LEAD.finditer(text[:3000]):
        title = m.group(1).strip()
        reading = re.sub(r"[\s・]", "", re.split(r"[、，,;；/／：:]", m.group(2))[0])
        if NOMINAL.fullmatch(title) and KANJI.search(title) and KANA.fullmatch(reading) and len(reading) >= 2:
            yield title, reading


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
    """部品の読みとその位置での割合、その位置での実例の数。根拠が足りなければ読みは空。"""
    stats = (tail if position else head).get(part)
    if stats and len(part) > 1 and part in readings:
        # 語の部品は、その語自身の読みに音変化を加えたものだけを認める。
        allowed = set().union(*(variants(r, position) for r in readings[part]))
        stats = Counter({r: c for r, c in stats.items() if r in allowed})
    total = sum(stats.values()) if stats else 0
    if stats:
        # 1字の部品は読みが割れやすい（時：じ／どき、後：ご／あと）ので強い根拠を求める。
        ranked = stats.most_common()
        need, share = (10, 0.7) if len(part) == 1 else (3, 0.5)
        if total >= need and ranked[0][1] >= total * share:
            return [(r, c / total) for r, c in ranked if c >= total / 5][:2], total
    known = readings.get(part, ())
    if len(part) > 1 and len(known) == 1:
        return [(next(iter(known)), 1.0)], total
    return [], total   # 1字の部品と、読みの割れる語は位置ごとの実例が要る


# 連結語のその位置に一度も現れない2字以上の部品は、読みが1つでも確かさを割り引く。
# 「各家族」を 各家＋族（かくいえぞく）、「元高官」を 元高＋官（もとだかかん）と分けないため。
UNSEEN = 0.9


def name_suffix(seg, i, names):
    """家名・人名の後の語尾の読み。辞書の連結語の「〜家」は作家・画家の か が多いが、
    片仮名の名の後では け（ブルボン家）。姓にもなる語の後（長尾家・木工家）は け と か の両方を付ける。
    片仮名の後の「山」は、外国の山（エレバス山）の さん と、和語（サル山）の やま の両方を付ける。"""
    if i != len(seg) - 1 or i == 0:
        return None
    before, part = seg[i - 1], seg[i]
    katakana = KATAKANA.fullmatch(before)
    if part == "家" and katakana:
        return [("け", 1.0)]
    if part == "家" and before in names:
        return [("け", 1.0), ("か", 1.0)]
    if part == "山" and katakana:
        return [("さん", 1.0), ("やま", 1.0)]
    return None


_LOOSE = str.maketrans("ぢづ", "じず")


def _loose(kana):
    """ゔぁ・ば、ぢ・じ のような書き分けをそろえる（ヴァイオリン は ばいおりん とも打つ）。"""
    for v, b in (("ゔぁ", "ば"), ("ゔぃ", "び"), ("ゔぇ", "べ"), ("ゔぉ", "ぼ"), ("ゔ", "ぶ")):
        kana = kana.replace(v, b)
    return kana.translate(_LOOSE)


def spells_out(word, key):
    """読み key が、word の仮名の部分をその順に含むか。記事冒頭の読みの取り違え
    （トンカ豆 → もしくは）や原本の誤った読み（ミシガン州 → みしかんしゆう）を除く。"""
    key, pos = _loose(key), 0
    for m in re.finditer(r"[ぁ-ゖァ-ヴー]+", word):
        kana = _loose("".join(chr(ord(c) - 0x60) if "ァ" <= c <= "ヴ" else c for c in m.group()))
        found = key.find(kana, pos)
        if found < 0:
            return False
        pos = found + len(kana)
    return True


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


def compose(word, readings, tail, head, names=frozenset()):
    """word の読みと分け方。各部品の読みの割合の積が最も大きい分け方を使う。names は姓の表記。"""
    best = None
    for seg in segmentations(word, readings):
        if len(seg) < 2:
            continue
        options, score = [], 1.0
        for i, part in enumerate(seg):
            option = name_suffix(seg, i, names)
            if option is None:
                option, seen = part_readings(part, i, readings, tail, head)
                if option and len(part) > 1 and not seen:
                    score *= UNSEEN
            options.append(option)
        if not all(options):
            continue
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
# 語の切れ目とみなす文字。前後の文字の偏りを数えるときは数えない。
BOUNDARY = set(" \t、。，．,.・：:；;！？!?「」『』（）()[]【】〈〉《》\"'“”‘’|=*#…〜~/")
# 語の後に普通に続く文字（助詞・助動詞・サ変の活用）。後ろの偏りを数えるときに除く。
FOLLOW = BOUNDARY | set("のはがをにでともへやかよねなだすさしせ")
# 外国の人名の継ぎ目（ジャン・ガニオン、ジャン＝ポール）。
JOIN = set("・=＝")


def worker(index_, known, work, queue, results):
    def opened(name):
        return gzip.open(work / name, "wt", encoding="utf-8", compresslevel=3)
    words = [opened(f"W{index_:02}-{b:02}.gz") for b in range(BUCKETS)]
    around = [opened(f"C{index_:02}-{b:02}.gz") for b in range(BUCKETS)]
    titles = opened(f"R{index_:02}.gz")
    docs = covered = uncovered = 0
    while True:
        batch = queue.get()
        if batch is None:
            break
        for raw in batch:
            docs += 1
            raw = html.unescape(raw)
            for title, reading in leads(raw):
                titles.write(f"{title}\t{reading}\n")
            seen = set()
            for word, left, right in contexts(clean(raw)):
                first = word not in seen
                seen.add(word)
                if word in known:
                    covered += first
                    continue
                b = zlib.crc32(word.encode()) % BUCKETS
                if first:
                    uncovered += 1
                    words[b].write(word + "\n")
                around[b].write(f"{word}\t{left}\t{right}\n")
    for f in words + around + [titles]:
        f.close()
    results.put((docs, covered, uncovered))


def share(counter, skip):
    """数えない文字を除いて、最も多い前後の文字が全体に占める割合。断片の語は
    「お茶の|水女子大学」「随時務|める」のように特定の文字にほぼ固定される。"""
    total = sum(counter.values())
    top = max((c for k, c in counter.items() if k and not (set(k) & skip)), default=0)
    return top / total if total else 0.0


def joined(counter, at):
    """前後の文字（at は直前なら -1、直後なら 0）が人名の継ぎ目（・＝）である割合。
    「クロード・|ガニオン監督」「娘セシリー|・…」のような、人名の片側を含む語で高い。"""
    total = sum(counter.values())
    hits = sum(c for k, c in counter.items() if k[at:][:1] in JOIN)
    return hits / total if total else 0.0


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
    # 作業データは数え終わるまで残す。--count-only なら走査を飛ばし、残したデータを数え直す。
    work = Path(args.work or tempfile.gettempdir()) / "corpus-scan"
    if not args.count_only:
        known = {word for _, word in read_dictionary(args.l)}
        shutil.rmtree(work, ignore_errors=True)
        work.mkdir(parents=True)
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
        (work / "totals.json").write_text(json.dumps(totals))
    totals = json.loads((work / "totals.json").read_text())
    readings = defaultdict(Counter)
    for part in work.glob("R*.gz"):
        with gzip.open(part, "rt", encoding="utf-8") as f:
            for line in f:
                cols = line.rstrip("\n").split("\t")
                if len(cols) == 2:
                    readings[cols[0]][cols[1]] += 1
    rows = []
    for b in range(BUCKETS):
        counts = Counter()
        for part in work.glob(f"W*-{b:02}.gz"):
            with gzip.open(part, "rt", encoding="utf-8") as f:
                counts.update(line.rstrip("\n") for line in f)
        keep = {w for w, c in counts.items() if c >= args.min_df}
        left, right = defaultdict(Counter), defaultdict(Counter)
        for part in work.glob(f"C*-{b:02}.gz"):
            with gzip.open(part, "rt", encoding="utf-8") as f:
                for line in f:
                    cols = line.rstrip("\n").split("\t")
                    if len(cols) == 3 and cols[0] in keep:
                        left[cols[0]][cols[1]] += 1
                        right[cols[0]][cols[2]] += 1
        for word in keep:
            lead = readings.get(word)
            rows.append((word, counts[word], share(left[word], BOUNDARY),
                         # 同数の読みは五十音順で選び、走査の順に左右されないようにする（網代村）。
                         share(right[word], FOLLOW), min(lead, key=lambda k: (-lead[k], k)) if lead else "",
                         joined(left[word], -1), joined(right[word], 0)))
        del counts, left, right
    rows.sort(key=lambda r: (-r[1], r[0]))
    with open(args.output, "w", encoding="utf-8", newline="\n") as f:
        f.write(f"# 日本語版 Wikipedia {totals[0]:,} 記事のうち、SKK-JISYO.L が丸ごと持たない語。"
                f"列は 語・記事数（{args.min_df} 以上）・直前2字の偏り・直後1字の偏り・記事冒頭の読み・"
                f"直前が・＝の割合・直後が・＝の割合（どちらも 0 なら省く）。"
                f"L 収録語の出現 {totals[1]:,}、未収録語の出現 {totals[2]:,}。\n")
        for word, count, l, r, reading, jl, jr in rows:
            # 継ぎ目の割合はどちらも 0 なら書かない（多くの語は古い形式の5列のまま）。
            joints = f"\t{jl:.2f}\t{jr:.2f}" if f"{jl:.2f}{jr:.2f}" != "0.000.00" else ""
            f.write(f"{word}\t{count}\t{l:.2f}\t{r:.2f}\t{reading}{joints}\n")
    if not args.keep_work:
        shutil.rmtree(work, ignore_errors=True)
    print(f"{len(rows):,} 語を {args.output} に書いた", file=sys.stderr)


# ---- report ---------------------------------------------------------------
def load_corpus(path, full=False):
    """corpus.tsv の (語, 記事数)。full なら (語, 記事数, 前の偏り, 後の偏り, 冒頭の読み,
    前が・＝の割合, 後が・＝の割合)。古い形式の欠けた列は 0。"""
    rows = []
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        if line and not line.startswith("#"):
            cols = line.split("\t")
            cols += [""] * (7 - len(cols))
            ratio = [float(cols[i] or 0) for i in (2, 3, 5, 6)]
            row = (cols[0], int(cols[1]), ratio[0], ratio[1], cols[4], *ratio[2:])
            rows.append(row if full else row[:2])
    return rows


def report(args):
    """corpus.tsv の語（L 未収録）を、plus で丸ごと引けるか、部品に分けられるかで数える。"""
    rows = [(w, c) for w, c in load_corpus(args.corpus) if c >= args.min_df]
    pairs = list(read_dictionary(args.l)) if args.l else []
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
    name = " + ".join(Path(p).name for p in (args.l, args.plus) if p)
    print(f"L が丸ごと持たない {len(rows):,} 語（文書頻度 {args.min_df} 以上、のべ {total:,} 記事）を {name} で引く")
    for kind, count in kinds.most_common():
        print(f"  {kind}: {count / total:.1%}")
    for kind, words in examples.items():
        if kind != "丸ごと":
            print(f"[{kind}] " + " ".join(words))


def check(args):
    """手元の文章で抜けを調べる。plus で丸ごと引けない語を出現の多い順に示す。"""
    pairs = list(read_dictionary(args.l)) if args.l else []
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
    s.add_argument("--l", help="SKK-JISYO.L（gzip 可）。走査するときは必須")
    s.add_argument("--output", default=ROOT / "data" / "corpus.tsv")
    s.add_argument("--min-df", type=int, default=3)
    s.add_argument("--workers", type=int, default=max(1, (os.cpu_count() or 2) - 1))
    s.add_argument("--work", default=None, help="作業データの置き場所（数え終わると消す）")
    s.add_argument("--count-only", action="store_true", help="走査を飛ばし、残った作業データを数え直す")
    s.add_argument("--keep-work", action="store_true", help="数え終わっても作業データを消さない")
    r = sub.add_parser("report", help="corpus.tsv の語の抜けを数える")
    r.add_argument("--l", help="比べる辞書（以前の版を L と比べるときなど）")
    r.add_argument("--plus", default=ROOT / "dist" / "skk-jisyo-plus.zip")
    r.add_argument("--corpus", default=ROOT / "data" / "corpus.tsv")
    r.add_argument("--min-df", type=int, default=5)
    r.add_argument("--top", type=int, default=100)
    c = sub.add_parser("check", help="手元の文章（UTF-8）の語の抜けを調べる")
    c.add_argument("files", nargs="+")
    c.add_argument("--l", help="併せて引く辞書（以前の版の plus を L と比べるときなど）")
    c.add_argument("--plus", default=ROOT / "dist" / "skk-jisyo-plus.zip")
    c.add_argument("--top", type=int, default=100)
    args = parser.parse_args()
    {"scan": scan, "report": report, "check": check}[args.command](args)


if __name__ == "__main__":
    main()
