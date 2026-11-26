#!/usr/bin/env python3
"""Build an offline SKK dictionary. No third-party Python packages required."""
import argparse
import csv
import io
import itertools
import json
import os
import re
import tempfile
import urllib.request
import zipfile
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent
RAW = "https://raw.githubusercontent.com/"
KEENS = RAW + "KeenS/SKK_JISYO.wiktionary/master/SKK-JISYO."
MOZC = RAW + "google/mozc/master/src/data/"
SOURCES = {
    "jm": KEENS + "jmdict",
    "wiki": KEENS + "wiktionary",
    "expressions.json": RAW + "jkindrix/japanese-language-data/main/data/grammar/expressions.json",
    "net.tsv": RAW + "ncaq/dic-nico-intersection-pixiv/master/public/dic-nico-intersection-pixiv-google.txt",
    "edict2": RAW + "skk-dev/dict/master/SKK-JISYO.edict2",
    "proper": RAW + "skk-dev/dict/master/SKK-JISYO.propernoun",
    "post.zip": "https://www.post.japanpost.jp/service/search/zipcode/download/utf/zip/utf_ken_all.zip",
    "id.def": MOZC + "dictionary_oss/id.def",
    "manual.tsv": MOZC + "dictionary_manual/words.tsv",
}
MOZC_FILES = [f"dictionary{i:02}.txt" for i in range(10)]
for filename in MOZC_FILES:
    SOURCES[filename] = MOZC + "dictionary_oss/" + filename

KANA = re.compile(r"[ぁ-ゖー]+")
KANJI = re.compile(r"[一-龯々]")
UNSAFE = re.compile(r"[\x00-\x1f\x7f/;\[\]]")
INITIAL = dict(zip("あいうえお", "aiueo"))
for letter, row in (("k","かきくけこ"),("g","がぎぐげご"),("s","さしすせそ"),("z","ざじずぜぞ"),("t","たちつてと"),("d","だぢづでど"),("n","なにぬねの"),("h","はひふへほ"),("b","ばびぶべぼ"),("p","ぱぴぷぺぽ"),("m","まみむめも"),("y","やゆよ"),("r","らりるれろ"),("w","わを"),("v","ゔ")):
    INITIAL.update(dict.fromkeys(row,letter))

def download(directory):
    directory.mkdir(parents=True, exist_ok=True)
    for name, url in SOURCES.items():
        print("取得", name, flush=True)
        request = urllib.request.Request(url, headers={"User-Agent":"skk-jisyo-plus/1"})
        with urllib.request.urlopen(request, timeout=120) as response:
            data = response.read()
        if not data or data.lstrip()[:20].lower().startswith((b"<html", b"<!doctype")):
            raise ValueError(f"{name}: invalid download")
        (directory / name).write_bytes(data)

def source_dictionary(path, encoding="utf-8"):
    for line in path.read_text(encoding=encoding).splitlines():
        if line.startswith(";") or " /" not in line or not line.endswith("/"):
            continue
        key, candidates = line.split(" /", 1)
        for candidate in candidates[:-1].split("/"):
            # Bracketed okuri blocks and executable forms are not literal entries.
            if candidate.startswith("["):
                break
            candidate = candidate.split(";", 1)[0]
            if candidate and not candidate.startswith("("):
                yield key, candidate

def boundaries(key, word):
    """Each alias reconstructs the supplied orthography with a literal kana tail."""
    if not KANA.fullmatch(key) or not KANJI.search(word):
        return
    for size in range(1, min(len(key), len(word))):
        ch = key[-size]
        if ch != word[-size] or not ("ぁ" <= ch <= "ゖ"):
            break
        initial = INITIAL.get(ch)
        if ch == "っ" and size > 1:
            initial = INITIAL.get(key[-size + 1])
        if initial:
            yield key[:-size] + initial, word[:-size]
            alternative = {"じ":"j", "ち":"c", "ふ":"f"}.get(ch)
            if alternative:
                yield key[:-size] + alternative, word[:-size]

def moz_entries(directory):
    defs = {}
    for line in (directory / "id.def").read_text().splitlines():
        ident, tag = line.split(" ", 1)
        defs[ident] = tag.split(",")
    for filename in MOZC_FILES:
        records = {}
        with (directory / filename).open(encoding="utf-8") as f:
            for line in f:
                fields = line.rstrip("\n").split("\t")
                if len(fields) < 5:
                    continue
                key, left, right, cost, word = fields[:5]
                if left != right or not KANA.fullmatch(key) or not KANJI.search(word) or re.search(r"[\s/;\[\]()#]",word):
                    continue
                pos = defs[left]
                lemma = pos[0] in ("動詞","形容詞") and pos[5] == "基本形"
                noun = pos[0] == "名詞" and len(key) >= 4 and len(KANJI.findall(word)) >= 2
                if lemma or noun:
                    rank = int(cost)
                    pair = key, word
                    if pair not in records or rank < records[pair][0]:
                        records[pair] = (rank, pos[0])
        for (key, word), (cost, pos) in records.items():
            yield key, word, cost, pos

def compounds(path, entries):
    """Expand declared patterns using complete (reading, spelling) pairs."""
    groups = defaultdict(dict)
    patterns = []
    inheritance = []
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        group, *fields = line.split()
        if group == "@連結" and len(fields) >= 2:
            patterns.append(fields)
        elif group in ("@語尾", "@実例") and len(fields) == 2:
            inheritance.append((group, *fields))
        elif group.startswith("@") or not fields or len(fields) % 2:
            raise ValueError(f"{path}:{number}: {line}")
        else:
            groups[group].update(dict.fromkeys(zip(fields[::2], fields[1::2])))

    names = set(groups) | {target for _, target, _ in inheritance}
    for pattern in patterns:
        for name in pattern:
            if name not in names:
                raise ValueError(f"{path}: 未定義のグループ {name}")

    # Index literal endings before expanding. Newly generated candidates never
    # become evidence for additional compounds in the same build.
    endings = defaultdict(list)
    for mode, target, source in inheritance:
        if source not in groups:
            raise ValueError(f"{path}: 語尾の定義がないグループ {source}")
        for kana, spelling in groups[source]:
            endings[kana[-1], spelling[-1]].append((mode, target, kana, spelling))

    for key, candidates in entries.items():
        if not KANA.fullmatch(key):
            continue
        for word in candidates:
            for mode, target, kana, spelling in endings.get((key[-1], word[-1]), ()):
                if not key.endswith(kana) or not word.endswith(spelling):
                    continue
                if mode == "@語尾":
                    # Full dictionary readings can also be sentences and titles.
                    # Extend productive families from uninflected nominal forms.
                    if not re.fullmatch(r"[一-龯々ァ-ヺー]+", word):
                        continue
                    # E.g. 記憶容量, a dictionary word ending in 容量/ようりょう.
                    groups[target][key, word] = None
                else:
                    # E.g. 供給過多 licenses 供給 only when きょうきゅう/供給
                    # is also an independent dictionary entry.
                    base = key[:-len(kana)]
                    stem = word[:-len(spelling)]
                    if len(stem) >= 2 and stem in entries.get(base, {}):
                        groups[target][base, stem] = None

    for pattern in patterns:
        for sequence in itertools.product(*(groups[g] for g in pattern)):
            if len({word for _, word in sequence}) == len(sequence):
                yield "".join(key for key, _ in sequence), "".join(word for _, word in sequence)

def postal(path):
    with zipfile.ZipFile(path) as archive:
        with archive.open("utf_ken_all.csv") as stream:
            for row in csv.reader(io.TextIOWrapper(stream, encoding="utf-8-sig", newline="")):
                code, pref, city, town = row[2], *row[6:9]
                if not re.fullmatch(r"[0-9]{7}", code):
                    raise ValueError("Invalid postal code: " + code)
                if town == "以下に掲載がない場合" or town.endswith("の次に番地がくる場合") or town == "一円":
                    town = ""
                address = pref + city + town
                yield code, address
                yield code[:3] + "-" + code[3:], address

def build(directory, rules=ROOT / "data"):
    entries = {}
    def add(key, word):
        if (not key or key.startswith(";") or any(c.isspace() for c in key) or "/" in key
                or not word or UNSAFE.search(word) or word.startswith("(")):
            return
        bucket = entries.setdefault(key, {})
        bucket.setdefault(word, None)
    def add_word(key, word):
        add(key, word)
        for k, v in boundaries(key, word):
            add(k, v)
    for line in (rules / "words.tsv").read_text().splitlines():
        if line and not line.startswith("#"):
            key, *forms = line.split("\t")
            if not forms:
                raise ValueError("Missing form: " + line)
            for word in forms:
                add_word(key, word)
    for filename in ("jm", "wiki"):
        for key, word in source_dictionary(directory / filename):
            add_word(key, word)
    expressions = json.loads((directory / "expressions.json").read_text())["expressions"]
    for entry in expressions:
        key, word = entry["reading"], entry["text"]
        if KANA.fullmatch(key) and KANJI.search(word) and key != word:
            add_word(key, word)
    # Mozc costs rank alternatives within a reading. Each reading can occur in several files.
    by_key = defaultdict(dict)
    for key, word, cost, pos in moz_entries(directory):
        old = by_key[key].get(word)
        if old is None or cost < old[0]:
            by_key[key][word] = (cost, pos)
    for key, candidates in by_key.items():
        for word in sorted(candidates, key=lambda w: (candidates[w][0],w)):
            add_word(key, word)
    del by_key
    derived_compounds = list(compounds(rules / "compounds.tsv", entries))
    for filename in ("manual.tsv", "net.tsv"):
        for line in (directory / filename).read_text(encoding="utf-8-sig").splitlines():
            if line.startswith("#"):
                continue
            cols = line.split("\t")
            if len(cols) >= 2:
                key, word = cols[:2]
                if key and word:
                    add(key, word)
                    if word.isascii() and word.isalnum() and any(c.isalpha() for c in word):
                        add(word.lower(), word)
    for key, word in source_dictionary(directory / "edict2"):
        add(key, word)
        if key.isascii():
            add(key.lower(), word)
    for key, word in postal(directory / "post.zip"):
        add(key, word)
    for key, word in derived_compounds:
        add(key, word)
    return entries

CHECKS = {
    "じかんどろぼう":"時間泥棒","たくはいぎょうしゃ":"宅配業者","かえるか":"蛙化","ぞくじんせい":"属人性",
    "かいぜんようぼう":"改善要望","きのうかいぜんようぼうしょ":"機能改善要望書",
    "もうしわけない":"申し訳ない","もうしわけn":"申し訳","ありうる":"有り得る","ありうr":"有り得",
    "せわしない":"忙し無い","せわしなi":"忙し無","せわしn":"忙し",
    "1000001":"東京都千代田区千代田","100-0001":"東京都千代田区千代田",
    "にんてんどう":"任天堂","nintendo":"任天堂","i18n":"国際化","ぬいかつ":"ぬい活"
}

CHECKS.update({
    "ぶそく":"不足", "あくりょくぶそく":"握力不足", "えんざんりょうかた":"演算量過多",
    "しゅつりょくぶそく":"出力不足", "しゅつりょくふそく":"出力不足",
    "ばりきぶそく":"馬力不足", "ばりきふそく":"馬力不足", "しゅつりょくかた":"出力過多",
    "きおくようりょうぶそく":"記憶容量不足", "しょりのうりょくぶそく":"処理能力不足",
    "たいいきぶそく":"帯域不足", "ざいこかた":"在庫過多",
    "よさんちょうか":"予算超過", "はいそうちえん":"配送遅延",
    "そうしんしっぱい":"送信失敗", "こうしんもれ":"更新漏れ",
    "やきじかん":"焼き時間", "むらしじかん":"蒸らし時間", "たいりょくていか":"体力低下",
    "ざんだかかくにん":"残高確認", "むだんさつえい":"無断撮影",
    "おりあいをつける":"折り合いをつける", "おりあいをつk":"折り合いを付",
})

def validate(entries):
    for key, word in CHECKS.items():
        if word not in entries.get(key, {}):
            raise ValueError(f"検証失敗 {key} → {word}")
    if not any(w.startswith("北海道札幌市中央区北一条西") for w in entries.get("0600001",{})):
        raise ValueError("先頭ゼロの郵便番号がありません")
    numeric = sum(bool(re.fullmatch(r"[0-9]{7}",k)) for k in entries)
    if numeric < 100000:
        raise ValueError("郵便番号データが不完全です")
    return numeric

def write_dict(path, entries):
    header = ";; -*- mode: fundamental; coding: utf-8 -*-\n;; SKK-JISYO.plus. Data credits and licenses accompany this file in NOTICE/.\n"
    okuri = re.compile(r"^[ぁ-ゖー]+[a-z]+$")
    ari, nasi = [], []
    for key in entries:
        (ari if okuri.fullmatch(key) else nasi).append(key)
    with path.open("w",encoding="utf-8",newline="\n") as f:
        f.write(header)
        for title, keys in (("okuri-ari",sorted(ari,reverse=True)),("okuri-nasi",sorted(nasi))):
            f.write(f";; {title} entries.\n")
            for key in keys:
                f.write(key + " /" + "/".join(entries[key]) + "/\n")

def zip_member(archive, name, data):
    # Fixed metadata keeps equal builds byte-identical on the same Python/zlib.
    info = zipfile.ZipInfo(name, (1980, 1, 1, 0, 0, 0))
    info.create_system = 3
    info.external_attr = 0o100644 << 16
    archive.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=7)

def publish(entries, directory, output):
    numeric = validate(entries)
    output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output) as tmp:
        temp = Path(tmp)
        main = temp / "SKK-JISYO.plus"
        write_dict(main, entries)
        proper = (directory / "proper").read_bytes()
        if not proper.startswith(b";;") or len(proper.splitlines()) < 5000:
            raise ValueError("固有名詞辞書が不完全です")
        try:
            proper_text = proper.decode("utf-8")
        except UnicodeDecodeError:
            proper_text = proper.decode("euc_jis_2004")
        proper = proper_text.replace("coding: euc-jp", "coding: utf-8", 1).encode("utf-8")
        target = temp / "skk-jisyo-plus.zip"
        with zipfile.ZipFile(target,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=7) as z:
            zip_member(z, main.name, main.read_bytes())
            zip_member(z, "SKK-JISYO.propernoun", proper)
            zip_member(z, "README.md", (ROOT / "README.md").read_bytes())
            for note in sorted((ROOT / "NOTICE").glob("*.txt")):
                zip_member(z, "NOTICE/"+note.name, note.read_bytes())
        with zipfile.ZipFile(target) as z:
            if z.testzip() is not None:
                raise ValueError("ZIP 検証失敗")
        size = main.stat().st_size
        os.replace(target,output / target.name)
    print(f"{len(entries):,} 見出し / {numeric:,} 件の7桁見出し / 本体 {size:,} bytes")
    return size

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir",type=Path,help="取得済みの原本を使う（オフライン）")
    parser.add_argument("--output",type=Path,default=ROOT / "dist")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        directory = args.source_dir or Path(tmp)
        if not args.source_dir:
            download(directory)
        publish(build(directory), directory, args.output)

if __name__ == "__main__":
    main()
