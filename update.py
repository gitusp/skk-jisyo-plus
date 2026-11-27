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

import corpus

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
    # 併用前提の L と、L 編纂で確認された誤登録。照合と根拠にだけ使い、語は複製しない。
    "L": RAW + "skk-dev/dict/master/SKK-JISYO.L",
    "wrong": RAW + "skk-dev/dict/master/SKK-JISYO.wrong",
    "post.zip": "https://www.post.japanpost.jp/service/search/zipcode/download/utf/zip/utf_ken_all.zip",
    "id.def": MOZC + "dictionary_oss/id.def",
    "manual.tsv": MOZC + "dictionary_manual/words.tsv",
}
MOZC_FILES = [f"dictionary{i:02}.txt" for i in range(10)]
for filename in MOZC_FILES:
    SOURCES[filename] = MOZC + "dictionary_oss/" + filename

KANA = re.compile(r"[ぁ-ゖー]+")
KATAKANA = re.compile(r"[ァ-ヺー]+")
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

def read_text(path):
    data = path.read_bytes()
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError:
        return data.decode("euc_jis_2004")

def source_dictionary(path):
    for line in read_text(path).splitlines():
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

INFLECTED = set("うくぐすずつぬふぶぷむるい")

def boundaries(key, word):
    """送りあり見出し。終止形の語だけを、正則の位置（最後の漢字の直後）、
    語尾1字の前、「ない」の前で区切る。どこで区切っても元の表記に戻る。"""
    if not KANA.fullmatch(key) or not KANJI.search(word) or key[-1] not in INFLECTED:
        return
    tail = 0
    while (tail < min(len(key), len(word)) - 1 and key[-tail - 1] == word[-tail - 1]
           and "ぁ" <= key[-tail - 1] <= "ゖ"):
        tail += 1
    # 「靄が/かかる」「新年明けまして…ござい/ます」のように、句の途中まで
    # 送りにする見出しは作らない。L でも反対の多い送り位置補正に当たる。
    if not 1 <= tail <= 4:
        return
    sizes = {1}
    if tail <= 3:
        sizes.add(tail)
    if key.endswith("ない") and tail >= 3:
        sizes.add(2)
    for size in sorted(sizes):
        ch = key[-size]
        initial = INITIAL.get(ch)
        if ch == "っ" and size > 1:
            initial = INITIAL.get(key[-size + 1])
        if initial:
            yield key[:-size] + initial, word[:-size]
            alternative = {"じ":"j", "ち":"c", "ふ":"f"}.get(ch)
            if alternative:
                yield key[:-size] + alternative, word[:-size]

NOUN_PARTS = {"一般", "サ変接続", "形容動詞語幹"}
PHRASE = re.compile(r"の|[^ぁ-ゖ][とをにがはでもへや][^ぁ-ゖ]")
NOMINAL = re.compile(r"[一-龯々ァ-ヺー]+")

def compound_noun(head, tail, word):
    """左右の品詞 ID が異なる Mozc の行は連結語。承認制（サ変接続＋接尾）、
    該当箇所（サ変接続＋一般）のような名詞の連結だけを採り、「刑の執行」のような句、
    姓名、「〜中・〜時・〜後」や数詞の接尾は除く。"""
    if head[0] != "名詞" or tail[0] != "名詞" or head[1] not in NOUN_PARTS:
        return False
    if not (tail[1] in NOUN_PARTS or tail[1] == "接尾" and tail[2] in NOUN_PARTS):
        return False
    return not PHRASE.search(word) and not re.search(r"[ぁ-ゖ]{2}$", word)

def moz_entries(directory, spellings, common, kinds=None):
    """辞書に採る行を返す。全表記を spellings に、普通名詞の連結を common に集める。
    kinds があれば、姓・名の表記と、名詞・名詞以外（動詞・形容詞・副詞など）として載る
    表記をそれぞれの集合に集める。"""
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
                if (kinds is not None and left == right and KANA.fullmatch(key)
                        and KATAKANA.fullmatch(word) and defs[left][0] == "名詞"
                        and defs[left][1] != "固有名詞"):
                    kinds["カタカナ語"].add((key, word))   # 連結語の部品の読みにだけ使う
                if not KANA.fullmatch(key) or not KANJI.search(word) or re.search(r"[\s/;\[\]()#]",word):
                    continue
                spellings.add(word)
                head, tail = defs[left], defs[right]
                if kinds is not None:
                    if head[1:3] == ["固有名詞", "人名"] and head[3] in ("姓", "名"):
                        kinds[head[3]].add(word)
                    if left == right:
                        kinds["名詞" if head[0] == "名詞" else "名詞以外"].add(word)
                        if head[0] == "名詞":
                            kinds["固有名詞" if head[1] == "固有名詞" else "普通名詞"].add(word)
                if left == right:
                    lemma = head[0] in ("動詞","形容詞") and head[5] == "基本形"
                    noun = head[0] == "名詞"
                else:
                    lemma = False
                    noun = compound_noun(head, tail, word)
                if (noun and head[1] in NOUN_PARTS and tail[1] in NOUN_PARTS | {"接尾"}
                        and len(word) >= 3 and NOMINAL.fullmatch(word)):
                    common.add((key, word))
                noun = noun and len(key) >= 4 and len(KANJI.findall(word)) >= 2
                if lemma or noun:
                    rank = int(cost)
                    pair = key, word
                    if pair not in records or rank < records[pair][0]:
                        records[pair] = (rank, head[0])
        for (key, word), (cost, pos) in records.items():
            yield key, word, cost, pos

# グループの語のうち、この割合（かつ2語、グループがそれより小さければ全語）以上が
# 実例でその語と組んでいれば、その組み合わせはグループ全体で生産的とみなす。
PRODUCTIVE = 0.25
PRODUCTIVE_MIN = 2

def compounds(path, entries, evidence):
    """宣言したグループを連結する。直積のうち、根拠のある組だけを返す。

    evidence は生成器を通さない原本の表記の集合。二語 a+b を採る根拠は、
    a+b が原本にある、b がグループ A の語と、または a がグループ B の語と生産的に組む、
    a の後半 h について h+b が原本にある（記憶容量＋不足 ← 容量不足）のいずれか。
    三語以上は隣り合う二語がすべて根拠を持つときだけ採る。@全組 は閉じた小さな語族を
    すべて採り、@接尾・@接頭 はグループの語を SKK の接尾辞・接頭辞見出しにする。"""
    groups = defaultdict(dict)
    patterns, closed, inheritance, affixes = [], [], [], []
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        group, *fields = line.split()
        if group in ("@連結", "@全組") and len(fields) >= 2:
            (patterns if group == "@連結" else closed).append(fields)
        elif group in ("@語尾", "@実例") and len(fields) == 2:
            inheritance.append((group, *fields))
        elif group in ("@接尾", "@接頭") and fields:
            affixes.extend((group, name) for name in fields)
        elif group.startswith("@") or not fields or len(fields) % 2:
            raise ValueError(f"{path}:{number}: {line}")
        else:
            groups[group].update(dict.fromkeys(zip(fields[::2], fields[1::2])))

    names = set(groups) | {target for _, target, _ in inheritance}
    for pattern in patterns + closed + [[name] for _, name in affixes]:
        for name in pattern:
            if name not in names:
                raise ValueError(f"{path}: 未定義のグループ {name}")
    declared = {name: {word for _, word in members} for name, members in groups.items()}
    for pattern in closed:
        size = 1
        for name in pattern:
            size *= len(groups[name])
        if size > 64:
            raise ValueError(f"{path}: @全組 は閉じた小さな語族に使う ({' '.join(pattern)}: {size} 組)")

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

    productive = {}
    def pairs_with(word, name, right):
        # word が宣言済みのグループ name の語と組む実例が十分あるか。
        if (word, name, right) not in productive:
            members = declared.get(name, ())
            hits = sum((m + word if right else word + m) in evidence for m in members)
            productive[word, name, right] = bool(members) and (
                hits >= min(PRODUCTIVE_MIN, len(members)) and hits >= PRODUCTIVE * len(members))
        return productive[word, name, right]
    def licensed(left_group, a, right_group, b):
        return (a + b in evidence or pairs_with(b, left_group, True)
                or pairs_with(a, right_group, False)
                or any(a[i:] + b in evidence for i in range(1, len(a) - 1)))

    for pattern in patterns:
        for sequence in itertools.product(*(groups[g] for g in pattern)):
            words = [word for _, word in sequence]
            if len(set(words)) < len(words):
                continue
            if "".join(words) in evidence or all(
                    licensed(pattern[i], words[i], pattern[i + 1], words[i + 1])
                    for i in range(len(words) - 1)):
                yield "".join(key for key, _ in sequence), "".join(words)
    for pattern in closed:
        for sequence in itertools.product(*(groups[g] for g in pattern)):
            yield "".join(key for key, _ in sequence), "".join(word for _, word in sequence)
    for mode, name in affixes:
        for kana, word in groups[name]:
            yield (">" + kana if mode == "@接尾" else kana + ">"), word

def affixes(common, words, minimum=15):
    """1字の接辞見出し。普通名詞の連結語のうち、残りが辞書の語と読みごと一致するものから
    接辞の読みを取り出し、異なる語に付いた数（型頻度）が minimum 以上のものを返す。
    例：出版社・新聞社… → >しゃ /社/。"""
    counts = defaultdict(set)
    for key, word in common:
        for char, rest, suffix in ((word[-1], word[:-1], True), (word[0], word[1:], False)):
            if not re.fullmatch(r"[一-龯]", char) or len(rest) < 2:
                continue
            for i in range(1, len(key)):
                part, affix = (key[:i], key[i:]) if suffix else (key[i:], key[:i])
                if rest in words.get(part, ()):
                    counts[(">" + affix) if suffix else (affix + ">"), char].add(rest)
    ranked = sorted((key, -len(stems), char) for (key, char), stems in counts.items()
                    if len(stems) >= minimum)
    for key, _, char in ranked:
        yield key, char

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

def reference(directory):
    """利用者が plus と併せて引く辞書（L と同梱の propernoun）の読みと表記の組。"""
    return {pair for name in ("L", "proper") for pair in source_dictionary(directory / name)}

class Recorder(set):
    """照合された表記を記録する集合。corpus.tsv を使う語だけに絞るときに使う。"""
    def __init__(self, items, watched):
        super().__init__(items)
        self.watched, self.hits = watched, set()
    def __contains__(self, item):
        found = super().__contains__(item)
        if found and item in self.watched:
            self.hits.add(item)
        return found

def build(directory, rules=ROOT / "data", corpus_path=None, used=None):
    """used に集合を渡すと、生成に使った corpus の語をそこに記録する。"""
    entries = {}
    explicit = set()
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
                explicit.add((key, word))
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
    evidence, common, kinds = set(), set(), defaultdict(set)
    for key, word, cost, pos in moz_entries(directory, evidence, common, kinds):
        old = by_key[key].get(word)
        if old is None or cost < old[0]:
            by_key[key][word] = (cost, pos)
    for key, candidates in by_key.items():
        for word in sorted(candidates, key=lambda w: (candidates[w][0],w)):
            add_word(key, word)
    del by_key
    pairs = [line.split("\t")[:2] for filename in ("manual.tsv", "net.tsv")
             for line in (directory / filename).read_text(encoding="utf-8-sig").splitlines()
             if not line.startswith("#") and line.count("\t") >= 1]
    pairs = [(key, word) for key, word in pairs if key and word]
    known = reference(directory)
    attested = [word for word, count in corpus.load_corpus(corpus_path or rules / "corpus.tsv")
                if count >= CORPUS_MIN]
    # 生成の根拠は原本の表記と実文の語だけ。生成した語を次の根拠にはしない。
    # L は根拠に使うが複製しない。
    for bucket in entries.values():
        evidence.update(bucket)
    evidence.update(word for _, word in pairs)
    evidence.update(word for _, word in known)
    evidence.update(attested)
    if used is not None:
        evidence = Recorder(evidence, set(attested))
    derived_compounds = list(compounds(rules / "compounds.tsv", entries, evidence))
    if used is not None:
        used |= evidence.hits
    del evidence
    # 読みの組み立てと接辞の読みは plus 自身の原本から学ぶ（L の読みは使わない）。
    # Mozc のカタカナ語は収録しないが、データ・クラブのような部品の読みに使う。
    lexicon = [(k, w) for k, b in entries.items() if KANA.fullmatch(k) for w in b]
    lexicon += sorted(kinds["カタカナ語"])
    words = defaultdict(set)
    for key, word in lexicon:
        words[key].add(word)
    derived_affixes = list(affixes(common, words))
    derived_corpus = list(corpus_words(attested, lexicon, kinds))
    if used is not None:
        used |= {word for _, word in derived_corpus}
    del words, common, lexicon
    for key, word in pairs:
        add(key, word)
        if word.isascii() and word.isalnum() and any(c.isalpha() for c in word):
            add(word.lower(), word)
    for key, word in source_dictionary(directory / "edict2"):
        add(key, word)
        if key.isascii():
            add(key.lower(), word)
    for key, word in postal(directory / "post.zip"):
        add(key, word)
    for key, word in derived_compounds + derived_affixes + derived_corpus:
        add(key, word)

    # L と propernoun で引ける組、L の編纂で誤登録とされた組を除く。words.tsv の指定は残す。
    wrong = set(source_dictionary(directory / "wrong"))
    removed = defaultdict(int)
    for key in list(entries):
        for word in list(entries[key]):
            pair = key, word
            if pair in explicit:
                continue
            reason = "wrong" if pair in wrong else "known" if pair in known else None
            if reason:
                del entries[key][word]
                removed[reason] += 1
        if not entries[key]:
            del entries[key]
    print(f"L・propernoun と重複 {removed['known']:,} 組、誤登録 {removed['wrong']:,} 組を除外 / "
          f"連結語 {len(set(derived_compounds)):,} 組、接辞 {len(derived_affixes):,} 組、"
          f"実文の語 {len(derived_corpus):,} 組を生成")
    return entries

# 実文の語は、この数以上の記事に出たものを採る。
CORPUS_MIN = 5
# 「〜時・〜後・〜中」「〜方面・〜以外・〜最大」のように、前の語を選ばずに付いて句を作る
# 字と語。L の採録基準（「青山方面」「〜以外」「〜全部」）でも一語としない。
PHRASE_TAILS = set("時後前中内上下外間頃際等側毎")
PHRASE_TAIL_WORDS = ("以前", "以後", "以降", "以来", "以外", "以上", "以下", "以内", "方面", "方向",
                     "付近", "周辺", "全体", "全部", "全域", "出身", "所属", "在住", "最大", "最小",
                     "最高", "最低", "最長", "最短", "最多", "最少", "最強", "最初", "最後", "向け")

def corpus_words(attested, lexicon, kinds):
    """Wikipedia の本文に出た、辞書が丸ごと持たない語に読みを付ける。

    部品は名詞として使える表記に限る（「撃退する為」「丸い棒」「初めてラジオ番組」のような
    句を除く）。1字の部品は語の先頭か末尾に1つまで。読みは部品の辞書の読みと、部品が
    前後に付くときの読みの実例から組み立て、根拠の足りない語は採らない。姓＋名の形の語、
    固有名詞だけに使う部品を含む語（地名・施設名は geo・station・propernoun の範囲）、
    時間・空間の字で終わる語も除く。"""
    readings = corpus.index(lexicon)
    tail, head = corpus.positional(lexicon, readings)
    other = kinds["名詞以外"] - kinds["名詞"]
    proper = kinds["固有名詞"] - kinds["普通名詞"]
    nouns = {w: r for w, r in readings.items() if w not in other and not KANA.fullmatch(w)}
    for word in attested:
        if (word in readings or word[-1] in PHRASE_TAILS or word.endswith(PHRASE_TAIL_WORDS)
                or not corpus.NOMINAL.fullmatch(word)):
            continue
        keys, parts = corpus.compose(word, nouns, tail, head)
        if not keys:
            continue
        single = [i for i, part in enumerate(parts) if len(part) == 1]
        if len(single) > 1 or any(0 < i < len(parts) - 1 for i in single):
            continue
        if len(parts) == 2 and parts[0] in kinds["姓"] and parts[1] in kinds["名"]:
            continue
        if any(part in proper for part in parts):
            continue
        for key in keys:
            yield key, word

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
    # Mozc で左右の品詞が異なる名詞の連結
    "しょうにんせい":"承認制", "しょうにんまち":"承認待ち", "かくにんずみ":"確認済み",
    "がいとうかしょ":"該当箇所",
    # 日本語版 Wikipedia の本文に出る語（読みは部品から組み立てる）
    "さいていようけん":"最低要件", "さいしょうようけん":"最小要件", "けんげんふよ":"権限付与",
    "じどうしょうにん":"自動承認", "そしょうようけん":"訴訟要件", "がいとうぎょう":"該当行",
    # SKK の接尾辞・接頭辞変換用の見出し
    ">ぶそく":"不足", ">しっぱい":"失敗", "むだん>":"無断", ">しゃ":"社",
})

# plus に入れてはいけない組。L と重複、L の誤登録、根拠のない直積、句の途中での送り。
ABSENT = {
    "かいいんせい":"会員制", "できすぎ":"出来杉", "わきあいあい":"和気合い合い",
    "きやくひょうかりれき":"規約評価履歴", "ひようかいはつてじゅん":"費用開発手順",
    "もやがk":"靄が", "うしろd":"後ろ",
}

def validate(entries, known=()):
    for key, word in CHECKS.items():
        if word not in entries.get(key, {}) and (key, word) not in known:
            raise ValueError(f"検証失敗 {key} → {word}")
    for key, word in ABSENT.items():
        if word in entries.get(key, {}):
            raise ValueError(f"検証失敗 {key} → {word} は収録しない")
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
    numeric = validate(entries, reference(directory))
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

def prune_corpus(directory, source, target=ROOT / "data" / "corpus.tsv"):
    used = set()
    build(directory, corpus_path=source, used=used)
    lines = Path(source).read_text(encoding="utf-8").splitlines()
    header = [line for line in lines if line.startswith("#")]
    rows = [line for line in lines if not line.startswith("#") and line.split("\t")[0] in used]
    note = "# 読みを付けて収録した語と、連結語の根拠に使った語だけを残した（update.py --prune-corpus）。"
    target.write_text("\n".join(header + [note] + rows) + "\n", encoding="utf-8")
    print(f"{len(rows):,} 語を {target} に書いた")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir",type=Path,help="取得済みの原本を使う（オフライン）")
    parser.add_argument("--output",type=Path,default=ROOT / "dist")
    parser.add_argument("--prune-corpus",type=Path,metavar="TSV",
                        help="corpus.py scan の出力から、生成に使う語だけを data/corpus.tsv に書く")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        directory = args.source_dir or Path(tmp)
        if not args.source_dir:
            download(directory)
        if args.prune_corpus:
            prune_corpus(directory, args.prune_corpus)
        else:
            publish(build(directory), directory, args.output)

if __name__ == "__main__":
    main()
