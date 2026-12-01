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
from collections import Counter, defaultdict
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
    # L は候補をそのまま収録する。wrong は L 編纂で確認された誤登録で、除外の照合にだけ使う。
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
# 名詞の送り仮名になる仮名（全消し・承認待ち・手続き・取り寄せ）。漢字の直後の1字だけを送りにする。
NOUN_OKURI = set("ちみりきぎけげえめれべじびしせ")

def boundaries(key, word):
    """送りあり見出し。終止形の語は、正則の位置（最後の漢字の直後）、語尾1字の前、
    「ない」の前で区切る。送り仮名1字で終わる名詞（全消し → ぜんけs /全消/）は、その1字を
    送りにする。どこで区切っても元の表記に戻る。"""
    if not KANA.fullmatch(key) or not KANJI.search(word):
        return
    noun = key[-1] not in INFLECTED
    if noun and key[-1] not in NOUN_OKURI:
        return
    tail = 0
    while (tail < min(len(key), len(word)) - 1 and key[-tail - 1] == word[-tail - 1]
           and "ぁ" <= key[-tail - 1] <= "ゖ"):
        tail += 1
    # 「靄が/かかる」「新年明けまして…ござい/ます」のように、句の途中まで
    # 送りにする見出しは作らない。L でも反対の多い送り位置補正に当たる。
    if not 1 <= tail <= 4 or noun and tail != 1:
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
                        and KATAKANA.fullmatch(word) and defs[left][0] == "名詞"):
                    if defs[left][1] != "固有名詞":
                        kinds["カタカナ語"].add((key, word))   # 連結語の部品の読みにだけ使う
                        # 普通名詞として一般的な語（グループ・ヒロイン）。人名はコストが高い（アメリア 6654）。
                        if int(cost) < COMMON_COST:
                            kinds["一般的なカタカナ語"].add(word)
                    elif defs[left][2] == "地域":
                        kinds["カタカナの地名"].add(word)   # フランス・ミシガン
                if not KANA.fullmatch(key) or not KANJI.search(word) or re.search(r"[\s/;\[\]()#]",word):
                    continue
                spellings.add(word)
                head, tail = defs[left], defs[right]
                if kinds is not None:
                    if head[1:3] == ["固有名詞", "人名"] and head[3] in ("姓", "名"):
                        kinds[head[3]].add(word)
                    if left == right:
                        kinds["名詞" if head[0] == "名詞" else "名詞以外"].add(word)
                        if head[0] in ("副詞", "連体詞"):
                            kinds["副詞・連体詞"].add(word)   # 同じ・少し・偶然
                        if head[0] == "名詞":
                            kinds["固有名詞" if head[1] == "固有名詞" else "普通名詞"].add(word)
                            if head[1] == "副詞可能":
                                kinds["副詞可能"].add(word)
                            if head[1] == "サ変接続":
                                kinds["サ変"].add(word)
                            if head[1] != "接尾":
                                kinds["接尾以外の名詞"].add(word)
                        if len(word) == 1:
                            # 1字の接頭詞（第・無・未）と、名詞の接尾（家・片・新）。
                            if head[0] == "接頭詞":
                                kinds["接頭詞"].add(word)
                            elif head[:2] == ["名詞", "接尾"]:
                                kinds["接尾"].add(word)
                if left == right:
                    lemma = head[0] in ("動詞","形容詞") and head[5] == "基本形"
                    noun = head[0] == "名詞"
                    if kinds is not None and lemma and head[0] == "動詞":
                        kinds["動詞"].add((key, word, head[4]))   # 活用の型（五段動詞・一段・カ変・クル…）
                        if head[4].startswith("一段"):
                            kinds["一段"].add((key, word))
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
    """L と propernoun の読みと表記の組。"""
    return {pair for name in ("L", "proper") for pair in source_dictionary(directory / name)}

def l_entries(path):
    """L の見出しと候補を、L の並びのまま注釈つきで返す。数値変換（#）やプログラム実行の
    候補もそのまま残す。送り仮名ブロック（[…]）は使わない。"""
    entries = {}
    for line in read_text(path).splitlines():
        if line.startswith(";") or " /" not in line or not line.endswith("/"):
            continue
        key, body = line.split(" /", 1)
        candidates = []
        for item in body[:-1].split("/"):
            if item.startswith("["):
                break
            word, _, note = item.partition(";")
            if word:
                candidates.append((word, note or None))
        if candidates:
            entries[key] = candidates
    return entries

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
    mozc_spellings = set(evidence)
    for key, candidates in by_key.items():
        for word in sorted(candidates, key=lambda w: (candidates[w][0],w)):
            add_word(key, word)
    del by_key
    pairs = [line.split("\t")[:2] for filename in ("manual.tsv", "net.tsv")
             for line in (directory / filename).read_text(encoding="utf-8-sig").splitlines()
             if not line.startswith("#") and line.count("\t") >= 1]
    pairs = [(key, word) for key, word in pairs if key and word]
    known = reference(directory)
    rows = [row for row in corpus.load_corpus(corpus_path or rules / "corpus.tsv", full=True)
            if row[1] >= CORPUS_MIN]
    attested = [row[0] for row in rows]
    # 生成の根拠は原本の表記と実文の語だけ。生成した語を次の根拠にはしない。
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
    # 読みの組み立てと接辞の読みは、L を含む原本から学ぶ。Mozc のカタカナ語は収録しないが、
    # データ・クラブのような部品の読みに使う。
    lexicon = [(k, w) for k, b in entries.items() if KANA.fullmatch(k) for w in b]
    lexicon += sorted(kinds["カタカナ語"]) + sorted(p for p in known if KANA.fullmatch(p[0]))
    words = defaultdict(set)
    for key, word in lexicon:
        words[key].add(word)
    derived_affixes = list(affixes(common, words))
    exclude = {line.split("\t")[0] for line in (rules / "corpus-exclude.tsv").read_text(encoding="utf-8").splitlines()
               if line and not line.startswith("#")}
    derived_corpus = list(corpus_words(rows, lexicon, kinds, {w for _, w in known}, exclude))
    if used is not None:
        used |= {word for _, word in derived_corpus}
    del words, common, lexicon, rows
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
    for key, word in derived_compounds + derived_affixes:
        add(key, word)
    # 実文の語は別ファイル（SKK-JISYO.plus.wikipedia）に書く。他の原本にもある組は本体に残す。
    lmap = l_entries(directory / "L")
    wiki = defaultdict(list)
    for pair in derived_corpus:
        for key, word in [pair] + list(boundaries(*pair)):
            if word not in entries.get(key, {}) and all(w != word for w, _ in lmap.get(key, ())) \
                    and (word, None) not in wiki[key]:
                wiki[key].append((word, None))

    # 誤登録（SKK-JISYO.wrong）と、L にはなく同梱しない propernoun にある組を除く。
    # words.tsv の指定は残す。
    wrong = set(source_dictionary(directory / "wrong"))
    in_l = {(key, word) for key, candidates in lmap.items() for word, _ in candidates}
    proper = set(source_dictionary(directory / "proper")) - in_l
    # 「…t」の見出しの候補が、どの仮名で送る形か（て・た…か、「っ」か）。
    forms = set(known) | set(kinds["一段"])
    forms.update((k, w) for k, b in entries.items() if KANA.fullmatch(k) for w in b)
    okuri = okuri_kana(set(entries) | set(lmap),
                       lambda key: list(entries.get(key, {})) + [w for w, _ in lmap.get(key, ())],
                       forms, kinds["一段"], kinds["動詞"], mozc_spellings, kinds["名詞以外"])
    # どの仮名で送る形も原本にない「…t」の候補（「すべt /失言/」など）は、L のものを除いて捨てる。
    unsupported = {(k, w) for k, b in entries.items() if re.fullmatch(r"[ぁ-ゖー]+t", k)
                   for w in b if not okuri.get((k, w)) and (k, w) not in in_l}
    removed = defaultdict(int)
    for pair in wrong | proper | unsupported:
        key, word = pair
        if pair not in explicit and word in entries.get(key, {}):
            del entries[key][word]
            removed["wrong" if pair in wrong else "proper" if pair in proper else "unsupported"] += 1

    # 候補の順は words.tsv の指定 → L → その他の原本・生成語。
    merged = {}
    for key in set(entries) | set(lmap):
        bucket = entries.get(key, {})
        out, seen = [], set()
        notes = dict(lmap.get(key, ()))
        def push(word, note):
            if word not in seen:
                seen.add(word)
                out.append((word, note))
        for word in bucket:
            if (key, word) in explicit:
                push(word, notes.get(word))
        for word, note in lmap.get(key, ()):
            push(word, note)
        for word in bucket:
            push(word, None)
        if out:
            merged[key] = out
    blocks = okuri_blocks(merged, okuri)
    print(f"誤登録 {removed['wrong']:,} 組、propernoun と重複 {removed['proper']:,} 組、"
          f"送りの根拠のない …t {removed['unsupported']:,} 組を除外 / 送り仮名ブロック {len(blocks):,} 見出し / "
          f"連結語 {len(set(derived_compounds)):,} 組、接辞 {len(derived_affixes):,} 組、"
          f"実文の語 {sum(map(len, wiki.values())):,} 組を生成")
    return merged, dict(wiki), blocks

# 「…t」の見出しで送りの最初に来る仮名。
T_ROW = "たちつてと"

def okuri_kana(keys, candidates, forms, ichidan, verbs=(), mozc=(), nonnoun=()):
    """「…t」の見出しの各候補が、どの仮名で始まる送りを取るか。「すべt」なら全・総は「て」、
    滑は「っ」（滑って）。た行で送る形（全て・当たる・且つ）は原本の読みと表記の組から、
    一段動詞の語幹（食べ・居・着）は「て・た」、つ・う・る で終わる五段動詞と「行く」は「っ」。

    動詞かどうかと活用の型は Mozc の動詞（verbs: 読み・表記・活用の型）で決める。句は末尾の
    動詞で決める（弁が立つ → 立つ、涙が出る → 出る）。Mozc が動詞以外としてだけ持つ表記
    （mozc に表記があり動詞でない: 且つ・有難う・早く）は送りを足さない。Mozc にない形だけ
    語尾から推定する。名詞の交ぜ書き（花托 の 花たく）は送りとみなさない。nonnoun は Mozc が
    名詞以外として持つ表記（平たい）で、同じ読みの漢字表記（平体）があっても送りとみなす。"""
    by_word = defaultdict(set)
    for key, word, conj in verbs:
        by_word[word].add((key, conj))

    def conjugations(key, word):
        """末尾の動詞の活用の型。読みも合う動詞を優先し、なければ表記だけで引く。"""
        tails = [word[i:] for i in range(len(word)) if i == 0 or not KANA.fullmatch(word[i])]
        for tail in tails:
            found = {conj for k, conj in by_word.get(tail, ()) if key.endswith(k)}
            if found:
                return found
        for tail in tails:
            if KANJI.search(tail) and tail in by_word:
                return {conj for _, conj in by_word[tail]}
        return None

    def sends(stem, word, ending):
        key, form = stem + ending, word + ending
        conj = conjugations(key, form)
        if conj is None:
            if form in mozc:
                return set()       # Mozc では動詞でない（且つ・有難う・早く）
            # Mozc にない形は語尾から推定する。
            if ending == "る":
                return set("てた") if re.search(r"[いきぎしじちにひびみりえけげせぜてねへべめれ]$", word) else {"っ"}
            if ending == "う":
                return set() if set(word) & set("問請乞恋訪給") else {"っ"}
            if ending == "く":
                return {"っ"} if stem[-1] in "いゆ" else set()
            return set()           # 「…つ」は下の表記の組から「つ」だけ付く
        out = set()
        for c in conj:
            if ending == "る" and c.startswith(("一段", "カ変")):
                out |= set("てた")
            elif c.startswith(("五段", "四段", "ラ変")):
                if ending == "つ":
                    out |= set(T_ROW + "っ")
                elif ending == "る":
                    out.add("っ")
                # 問う・請う・乞う・恋う・訪う・給う は「問うて」と送る。Mozc は 言う（ゆう）も
                # ウ音便とするが「言って」と送るので、活用の型でなく字で分ける。
                elif ending == "う" and not set(word) & set("問請乞恋訪給"):
                    out.add("っ")
                elif ending == "く" and ("促音便" in c or stem[-1] in "いゆ" and word[-1] in "行逝往"):
                    out.add("っ")    # 行く・成り行く
        return out

    by_key = defaultdict(set)
    for key, word in forms:
        by_key[key].add(word)
    stems = defaultdict(set, {("き", "来"): set("てた"), ("し", "為"): set("てた")})
    for key, word in forms:
        for i in range(1, len(key)):
            rest = key[i:]
            if key[i] in T_ROW and len(word) > len(rest) and word.endswith(rest) and KANA.fullmatch(rest):
                head = word[:-len(rest)]
                # 交ぜ書き（花托 の 花たく）は送りではない。
                if word not in nonnoun and any(
                        len(w) > len(head) and w.startswith(head) and re.fullmatch(r"[一-龯々]+", w[len(head):])
                        for w in by_key[key]):
                    continue
                stems[key[:i], head].add(key[i])
    found = {}
    for key in keys:
        if not re.fullmatch(r"[ぁ-ゖー]+t", key):
            continue
        stem = key[:-1]
        for word in candidates(key):
            kana = set(stems.get((stem, word), ()))
            if (stem + "る", word + "る") in ichidan:
                kana |= set("てた")
            else:
                for ending in "つるうく":
                    if (stem + ending, word + ending) in forms:
                        kana |= sends(stem, word, ending)
            found[key, word] = kana
    return found

def okuri_blocks(merged, okuri):
    """「っ」で送る候補と た行で送る候補が同じ「…t」に混ざる見出しに、送り仮名ブロックを付ける。
    macSKK などは送り仮名が一致するブロックの候補を先に出すので、「すべ*て」では全・総が、
    「すべ*って」では滑が先に出る。"""
    blocks = {}
    for key, candidates in merged.items():
        if not re.fullmatch(r"[ぁ-ゖー]+t", key):
            continue
        sends = {word: set(okuri.get((key, word), ())) for word, _ in candidates}
        # L の注釈で旧字・異体字とされた字（總;「総」の旧字）は、もとの字と同じ仮名で送る。
        for word, note in candidates:
            m = re.search(r"「(.+?)」の(?:旧字|異体字)", note or "")
            if m and m.group(1) in sends:
                sends[word] |= sends[m.group(1)]
        kinds = set().union(*sends.values())
        if "っ" not in kinds or not kinds & set(T_ROW):
            continue
        blocks[key] = [(kana, [w for w, _ in candidates if kana in sends[w]]) for kana in "っ" + T_ROW]
        blocks[key] = [(kana, words) for kana, words in blocks[key] if words]
    return blocks

# 実文の語は、この数以上の記事に出たものを採る。
CORPUS_MIN = 5
# 「〜時・〜後・〜中」「〜方面・〜以外・〜最大」のように、前の語を選ばずに付いて句を作る
# 字と語。L の採録基準（「青山方面」「〜以外」「〜全部」）でも一語としない。
PHRASE_TAILS = set("時後前中内上下外間頃際等側毎初")
PHRASE_TAIL_WORDS = ("以前", "以後", "以降", "以来", "以外", "以上", "以下", "以内", "方面", "方向",
                     "付近", "周辺", "全体", "全部", "全域", "出身", "所属", "在住", "最大", "最小",
                     "最高", "最低", "最長", "最短", "最多", "最少", "最強", "最初", "最後", "向け",
                     "同様", "並み", "自体", "程度", "多数", "向き", "自身",
                     # 方角と範囲（交差点以東・コルドバ近郊・ロシア全土・海岸線沿い・中国各地）
                     "以東", "以西", "以南", "以北", "近郊", "全土", "一帯", "各地", "沿い",
                     # 全体と双方（チームメイト全員・行政全般・選手一同・賛否双方）
                     "全員", "全般", "一同", "双方", "両方",
                     # 時期（開業当初・閉館時点・弥生末期・連載終盤・リーグ戦前半・決戦前日・四月下旬）
                     "当初", "時点", "初期", "末期", "前半", "後半", "序盤", "終盤",
                     "前日", "当日", "前夜", "上旬", "中旬", "下旬", "初旬", "近辺", "最悪", "最良",
                     # 数や「の」が続く語（メジャー通算・政界屈指・業界有数）と、述語（同社在籍・大統領在任）
                     "通算", "屈指", "有数", "在籍", "在任", "在学",
                     # 範囲の中での順位と位置（町内最古・球団史上最年少・成績最下位・アフリカ最南端）。
                     # 「〜初」（球界初・同校初）は1字の語尾に入れている。
                     "最古", "最新", "最年少", "最年長", "最上位", "最下位", "最先端",
                     "最北端", "最南端", "最東端", "最西端", "現在",
                     # 範囲の中の方角と周り（広東省北部・南国市中心部・関節周囲・太平洋沿岸）と時期（配信時期）。
                     # 北西部・南東部 なども含む。
                     "北部", "南部", "東部", "西部", "中部", "中央部", "中心部", "周囲", "沿岸", "時期")
# 副詞的に使う語のうち、辞書の複合語の前部にも出るので phrase_heads の基準では拾えないが、
# 抜き取りでは8割以上が句だった語（若干変更・現在確認・最近体調・常時サングラス・一番有名）。
# すぐ後ろの1字と合わせて辞書の語になるもの（一方向・一方的・現在地・最近傍・一切経・従来型・一番星）は
# その語の頭なので除かない。
PHRASE_HEAD_WORDS = ("若干", "現在", "最近", "常時", "一番", "場合", "全員", "一切", "半ば", "一方",
                     "以前", "今後", "将来", "従来", "毎回", "毎週", "一時期")
# 最後の1字の部品が、位置を表す語（機体横・本殿奥・ゴール左）なら句。
PHRASE_TAIL_PARTS = set("横奥左右脇隣")
# 数と助数詞（数名・一本・二人・数百人・数年・数回）。名詞の後に付けば句（若者数名・ナイフ一本・
# 壮士数百人）。第・全・毎の付く数（第二部・全五回）、日付（三月十五日）、語の一部の「数」（奇数年・
# 複数回）は除く。「数・何」で始まる数は、動作の名詞の前に付いても句（数年勤務・数回殴打・何回連続）。
# 具体的な数は語を作ることが多い（十年戦争・一日契約・百回記念）。
QUANTITY = re.compile(r"(?:数|何|[一二三四五六七八九十百千万]+|数[十百千万]+|十数)"
                      r"(?:人|名|つ|本|台|枚|冊|個|匹|頭|羽|隻|機|件|回|度|年|ヶ月|か月|カ月|ヵ月|日|週間|"
                      r"時間|分|秒|社|校|店|軒|曲|作|話|試合|点|カ国|か国|ヶ国|ヵ国)")
QUANTITY_END = re.compile(f"(?:{QUANTITY.pattern})$")
NOT_COUNTED = re.compile(r"[第全毎同準各数何一二三四五六七八九十百千万年月奇偶整複少多半]$")

# 断片とみなす前後の文字の偏り。「お茶の|水女子大学」は直前2字が、「随時務|める」は直後の
# 1字がほぼ決まっている。本当の語の前後には助詞や句読点を除いてもいろいろな字が来る。
FRAGMENT_LEFT = 0.8
FRAGMENT_RIGHT = 0.5
# 外国の人名の片側を含む語（クロード・|ガニオン監督、娘セシリー|・…）とみなす割合。
# 片仮名で始まる語の直前、片仮名で終わる語の直後が・＝である記事の割合を見る。
NAME_JOINED = 0.5
# 人を表す語と外国の人名の組（娘アメリア・父サンデーサイレンス・哲学者キケロ、ピアース博士・ドゴール将軍）。
# 実文で片仮名の人名の前によく付く語と、後によく付く肩書き（多くは Mozc の 名詞,接尾可能,人名）と配役の「役」
# （クマール役。一般的な片仮名語の ヒロイン役・エース役 は残る）。
# 片仮名の側が地名（フランス大統領）なら残し、Mozc で一般的な普通名詞（画家グループ・監督デビュー）なら
# 人名の継ぎ目（・＝）が隣に来る記事が2割未満のとき残す。
NAME_BEFORE = set("父 母 娘 息子 妻 夫 兄 弟 姉 妹 長男 次男 三男 長女 次女 祖父 祖母 叔父 叔母 伯父 孫 甥 姪 "
                  "父親 母親 恋人 友人 未亡人 王妃 妃 王女 皇后 皇太子 国王 皇帝 女王 君主 宰相 首相 大統領 "
                  "将軍 司令官 指揮官 艦長 監督 映画監督 主人公 画家 詩人 作家 小説家 劇作家 作曲家 建築家 "
                  "彫刻家 歴史家 哲学者 数学者 物理学者 化学者 天文学者 古生物学者 探検家 政治家 実業家 "
                  "弁護士 医師 宣教師 司教 司祭 神父 牧師 祭司 皇妃 女優 俳優 歌手 巨匠 指導者 旧姓 本名".split())
NAME_AFTER = set("大統領 首相 外相 長官 知事 判事 博士 医師 神父 牧師 枢機卿 騎手 夫妻 "
                 "将軍 元帥 提督 大将 中将 少将 大佐 中佐 少佐 大尉 中尉 軍曹 艦長 司令 司令官 役".split())
NAME_JOINED_LOW = 0.2
# Mozc のコストがこれ未満の片仮名の普通名詞は、一般的な語とみなす（ヒロイン 4567、人名のアメリア 6654）。
COMMON_COST = 6000

def phrase_heads(words, spellings, kinds):
    """実文では多くの語の前に付くのに、辞書の複合語の前部にはほとんど現れない語のうち、
    副詞的なもの（初めて・対して・結局・全て・当時・同じ・近い・以降）。これで始まる語は句とみなす。
    Mozc で副詞的にも使う名詞は、ほかの名詞の用法（以降・多数 の 名詞,一般）があっても数える。"""
    def head(word):
        for i in range(2, len(word) - 1):
            if word[:i] in spellings and word[i:] in spellings:
                return word[:i]
    seen = Counter(filter(None, map(head, words)))
    lexical = Counter(filter(None, map(head, spellings)))
    # 名詞の接尾としてだけ載る用法（近い の「〜近い」）は、形容詞の「近い」を名詞にしない。
    other = kinds["名詞以外"] - kinds["接尾以外の名詞"]
    return {h for h, n in seen.items() if n >= 100 and lexical[h] < 0.02 * n
            and (h in kinds["副詞可能"] or h in other or h in kinds["副詞・連体詞"]
                 or re.search(r"[てでくにず]$", h))}

def prefix_only(kinds, tail, head):
    """語の前にだけ付く1字（第・無・未・横）。Mozc で接頭詞としてだけ使い（名詞の接尾がない）、
    読みの分かっている連結語でも後ろより前に付くことがずっと多い字。これで終わる語は
    「学会第|1回」「運行無|し」のような切れ端。"""
    def count(stats, char):
        return sum(stats.get(char, {}).values())
    return {c for c in kinds["接頭詞"] - kinds["接尾"] if count(tail, c) < 0.25 * count(head, c)}

def name_and_role(word, joined_left, joined_right, kinds):
    """人を表す語と外国の人名の組（娘アメリア・ピアース博士）か。"""
    m = re.fullmatch(r"([一-龯々]+)([ァ-ヺー]{2,})", word)
    if m and m.group(1) in NAME_BEFORE:
        name, joined = m.group(2), joined_right
    else:
        m = re.fullmatch(r"([ァ-ヺー]{2,})([一-龯々]+)", word)
        if not (m and m.group(2) in NAME_AFTER):
            return False
        name, joined = m.group(1), joined_left
    if name in kinds["カタカナの地名"]:
        return False
    return joined >= NAME_JOINED_LOW or name not in kinds["一般的なカタカナ語"]

def counted(word, kinds):
    """数と助数詞を含む句（若者数名・壮士数百人、数年勤務・数回殴打）か。"""
    m = QUANTITY_END.search(word)
    if m and m.start() >= 2 and not NOT_COUNTED.search(word[:m.start()]):
        return True
    m = QUANTITY.match(word)
    return (bool(m) and word[0] in "数何" and len(word) - m.end() >= 2
            and word[m.end():] in kinds["サ変"])

def corpus_words(rows, lexicon, kinds, known_words, exclude):
    """Wikipedia の本文に出た、辞書が丸ごと持たない語に読みを付ける。

    部品は名詞として使える表記に限る（「撃退する為」「丸い棒」のような句を除く）。1字の部品は
    語の先頭か末尾に1つまで。読みは記事冒頭に書かれた読みを優先し、なければ部品の辞書の読みと、
    部品が前後に付くときの読みの実例から組み立てる。根拠の足りない語は採らない。次も除く。
    - 副詞的な語で始まる句（初めて動画・対して手術・若干変更）と、前後の文字が決まっている断片
    - 姓＋名の形の語、固有名詞だけに使う部品を含む語（geo・station・propernoun の範囲）
    - 時間・空間の字や「方面・以外・同様・最古・北部・〜初」で終わる語、サ変動詞の活用（減少し・損傷し手術）
    - 数と助数詞を含む句（若者数名・数年勤務）
    - 語の前にだけ付く字で終わる切れ端（学会第・運行無）、外国の人名の片側を含む語（ガニオン監督）、
      人を表す語と外国の人名の組（娘アメリア・ピアース博士）
    - 語の仮名を含まない読み（トンカ豆 → もしくは）
    - data/corpus-exclude.tsv の語（「*」で始まる行はその文字列を含む語）"""
    readings = corpus.index(lexicon)
    tail, head = corpus.positional(lexicon, readings)
    other = kinds["名詞以外"] - kinds["名詞"]
    proper = kinds["固有名詞"] - kinds["普通名詞"]
    nouns = {w: r for w, r in readings.items() if w not in other and not KANA.fullmatch(w)}
    spellings = {w for w in readings if len(w) >= 2} | {w for w in known_words if len(w) >= 2}
    heads = tuple(phrase_heads([row[0] for row in rows], spellings, kinds))
    family = frozenset(kinds["姓"])   # 長尾家 の け
    # 語の前にだけ付く字（学会第）と位置の字（機体横）。最後の1字の部品がこれなら除く。
    tail_parts = prefix_only(kinds, tail, head) | PHRASE_TAIL_PARTS
    parts_excluded = tuple(w[1:] for w in exclude if w.startswith("*"))
    for word, _, left, right, lead, joined_left, joined_right in rows:
        # 「減少し」「記載せ」はサ変動詞の活用。名詞の「全消し」「取り寄せ」は残る。
        # 「変化する温度」のような、する・される を含む語は句。「損傷し手術」は連用形で切れる句。
        if word[-1] in "しせ" and word[:-1] in readings or re.search(r"する|した|して|され", word):
            continue
        if any(run[i:] in kinds["サ変"] and run[i:] + "し" not in readings
               for run in re.findall(r"[一-龯々]+(?=し[一-龯々ァ-ヺ])", word)
               for i in range(len(run) - 1)):
            continue
        if parts_excluded and any(p in word for p in parts_excluded):
            continue
        if (word in readings or word in exclude or word[-1] in PHRASE_TAILS
                or word.endswith(PHRASE_TAIL_WORDS) or word.startswith(heads)
                or any(word.startswith(h) and word[:len(h) + 1] not in spellings for h in PHRASE_HEAD_WORDS)
                or left >= FRAGMENT_LEFT or right >= FRAGMENT_RIGHT
                or not corpus.NOMINAL.fullmatch(word)):
            continue
        if (KATAKANA.match(word) and joined_left >= NAME_JOINED
                or KATAKANA.fullmatch(word[-1]) and joined_right >= NAME_JOINED
                or name_and_role(word, joined_left, joined_right, kinds)):
            continue
        if counted(word, kinds):
            continue
        keys, parts = corpus.compose(word, nouns, tail, head, family)
        if lead and corpus.spells_out(word, lead):
            # 記事に書かれた読みを使う。組み立てた読みと違えば記事の読みが正しい。ただし組み立てた
            # 読みが記事の読みを頭か尾に含んで長ければ、記事の読みは表記の一部にだけ付いている
            # （'''株式会社産業再生機構'''（さんぎょうさいせいきこう）、全国保証株式会社）。
            keys = [k for k in keys if len(k) > len(lead) and (k.startswith(lead) or k.endswith(lead))] or [lead]
            if not parts:
                segs = corpus.segmentations(word, nouns)
                parts = segs[0] if segs else ()
        keys = [key for key in keys if corpus.spells_out(word, key)]
        if not keys or not parts:
            continue
        single = [i for i, part in enumerate(parts) if len(part) == 1]
        if len(single) > 1 or any(0 < i < len(parts) - 1 for i in single):
            continue
        if len(parts) > 1 and parts[-1] in tail_parts:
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
    "ぜんけし":"全消し", "ぜんけs":"全消", "ざしょうじこ":"座礁事故", "しきんかくほ":"資金確保",
    # 分け方と家名の読み、記事冒頭の読みが表記の一部にだけ付く語。人を表す語と一般的な片仮名語・地名の組は残る
    "かくかぞく":"各家族", "もとこうかん":"元高官", "もーがんけ":"モーガン家", "とりぐらふさん":"トリグラフ山",
    "かぶしきがいしゃさんぎょうさいせいきこう":"株式会社産業再生機構",
    "がかぐるーぷ":"画家グループ", "ふらんすだいとうりょう":"フランス大統領", "えーすやく":"エース役",
    "げんざいちじょうほう":"現在地情報", "いちにちけいやく":"一日契約",
    # SKK の接尾辞・接頭辞変換用の見出し
    ">ぶそく":"不足", ">しっぱい":"失敗", "むだん>":"無断", ">しゃ":"社",
    # L から取り込んだ語と、「っ」の送りの扱い
    "かいいんせい":"会員制", "すべt":"全", "かt":"勝", "たべt":"食べ", "きt":"着", "おもt":"思",
    # 送り仮名で終わる名詞の送りあり見出し
    "とりけs":"取り消", "てつづk":"手続",
})

# 送り仮名ブロック。（見出し, 送り仮名, そのブロックに入る候補）
BLOCK_CHECKS = [("すべt", "て", "全"), ("すべt", "っ", "滑"), ("おもt", "っ", "思"), ("かt", "っ", "買"),
                ("かt", "つ", "且"), ("かt", "て", "勝"), ("かt", "っ", "駆")]
# 入ってはいけないブロック。且つ は動詞でなく、花たく は 花托 の交ぜ書き、出る は一段。
BLOCK_ABSENT = [("かt", "っ", "且"), ("かt", "た", "且"), ("かt", "て", "且"), ("かt", "た", "花"),
                ("なおかt", "っ", "尚且"), ("なみだがでt", "っ", "涙が出")]

# 入れてはいけない組。L の誤登録、根拠のない直積、句の途中での送り、送りの根拠のない …t。
ABSENT = [
    ("できすぎ", "出来杉"), ("わきあいあい", "和気合い合い"),
    ("きやくひょうかりれき", "規約評価履歴"), ("ひようかいはつてじゅん", "費用開発手順"),
    ("もやがk", "靄が"), ("うしろd", "後ろ"), ("すべt", "失言"),
    # Wikipedia の本文に出る句と切れ端（副詞的な語で始まる、範囲の語や前にだけ付く字で終わる、
    # サ変の連用形で切れる）
    ("とうじえんしゅつ", "当時演出"), ("おなじきげん", "同じ起源"), ("こうさてんいとう", "交差点以東"),
    ("がっかいだい", "学会第"), ("うんこうなし", "運行無"), ("そんしょうしてじゅつ", "損傷し手術"),
    # 外国の人名の片側を含む語と、記事冒頭の読みの取り違え
    ("がにおんかんとく", "ガニオン監督"), ("むすめせしりー", "娘セシリー"), ("もしくは", "トンカ豆"),
    ("けっこうぜんじつ", "決行前日"),
    # 人を表す語と外国の人名の組、数と助数詞を含む句、範囲の中での順位、副詞的な語で始まる句
    ("むすめあめりあ", "娘アメリア"), ("ぴあーすはかせ", "ピアース博士"), ("わかものすうめい", "若者数名"),
    ("すうねんきんむ", "数年勤務"), ("ちょうないさいこ", "町内最古"), ("きゅうかいはつ", "球界初"),
    ("いごさっかかつどう", "以後作家活動"), ("じゃっかんへんこう", "若干変更"), ("かんとんしょうほくぶ", "広東省北部"),
    ("くまーるやく", "クマール役"),
    # 分け方と家名の読み、記事冒頭の読みの誤り
    ("かくいえぞく", "各家族"), ("もとだかかん", "元高官"), ("もーがんか", "モーガン家"),
    ("さんぎょうさいせいきこう", "株式会社産業再生機構"),
]

def validate(main, wiki, blocks):
    def words(key):
        return {word for d in (main, wiki) for word, _ in d.get(key, ())}
    for key, kana, word in BLOCK_CHECKS:
        if word not in dict(blocks.get(key, ())).get(kana, ()):
            raise ValueError(f"検証失敗 {key} の [{kana}] ブロックに {word} がない")
    for key, kana, word in BLOCK_ABSENT:
        if word in dict(blocks.get(key, ())).get(kana, ()):
            raise ValueError(f"検証失敗 {key} の [{kana}] ブロックに {word} は入れない")
    for key, word in CHECKS.items():
        if word not in words(key):
            raise ValueError(f"検証失敗 {key} → {word}")
    for key, word in ABSENT:
        if word in words(key):
            raise ValueError(f"検証失敗 {key} → {word} は収録しない")
    if not any(w.startswith("北海道札幌市中央区北一条西") for w in words("0600001")):
        raise ValueError("先頭ゼロの郵便番号がありません")
    numeric = sum(bool(re.fullmatch(r"[0-9]{7}",k)) for k in main)
    if numeric < 100000:
        raise ValueError("郵便番号データが不完全です")
    return numeric

def write_dict(path, entries, title, blocks=None):
    header = (";; -*- mode: fundamental; coding: utf-8 -*-\n"
              f";; {title}. GPL-3.0-only, see LICENSE. Modified 2026 and later from the sources in NOTICE/sources.txt.\n"
              ";; Source and build scripts: https://github.com/gitusp/skk-jisyo-plus\n")
    okuri = re.compile(r"^[ぁ-ゖー]+[a-z]+$")
    ari, nasi = [], []
    for key in entries:
        (ari if okuri.fullmatch(key) else nasi).append(key)
    with path.open("w",encoding="utf-8",newline="\n") as f:
        f.write(header)
        for section, keys in (("okuri-ari",sorted(ari,reverse=True)),("okuri-nasi",sorted(nasi))):
            f.write(f";; {section} entries.\n")
            for key in keys:
                line = key + " /" + "".join(w + (";" + n if n else "") + "/" for w, n in entries[key])
                for kana, words in (blocks or {}).get(key, ()):
                    line += f"[{kana}/" + "".join(w + "/" for w in words) + "]/"
                f.write(line + "\n")

def zip_member(archive, name, data):
    # Fixed metadata keeps equal builds byte-identical on the same Python/zlib.
    info = zipfile.ZipInfo(name, (1980, 1, 1, 0, 0, 0))
    info.create_system = 3
    info.external_attr = 0o100644 << 16
    archive.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=7)

def publish(built, output):
    main, wiki, blocks = built
    numeric = validate(main, wiki, blocks)
    output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output) as tmp:
        temp = Path(tmp)
        files = {"SKK-JISYO.plus": main, "SKK-JISYO.plus.wikipedia": wiki}
        for name, entries in files.items():
            write_dict(temp / name, entries, name, blocks if name == "SKK-JISYO.plus" else None)
        target = temp / "skk-jisyo-plus.zip"
        with zipfile.ZipFile(target,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=7) as z:
            for name in files:
                zip_member(z, name, (temp / name).read_bytes())
            zip_member(z, "README.md", (ROOT / "README.md").read_bytes())
            zip_member(z, "LICENSE", (ROOT / "LICENSE").read_bytes())
            for note in sorted((ROOT / "NOTICE").glob("*.txt")):
                zip_member(z, "NOTICE/"+note.name, note.read_bytes())
        with zipfile.ZipFile(target) as z:
            if z.testzip() is not None:
                raise ValueError("ZIP 検証失敗")
        sizes = {name: (temp / name).stat().st_size for name in files}
        os.replace(target,output / target.name)
    print(f"本体 {len(main):,} 見出し・{sizes['SKK-JISYO.plus']:,} bytes（7桁見出し {numeric:,}）/ "
          f"Wikipedia {len(wiki):,} 見出し・{sizes['SKK-JISYO.plus.wikipedia']:,} bytes")
    return sizes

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
            publish(build(directory), args.output)

if __name__ == "__main__":
    main()
