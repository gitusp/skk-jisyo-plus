#!/usr/bin/env python3
"""Inspect compound families and literal SKK keys in an L dictionary."""
import argparse
import gzip
import hashlib
import re
import zipfile
from collections import defaultdict
from pathlib import Path

from update import KANA


def read_l(path):
    data = path.read_bytes()
    if data.startswith(b"\x1f\x8b"):
        data = gzip.decompress(data)
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        text = data.decode("euc_jis_2004")
    return text, hashlib.sha256(data).hexdigest()


def parse(text, only=None):
    entries = defaultdict(set)
    for line in text.splitlines():
        if line.startswith(";") or " /" not in line or not line.endswith("/"):
            continue
        key, body = line.split(" /", 1)
        if only is not None and key not in only:
            continue
        for item in body[:-1].split("/"):
            if item.startswith("["):
                break
            word = item.partition(";")[0]
            if word and not word.startswith("("):
                entries[key].add(word)
    return entries


def families(entries):
    readings = defaultdict(set)
    for key, candidates in entries.items():
        if KANA.fullmatch(key):
            for candidate in candidates:
                readings[candidate].add(key)

    lefts, rights = defaultdict(set), defaultdict(set)
    examined = matched = 0
    han = re.compile(r"[一-龯々]{4,}")
    for word, keys in readings.items():
        if not han.fullmatch(word):
            continue
        examined += 1
        found = False
        for i in range(2, len(word) - 1):
            left, right = word[:i], word[i:]
            if left not in readings or right not in readings:
                continue
            if any(a + b in keys for a in readings[left] for b in readings[right]):
                lefts[left].add(right)
                rights[right].add(left)
                found = True
        matched += found
    return examined, matched, lefts, rights


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dictionary", type=Path, help="SKK-JISYO.L またはその gzip")
    parser.add_argument("--prefix", action="append", default=[], help="指定した前半語の実例")
    parser.add_argument("--suffix", action="append", default=[], help="指定した後半語の実例")
    parser.add_argument("--lookup", nargs=2, action="append", default=[], metavar=("KEY", "WORD"))
    parser.add_argument("--plus", type=Path, help="lookup の比較に使う plus の ZIP")
    args = parser.parse_args()
    source, checksum = read_l(args.dictionary)
    entries = parse(source)
    examined, matched, lefts, rights = families(entries)
    print("L (SHA-256):", checksum)
    print(f"漢字4字以上 {examined:,} 表記、そのうち読みと表記が二分できるもの {matched:,} 表記")
    print(f"前半語 {len(lefts):,} 種、後半語 {len(rights):,} 種、うち相手が1種類の後半語 {sum(len(v) == 1 for v in rights.values()):,} 種")
    for label, mapping, requested in (("前半", lefts, args.prefix), ("後半", rights, args.suffix)):
        ranked = sorted(mapping, key=lambda k: (-len(mapping[k]), k))
        print(label, " ".join(f"{k}({len(mapping[k])})" for k in ranked[:15]))
        for key in requested:
            parts = sorted(mapping.get(key, ()))
            examples = [key + p if label == "前半" else p + key for p in parts]
            print(f"{key} ({len(parts)})", " ".join(examples))
    if args.lookup:
        dictionaries = [("L", entries)]
        if args.plus:
            keys = {key for key, _ in args.lookup}
            with zipfile.ZipFile(args.plus) as archive:
                for name in sorted(n for n in archive.namelist() if n.startswith("SKK-JISYO.")):
                    dictionaries.append((name, parse(archive.read(name).decode("utf-8"), keys)))
        for key, word in args.lookup:
            print(key, word, " ".join(name + ("=有" if word in d.get(key, ()) else "=無") for name, d in dictionaries))


if __name__ == "__main__":
    main()
