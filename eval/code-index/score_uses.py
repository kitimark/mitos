#!/usr/bin/env python3
"""Compares the uses in the Lean facts with the pairs of LeanOracle.lean.

    score_uses.py <facts.tsv> <pairs.tsv> [<name> <scan of today's mitos impact>]
"""
import collections, sys

syms, defs, idx = [], {}, set()
for l in open(sys.argv[1]):
    f = l.rstrip("\n").split("\t")
    if f[0] == "sym":
        syms.append(f[1])
    elif f[0] == "def":
        defs[syms[int(f[5])]] = f[1]
    elif f[0] == "ref" and f[6] != "-1":
        idx.add((syms[int(f[6])], syms[int(f[5])]))
clean = lambda n: n.replace("«", "").replace("»", "")
idx = {(clean(a), clean(b)) for a, b in idx}
defs = {clean(k): v for k, v in defs.items()}
tally = collections.Counter()
for l in open(sys.argv[2]):
    a, b, k = l.rstrip("\n").split("\t")
    a, b = clean(a), clean(b)
    if a in defs and b in defs:
        tally[k, (a, b) in idx] += 1
for k in ("code", "proof"):
    y, n = tally[k, True], tally[k, False]
    print(f"{k:5} {y + n} compiled uses, the index has {y} ({100 * y / (y + n):.1f}%)")
