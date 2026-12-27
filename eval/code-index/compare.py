#!/usr/bin/env python3
"""Compares the compiler's list of client method uses with the index's, place by place.

    compare.py <compiler.tsv> <facts.tsv> <checkout>
"""
import collections, os, sys

comp, facts, root = sys.argv[1:4]
syms, defs, refs = [], {}, []
for l in open(facts):
    f = l.rstrip("\n").split("\t")
    if f[0] == "sym":
        syms.append(f[1])
    elif f[0] == "def":
        defs[int(f[5])] = f[1]
    elif f[0] == "ref":
        refs.append(f)
starts = {}


def col(p, byte, line):
    if p not in starts:
        b = open(os.path.join(root, p), "rb").read()
        starts[p] = [0] + [i + 1 for i, c in enumerate(b) if c == 10]
    return byte - starts[p][line - 1] + 1


# A method of a client interface that a .pb.go file declares, or of the type behind it.
idx = {}
for f in refs:
    s = syms[int(f[5])]
    t = s.split("`/")[-1]
    if "Client#" in t and (t.endswith(".")) and t.count("#") == 1 and defs.get(int(f[5]), "").endswith(".pb.go"):
        if not f[1].endswith((".pb.go", "_test.go")):
            idx[(f[1], int(f[4]), col(f[1], int(f[2]), int(f[4])))] = t
c = {}
for l in open(comp):
    if l[0] != "#":
        p, a, b, m = l.rstrip("\n").split("\t")
        if not p.endswith(".pb.go"):
            c[(p, int(a), int(b))] = m


def kind(p):
    return "mocks" if "/mocks/" in p else "gateway" if p.endswith(".pb.gw.go") else "source"


for name, only in (("both", set(c) & set(idx)), ("compiler only", set(c) - set(idx)), ("index only", set(idx) - set(c))):
    print(f"{name:14}", len(only), dict(collections.Counter(kind(k[0]) for k in only)))
    if name != "both":
        for k in sorted(only)[:25]:
            print("   ", *k, c.get(k) or idx[k])
