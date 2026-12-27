#!/usr/bin/env python3
"""Turns Lean's own reference index, the `.ilean` files of a build, into the facts of mitos-code.

    ileanfacts.py <checkout> <built checkout> [<pairs.tsv of LeanOracle.lean>] > facts.tsv

The index has only the uses that the source names. With the pairs, a use that only the compiled
declaration has is a `ref` at the name of the declaration that uses it.

`lake build` writes the index, so a file that the build did not compile is a `skip`.
"""
import json, os, re, subprocess, sys

root, built = sys.argv[1:3]
pairs = sys.argv[3] if len(sys.argv) > 3 else None
syms = {}
out = []


def sym(s):
    if s not in syms:
        syms[s] = len(syms)
        out.append(f"sym\t{s}")
    return syms[s]


files = [p for p in subprocess.check_output(["git", "-C", root, "ls-files", "-z", "*.lean"]).decode().split("\0") if p]
tracked = set(files)
ilean = {}
for d in subprocess.check_output(["find", built, "-path", "*/packages", "-prune", "-o", "-name", "*.ilean",
                                  "-path", "*/build/lib/lean/*", "-print"], text=True).split("\n"):
    if d:
        pkg, mod = d.split("/.lake/build/lib/lean/")
        pkg = os.path.relpath(pkg, built)
        # A library can keep its sources in a folder of its own (`srcDir`).
        lake = os.path.join(built, pkg, "lakefile.toml")
        dirs = re.findall(r'^srcDir = "(.*)"', open(lake).read(), re.M) if os.path.exists(lake) else []
        for s in [".", *dirs]:
            p = os.path.normpath(os.path.join(pkg, s, mod[:-6] + ".lean"))
            if p in tracked:
                ilean.setdefault(p, d)
version = None
defs, refs, seen = [], [], set()
for p in files:
    if p not in ilean:
        continue
    x = json.load(open(ilean[p]))
    version = x["version"]
    src = open(os.path.join(root, p), encoding="utf-8", newline="").read()
    if src != open(os.path.join(built, p), encoding="utf-8", newline="").read():
        continue
    seen.add(p)
    lines = src.split("\n")
    start = [0]
    for l in lines:
        start.append(start[-1] + len(l.encode()) + 1)

    def at(l, c):  # the index counts UTF-16 units
        return start[l] + len(lines[l].encode("utf-16-le")[: 2 * c].decode("utf-16-le").encode())

    # Version 6 is a flat list: a key, then its places. A key that starts with 0 is a constant.
    assert version == 6, version
    for k, v in zip(x["references"][::2], x["references"][1::2]):
        if k[0] != 0:
            continue
        name = k[2]
        d = v["definition"]
        if d:
            a = at(d[0], d[1])
            defs.append((p, a, at(d[2], d[3]) - a, d[0] + 1, name))
        for u in v["usages"]:
            a = at(u[0], u[1])
            refs.append((p, a, at(u[2], u[3]) - a, u[0] + 1, name, u[4] if len(u) > 4 else None))
if pairs:
    at_def = {d[4].replace("«", "").replace("»", ""): d for d in defs}
    named = {(r[5], r[4]) for r in refs}
    for x in open(pairs):
        user, used = (at_def.get(n.replace("«", "").replace("»", "")) for n in x.split("\t")[:2])
        if user and used and (user[4], used[4]) not in named:
            refs.append((*user[:4], used[4], user[4]))
for p, a, n, l, s in defs:
    i = sym(s)
    out.append(f"def\t{p}\t{a}\t{n}\t{l}\t{i}")
for p, a, n, l, s, w in refs:
    i, j = sym(s), sym(w) if w else -1
    out.append(f"ref\t{p}\t{a}\t{n}\t{l}\t{i}\t{j}")
print(f"tool\tlean ilean v{version}" + (" and environment" if pairs else ""))
print("\n".join(out))
for p in files:
    if p not in seen:
        print(f"skip\t{p}")
