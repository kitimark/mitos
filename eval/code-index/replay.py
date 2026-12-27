#!/usr/bin/env python3
"""How much of a real change could links have shown?  replay.py <facts.tsv> <checkout> <repo with history>

For each commit of 2 to 20 files that still exist, it takes each changed file in turn and asks whether some
other file of the commit is linked to it: by a Lean use, or because one file names the other's path."""
import collections, os, re, subprocess, sys

facts, root, hist = sys.argv[1:4]
git = lambda d, *a: subprocess.check_output(["git", "-C", d, *a], text=True)
syms, defs, uses = [], {}, collections.defaultdict(set)
rows = [l.rstrip("\n").split("\t") for l in open(facts)]
for f in rows:
    if f[0] == "sym": syms.append(f[1])
    elif f[0] == "def": defs[int(f[5])] = f[1]
for f in rows:
    if f[0] == "ref" and int(f[5]) in defs and defs[int(f[5])] != f[1]:
        uses[f[1]].add(defs[int(f[5])])
files = set(git(root, "ls-files").split("\n")) - {""}
base = collections.Counter(os.path.basename(p) for p in files)
names = {}
for p in files:
    names.setdefault(p, p)
    b = os.path.basename(p)
    if base[b] == 1 and "." in b: names.setdefault(b, p)
text = collections.defaultdict(set)
for p in files:
    try: t = open(os.path.join(root, p), encoding="utf-8").read()
    except (UnicodeDecodeError, IsADirectoryError, FileNotFoundError): continue
    for w in set(re.findall(r"[\w./-]*[\w-]\.\w+", t)):
        for c in (w, w.lstrip("./"), os.path.normpath(os.path.join(os.path.dirname(p), w)), os.path.basename(w)):
            if c in names and names[c] != p: text[p].add(names[c]); break
link = lambda g, a, b: b in g[a] or a in g[b]
n = 0; tally = collections.Counter(); kinds = collections.defaultdict(collections.Counter)
kind = lambda p: "Lean" if p.endswith(".lean") else "docs" if p.endswith(".md") else "scripts and CI" if p.endswith((".sh", ".py", ".yml", ".js")) else "data and config"
for c in git(hist, "log", "origin/main", "--name-only", "--format=tformat:@").split("@"):
    fs = [f for f in c.split("\n") if f in files]
    if not 2 <= len(fs) <= 20: continue
    n += 1
    for a in fs:
        o = [b for b in fs if b != a]
        k = "Lean use" if any(link(uses, a, b) for b in o) else "path named" if any(link(text, a, b) for b in o) else "no link"
        tally[k] += 1; kinds[kind(a)][k] += 1
s = sum(tally.values())
print(n, "commits,", s, "changed files:", {k: f"{v} ({100*v/s:.0f}%)" for k, v in tally.most_common()})
for k, v in kinds.items(): print("  ", k, sum(v.values()), dict(v))
fan = collections.Counter(len(set(uses[p]) | {q for q in uses if p in uses[q]}) for p in files if p.endswith(".lean") and p in set(defs.values()))
l = sorted(fan.elements()); print("Lean neighbours of a file: median", l[len(l)//2], "max", l[-1])
t = collections.Counter()
for p in files: 
    for q in text[p]: t[p] += 1; t[q] += 1
l = sorted(t[p] for p in files); print("path neighbours: median", l[len(l)//2], "max", l[-1])
