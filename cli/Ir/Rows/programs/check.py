#!/usr/bin/env python3
"""Runs the small programs, one function for each row, and compares what ran with what the rows say.

  check.py <mitos-ir> <reader of js> <reader of go> <reader of c> [js|go|c|cpp]...

Exits 1 if a function gets to `hit` and the rows say that it cannot. That is a wrong row. `open` and `too wide` are printed."""
import collections, os, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__))
ir, readers, only = sys.argv[1], dict(zip(("js", "go", "c", "cpp"), sys.argv[2:5] + sys.argv[4:5])), sys.argv[5:]
runs = {"js": ["node", "--no-warnings", "rows.ts"], "go": ["go", "run", "."], "c": ["sh", "-c", "d=$(mktemp -d) && clang -w -o $d/rows rows.c -lpthread && $d/rows; rm -r $d"],
        "cpp": ["sh", "-c", "d=$(mktemp -d) && clang++ -std=c++20 -rdynamic -w -o $d/rows rows.cpp -lpthread && $d/rows; rm -r $d"]}
def out(cmd, **kw):
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=120, **kw)
    if r.returncode: sys.exit(f"{' '.join(cmd)}: {r.stderr[-2000:]}")
    return r.stdout
bad = 0
for lang in only or [x for x in ("js", "go", "c", "cpp") if readers.get(x)]:
    d = f"{here}/{lang}"
    ran = dict(l.split("\t") for l in out(runs[lang], cwd=d).strip().split("\n"))
    to, holes = collections.defaultdict(set), collections.defaultdict(set)
    for l in out([ir, "reach", readers[lang], d, "--links", "x"], env={**os.environ, "EXACT": "1"}).split("\n"):
        f = l.split("\t")
        if len(f) == 3: (holes[f[0]].add(f[2]) if f[1] == "?" else to[f[0]].add(f[1]))
    last = lambda n: n.split("/")[-1].split(".")[-1]
    names = {n for n in [*to, *holes] + [t for ts in to.values() for t in ts]}
    count = collections.Counter()
    for t, hit in ran.items():
        seen = {n for n in names if last(n) == t}; todo = list(seen); why = set()
        while todo:
            n = todo.pop(); why |= holes.get(n, set())
            for m in to.get(n, ()): 
                if m not in seen: seen.add(m); todo.append(m)
        says = "yes" if any(last(n) == "hit" for n in seen) else "open" if why else "no"
        k = "right" if says == hit else "WRONG NO" if says == "no" else "open" if says == "open" else "too wide"
        count[k] += 1
        if k != "right": print(f"{lang}\t{k}\t{t}\t{' | '.join(sorted(why)[:2]) if k == 'open' else ''}")
    bad += count["WRONG NO"]
    print(lang, dict(count))
sys.exit(1 if bad else 0)
