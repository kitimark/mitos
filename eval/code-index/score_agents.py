#!/usr/bin/env python3
"""Scores the runs of agents.py: score_agents.py <out.jsonl> <key folder with get, manifest and resolve>"""
import collections, json, os, re, statistics as st, sys

runs = [json.loads(l) for l in open(sys.argv[1])]
key = {q: set(open(os.path.join(sys.argv[2], q)).read().split()) for q in ("get", "manifest", "resolve")}
cells = collections.defaultdict(list)
for r in runs:
    pat = r"(?:Mitos|MitosRun)\.[\w.']+" if r["q"] == "resolve" else r"[\w./-]+\.go:\d+"
    got = {x.removeprefix("./") for x in re.findall(pat, r["answer"] or "")}
    r["miss"], r["wrong"] = len(key[r["q"]] - got), len(got - key[r["q"]])
    r["used"] = sum("mitos " in re.sub(r"\S*/mitos", "", t) and bool(re.search(r"\bmitos (callers|handler|uses|trace|impact)\b", t)) for t in r["tools"])
    cells[r["q"], r["arm"]].append(r)
f = lambda v: f"{st.median(v):>9,.0f} ({min(v):,.0f}-{max(v):,.0f})"
for (q, a), rs in cells.items():
    print(f"{q:9}{a:7} n={len(rs)} exact={sum(not r['miss'] and not r['wrong'] for r in rs)}"
          f" | start {st.median(r['start'] for r in rs):,.0f} | end{f([r['end'] for r in rs])} | input over all calls{f([r['input_sum'] for r in rs])}"
          f" | output{f([r['output'] for r in rs])} | commands{f([len(r['tools']) for r in rs])} | usd {st.median(r['usd'] for r in rs):.3f}"
          f" | used the tool in {sum(r['used'] > 0 for r in rs)}")
    for r in rs:
        if r["miss"] or r["wrong"]:
            print("      run", r["run"], "missed", r["miss"], "wrong", r["wrong"])
print("total usd", round(sum(r["usd"] for r in runs), 2))
