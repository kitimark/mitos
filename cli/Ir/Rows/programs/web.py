#!/usr/bin/env python3
"""Runs the small servers and clients, and compares where each request or each client went with what the rows say.

  web.py <mitos-rows> <reader of js> <reader of go> [web-js|web-go|web-grpc]...

`web-js` needs `npm install`. Exits 1 if a handler ran and the rows do not lead there."""
import os, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__))
ir, readers, only = sys.argv[1], {"web-js": sys.argv[2], "web-go": sys.argv[3], "web-grpc": sys.argv[3]}, sys.argv[4:]
runs = {"web-js": ["node", "--no-warnings", "rows.ts"], "web-go": ["go", "run", "."], "web-grpc": ["go", "run", "."]}
bad = 0
for k in only or runs:
    d = f"{here}/{k}"
    ran = [l.split("\t") for l in subprocess.run(runs[k], cwd=d, capture_output=True, text=True, check=True).stdout.strip().split("\n")]
    names = sorted({n for _, ns in ran for n in ns.split()})
    asks = [(a, n) for a, _ in ran for n in names]
    out = subprocess.run([ir, "questions", readers[k], d], input="".join(f"{a}\t{n}\n" for a, n in asks), capture_output=True, text=True, check=True).stdout.strip().split("\n")
    says = {q: o.split()[0] for q, o in zip(asks, out)}
    lost = [(a, n, says[a, n]) for a, ns in ran for n in ns.split() if says[a, n] != "YES"]
    more = [(a, n) for a, ns in ran for n in names if n not in ns.split() and says[a, n] == "YES"]
    free = sum(says[a, n] == "OPEN" for a, ns in ran for n in names if n not in ns.split())
    for a, n, s in lost: print(f"{k}\t{'WRONG NO' if s == 'NO' else s}\t{a}\t{n}")
    for a, n in more: print(f"{k}\ttoo wide\t{a}\t{n}")
    print(k, f"{sum(len(ns.split()) for _, ns in ran) - len(lost)} right, {len(lost)} lost, {len(more)} too wide, {free} open")
    bad += sum(s == "NO" for *_, s in lost)
sys.exit(1 if bad else 0)
