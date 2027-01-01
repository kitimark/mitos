#!/usr/bin/env python3
"""why.py any <mitos-ir> <reader> <root> <text>: where what is not known comes from, for the places whose name has this text. WHY names another value, such as `object struct.a`, and STOP ends the solver early.
why.py way <file with EDGE lines> <from> <to>: a shortest way."""
import sys, subprocess, collections, signal
signal.signal(signal.SIGPIPE, signal.SIG_DFL)
def bfs(next_, start, goal):
    seen = {s: None for s in start}; q = collections.deque(start)
    while q:
        x = q.popleft()
        if goal(x):
            out = []
            while x is not None: out.append(x); x = seen[x]
            return out
        for y in next_.get(x, []):
            if y not in seen: seen[y] = x; q.append(y)
    return []
if sys.argv[1] == "any":
    if len(sys.argv) == 4: ir, text = "cat " + sys.argv[2], sys.argv[3]   # a file with the edges
    else: ir, rd, root, text = sys.argv[2:6]
    out = subprocess.run(ir.split() if ir.startswith("cat ") else [ir, "reach", rd, root, "main", "edges"], stderr=subprocess.DEVNULL, stdout=subprocess.PIPE, text=True).stdout
    back = collections.defaultdict(list); dark = set()
    rows = [l.split("\t") for l in out.splitlines()]
    start = {r[1] for r in rows if r[0] == "IS"}
    rows = [r for r in rows if r[0] != "IS"]
    dark = {r[0] for r in rows}
    for a, *bs in rows:
        for b in bs:
            if b in dark: back[b].append(a)
    hit = [d for d in dark if text in d]
    for h in hit[:3]: print("\n   <- ".join(x[:230] for x in reversed(bfs(back, [h], lambda x: x in start or not back.get(x)))) or h, "\n")
else:
    n = collections.defaultdict(list)
    for l in open(sys.argv[2]):
        if l.startswith("EDGE "): _, a, b = l.split(" ", 2); n[a].append(b.strip())
    print("\n -> ".join(x[:200] for x in reversed(bfs(n, [a for a in n if sys.argv[3] in a], lambda x: sys.argv[4] in x))))
