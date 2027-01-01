#!/usr/bin/env python3
"""compare.py <program> <edges> <links>: each call that really happened, against what `mitos-ir reach .. --links` says.
A call is right if the link is there, open if the caller has an open place, and wrong if neither is so. Exceptions leave a function without a word,
so after a longjmp or a throw a caller can be another one: `after a jump` is a pair where a caller further up has the link."""
import subprocess, sys, collections
prog, edges, links = sys.argv[1:4]
at = collections.defaultdict(list)
for l in subprocess.run(["nm", prog], capture_output=True, text=True).stdout.splitlines():
    p = l.split()
    if len(p) == 3 and p[1] in "tTwWvVuiI": at[int(p[0], 16)].append(p[2])
to, holes, fns = collections.defaultdict(set), set(), set()
for l in open(links, errors="replace"):
    a, b, *_ = l.rstrip("\n").split("\t")
    short = lambda n: n.rsplit("/", 1)[-1].removesuffix(" (not taken)")
    if b == "?": holes.add(short(a))
    else: to[short(a)].add(short(b))
n, wrong = collections.Counter(), []
for l in sorted(set(open(edges))):
    a, b = (int(x, 16) for x in l.split())
    A, B = at.get(a, []), at.get(b, [])
    if a == 0: n["from outside"] += 1; continue
    if not A or not B: n["no name"] += 1; continue
    if any(y in to[x] for x in A for y in B): n["right"] += 1
    elif any(x in holes for x in A): n["open"] += 1
    else: n["WRONG"] += 1; wrong.append((A[0], B[0]))
print(dict(n), "functions with an open place:", len(holes))
for w in wrong[: int(sys.argv[4]) if len(sys.argv) > 4 else 15]: print("  ", *w)
