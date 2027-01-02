#!/usr/bin/env python3
"""compare.py <program> <edges> <links>: each call that really happened, against what `mitos-ir reach .. --links` says.
A call is right if the link is there, open if the caller has an open place, and wrong if neither is so. Exceptions leave a function without a word,
so after a longjmp or a throw the caller can be another one, and that counts as a call through other code: the call does not come back into it.
"""
import subprocess, sys, collections, fileinput, glob
prog, edges, links = sys.argv[1:4]
at, size = collections.defaultdict(list), {}
for l in subprocess.run(["nm", "-S", prog], capture_output=True, text=True).stdout.splitlines():
    p = l.split()
    if len(p) == 4 and p[2] in "tTwWvVuiI": at[int(p[0], 16)].append(p[3]); size[int(p[0], 16)] = int(p[1], 16)
to, holes, fns = collections.defaultdict(set), set(), set()
for l in open(links, errors="replace"):
    a, b, *_ = l.rstrip("\n").split("\t")
    short = lambda n: n.rsplit("/", 1)[-1].removesuffix(" (not taken)")
    if b == "?": holes.add(short(a))
    else: to[short(a)].add(short(b))
n, wrong = collections.Counter(), []
pairs = collections.defaultdict(bool)
files = glob.glob(edges + ".*") or sys.exit(f"no file {edges}.*")
for l in fileinput.input(files):
    a, b, c = (int(x, 16) for x in l.split())
    pairs[a, b] |= a <= c <= a + size.get(a, 0)
for (a, b), direct in sorted(pairs.items()):
    A, B = at.get(a, []), at.get(b, [])
    if a == 0: n["from outside"] += 1; continue
    if not A or not B: n["no name"] += 1; continue
    if not direct: n["through other code"] += 1; continue
    if any(y in to[x] for x in A for y in B): n["right"] += 1
    elif any(x in holes for x in A): n["open"] += 1
    else: n["WRONG"] += 1; wrong.append((A[0], B[0]))
print(dict(n), "functions with an open place:", len(holes))
for w in wrong[: int(sys.argv[4]) if len(sys.argv) > 4 else 15]: print("  ", *w)
