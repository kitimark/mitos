#!/usr/bin/env python3
"""Import graph of cli/: edges, depth, fan-in/out, and what each file has below it.
   tests-graph.py <cli folder>"""
import re, sys, pathlib
cli = pathlib.Path(sys.argv[1])
fs = sorted(cli.glob('Cli/**/*.lean')) + sorted(cli.glob('Mitos/**/*.lean')) + [cli/'Main.lean']
mod = lambda p: '.'.join(p.relative_to(cli).with_suffix('').parts)
src = {mod(p): p.read_text() for p in fs}
imp = {m: [(k, x) for k, x in re.findall(r'^((?:public |meta )*)import (\S+)', t, re.M)] for m, t in src.items()}
own = {m: sorted({x for k, x in v if x in src and 'meta' not in k}) for m, v in imp.items()}
depth = {}
def d(m):
    if m not in depth: depth[m] = 0; depth[m] = 1 + max((d(x) for x in own[m]), default=-1)
    return depth[m]
def below(m, seen=None):
    seen = set() if seen is None else seen
    for x in own[m]:
        if x not in seen: seen.add(x); below(x, seen)
    return seen
for m in src: d(m)
inn = {m: sum(m in own[x] for x in own) for m in src}
print(f'{"module":18}{"lines":>6}{"depth":>6}{"in":>4}{"out":>4}{"below":>6}  imports (redundant ones in brackets)')
for m in sorted(src, key=lambda m: (depth[m], m)):
    red = {x for x in own[m] if any(x in below(y) for y in own[m] if y != x)}
    print(f'{m:18}{src[m].count(chr(10)):6}{depth[m]:6}{inn[m]:4}{len(own[m]):4}{len(below(m)):6}  ' +
          ' '.join(f'[{x}]' if x in red else x for x in own[m]) + '   | ' + ' '.join(sorted({x for k, x in imp[m] if x not in src})))
