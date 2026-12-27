#!/usr/bin/env python3
"""Scores `mitos-code calls` against the compiler's list, and `gopls implementation` for each handler.

    score_calls.py <compiler.tsv> <calls.tsv> <checkout> [<gopls>]
"""
import collections, os, re, subprocess, sys

comp, calls, root = sys.argv[1:4]
want = [(p, int(l), m) for p, l, _, m in (l.rstrip("\n").split("\t") for l in open(comp) if l[0] != "#")
        if not p.endswith((".pb.go", ".pb.gw.go"))]
got = collections.defaultdict(list)
for r in (l.rstrip("\n").split("\t") for l in open(calls)):
    p, l = r[0].rsplit(":", 1)
    got[(p, int(l))].append(r)
tally, ops = collections.Counter(), {}
for p, l, m in want:
    r = next((r for r in got[(p, l)] if r[1].endswith("#" + m)), None)
    where = "in test/" if p.startswith("test/") else "production"
    state = "not asked" if r is None else f"{len(r[3].split(','))} handler" if r[3] else "stopped"
    tally[where, state] += 1
    if r and r[3]:
        ops[r[2]] = r[3]
for k, v in sorted(tally.items()):
    print(*k, v)
print(len(ops), "operations with a handler")
if len(sys.argv) > 4:
    ok = 0
    for op, h in sorted(ops.items()):
        svc, m = op.strip("/").split("/")
        # The server interface method, found by text in the file that names the operation.
        f = subprocess.check_output(["grep", "-rl", "--include=*.pb.go", f'"{op}"', "."], cwd=root, text=True).split()[0]
        src = open(os.path.join(root, f)).read()
        i = src.index(f"type {svc.split('.')[-1]}Server interface")
        j = re.compile(r"^\t%s\(" % m, re.M).search(src, i).start() + 1
        out = subprocess.run([sys.argv[4], "-remote=auto", "implementation", f"{f}:#{len(src[:j].encode())}"],
                             cwd=root, text=True, capture_output=True).stdout
        hits = sorted({":".join(os.path.relpath(x, root).split(":")[:2]) for x in out.split("\n")
                       if x and ".pb.go" not in x and "/mocks/" not in x and "_test.go" not in x})
        ok += hits == [h]
        if hits != [h]:
            print("  differs", op, "mitos-code", h, "gopls", hits)
    print(ok, "of", len(ops), "are gopls's only implementation outside generated code, mocks and tests")
