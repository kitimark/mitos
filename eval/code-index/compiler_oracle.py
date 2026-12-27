#!/usr/bin/env python3
"""The calls of generated gRPC client methods, as the Go compiler sees them.

Renames each method of each `XClient` interface, and of the type behind it, in the generated files.
Then it builds, renames the name at each position that the compiler rejects, and builds again until
the code compiles. The renamed positions outside generated files are the calls. No index, no Mitos
and no text search takes part. Every edit is in an overlay, so the checkout is not changed.

    compiler_oracle.py <checkout> <out.tsv> [<client interface>.<method>]
"""
import json, os, re, subprocess, sys, tempfile

root, out = os.path.abspath(sys.argv[1]), sys.argv[2]
only = sys.argv[3] if len(sys.argv) > 3 else None
SUF = "XRENAMED"
text, edits = {}, set()
tmp = tempfile.mkdtemp()


def load(p):
    if p not in text:
        text[p] = open(os.path.join(root, p), "rb").read().split(b"\n")
    return text[p]


def tracked(pat):
    return subprocess.check_output(["git", "-C", root, "ls-files", pat], text=True).split()


names = {}
for p in tracked("*.pb.go"):
    src = b"\n".join(load(p)).decode()
    for iface in re.findall(r"^func New(\w+Client)\(", src, re.M):
        m = re.search(r"^type %s interface \{\n(.*?)^\}" % iface, src, re.M | re.S)
        if not m:
            continue
        base = src[: m.start(1)].count("\n")
        for i, line in enumerate(m.group(1).split("\n")):
            n = re.match(r"\t(\w+)\(", line)
            if n and only in (None, f"{iface}.{n.group(1)}"):
                edits.add((p, base + i + 1, 2, n.group(1)))
                names.setdefault(p, set()).add((iface, n.group(1)))
        low = re.search(r"^func New%s\(.*?return &(\w+)\{" % iface, src, re.M | re.S).group(1)
        for d in re.finditer(r"^func \(\w+ \*%s\) (\w+)\(" % low, src, re.M):
            if (iface, d.group(1)) in names.get(p, ()):
                l = src[: d.start(1)].count("\n") + 1
                edits.add((p, l, d.start(1) - src.rfind("\n", 0, d.start(1)), d.group(1)))
seeds = set(edits)


def build():
    over = {}
    by = {}
    for p, l, c, n in edits:
        by.setdefault(p, []).append((l, c, n))
    for p, es in by.items():
        lines = list(load(p))
        for l, c, n in sorted(es, reverse=True):
            s = lines[l - 1]
            assert s[c - 1 : c - 1 + len(n)] == n.encode(), (p, l, c, n, s)
            lines[l - 1] = s[: c - 1 + len(n)] + SUF.encode() + s[c - 1 + len(n) :]
        q = os.path.join(tmp, p.replace("/", "__"))
        open(q, "wb").write(b"\n".join(lines))
        over[os.path.join(root, p)] = q
    o = os.path.join(tmp, "overlay.json")
    json.dump({"Replace": over}, open(o, "w"))
    r = subprocess.run(["go", "build", "-gcflags=-e", "-overlay", o, "./..."], cwd=root, text=True,
                       capture_output=True, env={**os.environ, "CGO_ENABLED": "0"})
    return r.returncode, r.stderr


other = []
for rnd in range(1, 40):
    code, err = build()
    new = set()
    other = []
    for line in err.split("\n"):
        m = re.match(r"(\S+\.go):(\d+):(\d+): (.*)", line)
        if not m:
            continue
        p = os.path.relpath(os.path.join(root, m.group(1)), root)
        u = re.search(r"\.(\w+) undefined \(type .* has no field or method \w+", m.group(4))
        if u:
            new.add((p, int(m.group(2)), int(m.group(3)), u.group(1)))
        else:
            other.append(line)
    new -= edits
    print(f"round {rnd}: exit {code}, {len(new)} new positions, {len(other)} other errors", flush=True)
    if code == 0 or not new:
        break
    edits |= new
print("\n".join(other[:20]))
calls = sorted(e for e in edits - seeds)
with open(out, "w") as f:
    f.write("# path\tline\tcolumn\tmethod\n")
    for e in calls:
        f.write("\t".join(map(str, e)) + "\n")
print(len(calls), "positions; build", "clean" if code == 0 else "NOT clean")
