"""Write the ledger of one commit of Mitos as TSV: ledger.py <repo> <commit>. Imports come from a pattern, CI rows by hand."""
import re, subprocess, sys
repo, rev = sys.argv[1:3]
git = lambda *a: subprocess.check_output(["git", "-C", repo, *a])
SRC = [("root", "gate"), ("root", "gate-test"), ("root", "tools"), ("core", "core"), ("run", "run"), ("acme", "examples/acme"),
       ("score", "eval/score"), ("diff", "eval/diff"), ("mutants", "eval/mutants")]
CHECK = {"root": ("lake build / lake test", "pull request"), "core": ("lake --dir core build", "pull request"),
         "run": ("lake --dir run test", "pull request"), "acme": ("mitos-gate sandbox build", "pull request"),
         "score": ("lake --dir eval/score build", "pull request"), "diff": ("lake --dir eval/diff test", "pull request"),
         "mutants": ("lake --dir eval/mutants test", "pull request"), "cases": ("mitos-mutants (mutation run)", "nightly only"),
         "cheats": ("mitos-gate cheats", "pull request")}
files = [l.split("\t") for l in git("ls-tree", "-r", rev).decode().splitlines()]
lean = [(m.split()[2], p) for m, p in files if p.endswith(".lean") and "testdata" not in p]
raw = subprocess.run(["git", "-C", repo, "cat-file", "--batch"], input="\n".join(b for b, _ in lean).encode(), stdout=subprocess.PIPE).stdout
text, i = {}, 0
for _, p in lean:
    j = raw.index(b"\n", i); n = int(raw[i:j].split()[2]); text[p] = raw[j + 1:j + 1 + n].decode(errors="replace"); i = j + 2 + n
unit, mod = {}, {}
for p in text:
    if p.startswith("eval/mutants/cases"): unit[p] = "cases"; mod[p] = p; continue
    if p.startswith("eval/cheats"): unit[p] = "cheats"; mod[p] = p; continue
    for u, d in sorted(SRC, key=lambda x: -len(x[1])):
        if p.startswith(d + "/"): unit[p] = u; mod[p] = p[len(d) + 1:-5].replace("/", "."); break
byname = {}
for p in unit: byname.setdefault(mod[p], []).append(p)
IMP = re.compile(r"^(?:public )?(?:meta )?import (?:all )?([\w.«»]+)", re.M)
units = sorted(set(unit.values())) + ["ci"]
print("U", *units, sep="\t")
row = lambda *a: print("L", *a, sep="\t")
for p, u in unit.items():
    row(u, "holds", p, p); row(u, "builds", CHECK[u][0], p)
    for m in IMP.findall(text[p]):
        qs = byname.get(m, []); same = [q for q in qs if unit[q] == u]
        for q in same or qs: row(u, "imports", p, q)
for u, (c, s) in CHECK.items(): row("ci", "runs-on", c, s)
