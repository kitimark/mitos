"""Looks for a wrong "no" about Lean in real code: deletes one declaration, lets Lean read its file again, and asks mitos who leads to it.

    python3 eval/ir/lean/deleted.py <mitos> <built Lean project> [--seed 1] [--count 300] [--seconds 300]

What breaks without a declaration depends on it. So a complete answer of `mitos ask <file>:<line> --back` has to have each of these. Only the same file is looked at.
It prints what an answer lacks, and a person reads that: a command is known here by its first line at the margin, so a long text or `open A in` can look like one.
"""
import argparse, json, os, random, re, subprocess, sys, time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lines import declarations, kept

a = argparse.ArgumentParser()
a.add_argument("mitos"); a.add_argument("project")
a.add_argument("--seed", type=int, default=1); a.add_argument("--count", type=int, default=300); a.add_argument("--seconds", type=int, default=300)
o = a.parse_args()
began = time.time()
def run(args, **more): return subprocess.run(args, cwd=o.project, capture_output=True, text=True, **more)
path = run(["lake", "env", "printenv", "LEAN_PATH"]).stdout.strip()

def errors(text):
    r = run(["lean", "-DmaxErrors=100000", "--stdin"], input=text, env=dict(os.environ, LEAN_PATH=path))
    return {int(n) for n in re.findall(r"<stdin>:(\d+):\d+: error", r.stdout + r.stderr)}

def ask(place):
    r = run([o.mitos, "ask", place, "--back", "--all", "--json", "--use", "lean"], stdin=subprocess.DEVNULL)
    try: j = json.loads(r.stdout)
    except ValueError: return None
    return j[0] if isinstance(j, list) else j

texts = {f: open(os.path.join(o.project, f)).read().split("\n") for f in run(["git", "ls-files", "*.lean"]).stdout.split()}
known = {f: list(declarations(ls)) for f, ls in texts.items()}
before, names = {}, {}

def one(job):
    f, (first, line, end) = job
    if time.time() - began > o.seconds: return None
    ls = texts[f]
    if f not in before: before[f] = errors("\n".join(ls))
    broken = errors("\n".join(kept(ls, [job[1]]))) - before[f]
    if not broken: return "nothing breaks", job, []
    j = ask(f"{f}:{line + 1}")
    if not j or "reached" not in j: return "no answer", job, []
    if not j.get("complete"): return "open", job, []
    got = {x["name"].split("/")[-1] for x in j["reached"]} | {n.split("/")[-1] for p in j.get("parts", []) for n in p["reached"]} | {j["start"]["name"].split("/")[-1]}
    lacks = []
    for b in sorted(broken):
        d = next((d for d in known[f] if d[1] < b <= d[2]), None)
        if d is None:
            if f.split("/")[-1] not in got: lacks.append((b, "a command"))
            continue
        if (f, d[1]) not in names: names[f, d[1]] = ((ask(f"{f}:{d[1] + 1}") or {}).get("start") or {}).get("name", "?")
        n = names[f, d[1]].split("/")[-1]
        if n not in got and not any(g.startswith(n + ".") for g in got): lacks.append((b, n))
    return ("LACKS" if lacks else "right"), job, lacks

jobs = [(f, d) for f, ds in known.items() for d in ds]
random.Random(o.seed).shuffle(jobs)
with ThreadPoolExecutor(4) as pool: rows = [r for r in pool.map(one, jobs[:o.count]) if r]
print(f"{len(jobs)} declarations, {len(rows)} deleted:", ", ".join(f"{n} {what}" for what, n in Counter(r[0] for r in rows).most_common()))
for what, (f, d), lacks in rows:
    if what == "LACKS": print(f"{f}:{d[1] + 1} {texts[f][d[1]][:80]} lacks {lacks[:5]}")
