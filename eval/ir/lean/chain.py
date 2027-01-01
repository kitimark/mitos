"""The same as deleted.py over three files: what breaks in A, in a file B that imports A, and in a file C that imports B.

    python3 eval/ir/lean/chain.py <mitos> <built Lean project> [--seed 1] [--count 100] [--seconds 300]

One declaration of A is deleted, and then all that breaks, until Lean takes the file. Then B is read with the new A, and C with the new B. Each declaration that had to go
depends on the first one, so a complete answer of `mitos ask --back` has it. And where Lean says that it does not know the name, the name is used: `mitos uses` has to have
that one, also if the answer is open.
"""
import argparse, json, os, random, re, shutil, subprocess, sys, tempfile, time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lines import COMMAND, declarations, kept

a = argparse.ArgumentParser()
a.add_argument("mitos"); a.add_argument("project")
a.add_argument("--seed", type=int, default=1); a.add_argument("--count", type=int, default=100); a.add_argument("--seconds", type=int, default=300)
o = a.parse_args()
began, project = time.time(), os.path.realpath(o.project)

def run(args, **more): return subprocess.run(args, capture_output=True, text=True, **{"cwd": project, **more})
paths = run(["lake", "env", "printenv", "LEAN_PATH"]).stdout.strip().split(":")
built = os.path.join(project, ".lake/build/lib/lean")
files = [f for f in run(["git", "ls-files", "*.lean"]).stdout.split() if os.path.exists(os.path.join(built, f[:-5] + ".olean"))]
texts = {f: open(os.path.join(project, f)).read().split("\n") for f in files}
known = {f: list(declarations(ls, commands=True)) for f, ls in texts.items()}
module = {f[:-5].replace("/", "."): f for f in files}
importers = {f: [] for f in files}
for f, ls in texts.items():
    for l in ls:
        if m := re.match(r"(?:public )?(?:meta )?import (?:all )?([\w.«»]+)\s*$", l):
            if m[1] in module: importers[module[m[1]]].append(f)

def ask(args):
    r = run([o.mitos, *args, "--json", "--use", "lean"], stdin=subprocess.DEVNULL)
    try: j = json.loads(r.stdout)
    except ValueError: return None
    return j[0] if isinstance(j, list) else j
def word_of(f, d):
    m = re.search(r"\b(?:def|theorem|instance|abbrev|structure|class|inductive|opaque)\s+([\w.'?!]+)", texts[f][d[1]])
    return m[1].split(".")[-1] if m else ""
names = {}
def name(f, d):
    # What a command uses is used by its file.
    if COMMAND.match(texts[f][d[1]]): return f
    if (f, d) not in names: names[f, d] = ((ask(["ask", f"{f}:{d[1] + 1}", "--back"]) or {}).get("start") or {}).get("name")
    return names[f, d]

before = {}
def broken_before(f):
    """What already fails as it stands: lean runs here without the options of Lake."""
    if f not in before:
        r = run(["lean", "-DmaxErrors=100000", f], env=dict(os.environ, LEAN_PATH=":".join(paths)))
        before[f] = [d for n in re.findall(r"\.lean:(\d+):\d+: error", r.stdout + r.stderr) for d in known[f] if d[0] < int(n) <= d[2]]
    return before[f]

def settle(tree, f, gone):
    """Delete what breaks in this file until Lean takes it. Gives the lines with an error that names something unknown, or nothing if that does not end."""
    first, sure = True, set()
    for _ in range(12):
        src = os.path.join(tree, "src", f)
        # Not through the link into the project.
        if os.path.islink(src): os.remove(src)
        open(src, "w").write("\n".join(kept(texts[f], [d for g, d in gone if g == f] + broken_before(f))))
        out = os.path.join(tree, "lib", f[:-5])
        for e in (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig", ".ilean"):
            if os.path.lexists(out + e): os.remove(out + e)
        r = run(["lean", "-DmaxErrors=100000", f"--root={tree}/src", "-o", out + ".olean", "-i", out + ".ilean", src],
                env=dict(os.environ, LEAN_PATH=":".join([os.path.join(tree, "lib")] + [p for p in paths if os.path.realpath(p) != os.path.realpath(built)])))
        errors = [(int(n), t) for n, t in re.findall(r"\.lean:(\d+):\d+: error[^:]*: (.*)", r.stdout + r.stderr)]
        if first: sure = {(n, m[1]) for n, t in errors if (m := re.match(r"Unknown (?:identifier|constant) `([^`]*)`", t))}; first = False
        if not errors: return sure if r.returncode == 0 else None
        more = {(f, d) for n, _ in errors for d in known[f] if d[0] < n <= d[2]} - gone
        if not more:
            if os.environ.get("WHY"): print("not settled:", f, [(n, t[:80]) for n, t in errors][:2])
            return None
        gone |= more
    return None

def one(job):
    if time.time() - began > o.seconds: return None
    (fa, d), pick = job
    r = random.Random(pick)
    word = word_of(fa, d)
    bs = importers[fa]
    near = [b for b in bs if word and any(word in l for l in texts[b])]
    b = r.choice(near or bs)
    cs = [c for c in importers[b] if c != fa]
    chain = [fa, b] + ([r.choice(cs)] if cs else [])
    tree = tempfile.mkdtemp(prefix="chain")
    try:
        shutil.copytree(built, os.path.join(tree, "lib"), copy_function=os.symlink)
        # A file can take the text of another one, as `include_str` does.
        shutil.copytree(project, os.path.join(tree, "src"), copy_function=os.symlink, symlinks=True, ignore=shutil.ignore_patterns(".lake", ".git", ".mitos"))
        gone, direct = {(fa, d)}, {}
        for k, f in enumerate(chain):
            gone_before = set(gone)
            sure = settle(tree, f, gone)
            if sure is None: return "not settled", fa, d, []
            # Another one that went can have the same last name.
            if k < 2 and not any(word_of(*g) == word for g in gone_before - {(fa, d)}):
                for n, x in sure:
                    if x.split(".")[-1].strip("✝") == word: direct.setdefault(f, set()).add(n)
    finally: shutil.rmtree(tree, ignore_errors=True)
    here = f"{fa}:{d[1] + 1}"
    lost = []
    u = ask(["uses", here])
    if u and "uses" in u:
        has = {x["name"].split("/")[-1] for x in u["uses"]} | {x["at"].rsplit(":", 1)[0] for x in u["uses"]}
        for f, ns in direct.items():
            for n in ns:
                e = next((e for e in known[f] if e[0] < n <= e[2]), None)
                x = e and name(f, e)
                if x and x.split("/")[-1] not in has and not any(x.split("/")[-1].startswith(h + ".") for h in has) or not e and f not in has: lost.append(("uses", f"{f}:{n}", x))
    others = gone - {(fa, d)}
    j = ask(["ask", here, "--back", "--all"])
    if not j or "reached" not in j: return ("LACKS" if lost else "no answer"), fa, d, lost
    if not j.get("complete"): return ("LACKS" if lost else "open"), fa, d, lost
    got = {x["name"].split("/")[-1] for x in j["reached"]} | {n.split("/")[-1] for p in j.get("parts", []) for n in p["reached"]} | {j["start"]["name"].split("/")[-1]}
    for f, e in others:
        x = name(f, e)
        if x and x.split("/")[-1] not in got and not any(g.startswith(x.split("/")[-1] + ".") for g in got): lost.append(("ask", f"{f}:{e[1] + 1}", x))
    return ("LACKS" if lost else "right, and in another file too" if any(f != fa for f, _ in others) else "right" if others else "nothing breaks"), fa, d, lost

words = {f: set(re.findall(r"[\w'?!]+", "\n".join(ls))) for f, ls in texts.items()}
# One without a name, such as an instance, can act anywhere. Another one is only tried if a file that imports it has its word.
jobs = [(f, d) for f, ds in known.items() for d in ds if importers[f] and not COMMAND.match(texts[f][d[1]]) and (not (w := word_of(f, d)) or any(w in words[b] for b in importers[f]))]
random.Random(o.seed).shuffle(jobs)
with ThreadPoolExecutor(4) as pool: rows = [r for r in pool.map(one, [(j, o.seed * 100003 + i) for i, j in enumerate(jobs[:o.count])]) if r]
print(f"{len(jobs)} declarations, {len(rows)} deleted:", ", ".join(f"{n} {w}" for w, n in Counter(r[0] for r in rows).most_common()))
for what, f, d, lost in rows:
    if what == "LACKS": print(f"{f}:{d[1] + 1} {texts[f][d[1]][:70]} lacks {lost[:4]}")
