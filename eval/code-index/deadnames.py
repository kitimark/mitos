#!/usr/bin/env python3
"""Names that a change removes and that some file still mentions.

    deadnames.py <repo> <base> <head>          the report for one change
    deadnames.py <repo> --unknown <rev>        full names that nothing declares, whoever removed them
    deadnames.py <repo> --replay <ref> [json]  the same for every commit of <ref>, and what became of each mention

It reads source text only, so it needs no build and runs on any commit. A name is dead when the base declares
it and the head does not. A mention is the end of a dead name and the end of no name that the head declares. A
file path is dead when the head has no such file.

In Lean code the compiler refuses a dead name, so only comments and strings count there, except in the mutant and
cheat cases, which the normal build does not compile. A name without a dot counts only between backticks."""
import collections, json, re, subprocess, sys

ID = r"[^\W\d][\w'!?₀-₉]*"
DOT = rf"(?:{ID}|«[^»\n]+»)(?:\.(?:{ID}|«[^»\n]+»))*"
MOD = r"(?:(?:private|protected|public|meta|noncomputable|partial|unsafe|scoped|local|nonrec|@\[[^\]]*\]|@\[expose\])\s+)*"
DECL = re.compile(rf"^\s*{MOD}(?:def|theorem|lemma|abbrev|structure|class inductive|class|inductive|instance|opaque|axiom|syntax|elab|macro)\s+({DOT})")
SCOPE = re.compile(rf"^\s*{MOD}(namespace|section|mutual|end)\b[ \t]*({DOT})?")
FIELD = re.compile(rf"^\s+(?:\|\s*)?(?:private\s+|protected\s+)?({ID})\s*(?:\(|:|$|\{{)")
CTOR = re.compile(rf"\|\s*({ID})")
PATH = re.compile(r"(?<![\w/.-])(?:\.{0,2}/)*((?:[\w.-]+/)+[\w.-]+\.(?:lean|md|sh|py|yml|tsv|toml|json|go|js))(?![\w/-])")
WORD = re.compile(DOT)
CASE = re.compile(r"eval/(mutants/cases|cheats)/")


CODE = re.compile(r"""/-|--[^\n]*|r(#*)"|"|'(?:\\[^\n]{1,6}?|[^\\\n])'""")
STRING = re.compile(r'(?:\\.|[^"\\])*"?', re.S)
COMMENT = re.compile(r"/-|-/")


def split(text):
    """The code of a Lean text, and its comments and strings. Each keeps the line breaks of the text."""
    code, other, i = [], [], 0
    def put(a, b, isother):
        t = text[a:b]; blank = "\n" * t.count("\n") or " "
        code.append(blank if isother else t); other.append(t if isother else blank)
    while m := CODE.search(text, i):
        put(i, m.start(), False)
        t, j = m.group(), m.end()
        if t == "/-":
            depth = 1
            while depth and (c := COMMENT.search(text, j)): depth += 1 if c.group() == "/-" else -1; j = c.end()
            if depth: j = len(text)
        elif t == '"': j = STRING.match(text, j).end()
        elif t.startswith("r") and t.endswith('"'):
            e = text.find('"' + m[1], j); j = len(text) if e < 0 else e + 1 + len(m[1])
        put(m.start(), j, not t.startswith("'")); i = j
    put(i, len(text), False)
    return "".join(code), "".join(other)


def declared(text):
    names, stack, owner = set(), [], None
    for line in split(text)[0].split("\n"):
        if m := SCOPE.match(line):
            owner = None
            if m[1] == "end":
                if stack: stack.pop()
            else: stack.append(m[2] if m[1] == "namespace" and m[2] else "")
            continue
        space = [s for s in stack if s]
        if m := DECL.match(line):
            n = m[1]
            full = n[7:] if n.startswith("_root_.") else ".".join(space + [n])
            names.add(full)
            owner = full if re.search(r"\b(structure|class|inductive)\b", line[: m.start(1)]) else None
            if owner:
                for c in CTOR.findall(line[m.end():]): names.add(full + "." + c)
        elif owner:
            if line and not line[0].isspace() and not line.startswith("|"): owner = None
            else:
                for c in CTOR.findall(line): names.add(owner + "." + c)
                if f := FIELD.match(line): names.add(owner + "." + f[1])
    return frozenset(names)


def mentions(text, lean=False):
    """Each identifier that is worth looking up, and each path, with its first line and its count."""
    ids, paths = {}, {}
    if lean: text = split(text)[1]
    for k, line in enumerate(text.split("\n"), 1):
        for m in WORD.finditer(line):
            w = m.group()
            if re.search(r"\.(lean|md|sh|py|yml|tsv|toml|json|go|js|ts)$", w): continue
            if "." in w or line[m.start() - 1 : m.start()] == "`" == line[m.end() : m.end() + 1] and re.search(r"[a-z\d][A-Z]|._.", w):
                ids.setdefault(w[7:] if w.startswith("_root_.") else w, []).append(k)
        for m in PATH.finditer(line): paths.setdefault(m[1], []).append(k)
    return ids, paths


class Repo:
    def __init__(self, path):
        self.path, self.text, self.d, self.m, self.trees = path, {}, {}, {}, {}
        self.cat = subprocess.Popen(["git", "-C", path, "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    def git(self, *a): return subprocess.check_output(["git", "-C", self.path, *a], text=True)
    def read(self, blob):
        self.cat.stdin.write(blob.encode() + b"\n"); self.cat.stdin.flush()
        size = int(self.cat.stdout.readline().split()[2])
        data = self.cat.stdout.read(size); self.cat.stdout.read(1)
        return "" if size > 600_000 or b"\0" in data[:4000] else data.decode("utf-8", "replace")
    def tree(self, rev):
        if rev not in self.trees:
            t = {}
            for l in self.git("ls-tree", "-r", "-z", rev).split("\0"):
                if l:
                    meta, p = l.split("\t", 1)
                    if meta.split()[1] == "blob" and not re.search(r"(^|/)(vendor|third_party)/", p): t[p] = meta.split()[2]
            self.trees = {**dict(list(self.trees.items())[-2:]), rev: t}
        return self.trees[rev]
    def names(self, blob):
        if blob not in self.d: self.d[blob] = declared(self.read(blob))
        return self.d[blob]
    def ment(self, blob, path):
        k = blob, path.endswith(".lean") and not CASE.match(path)
        if k not in self.m: self.m[k] = mentions(self.read(blob), k[1])
        return self.m[k]


def ends(name):
    p = name.split(".")
    return [".".join(p[i:]) for i in range(len(p))]


def dead(r, base, head):
    a, b = r.tree(base), r.tree(head)
    changed = {p for p in a.keys() | b.keys() if a.get(p) != b.get(p)}
    # A mutant or cheat case holds its own copy of a declaration, which does not keep the name alive.
    lean = lambda t, ps: {n for p in ps if p in t and p.endswith(".lean") and not CASE.match(p) for n in r.names(t[p])}
    gone = lean(a, changed) - lean(b, changed)
    gonep = {p for p in a if p not in b}
    if not gone and not gonep: return gone, gonep, []
    alive = lean(b, b)
    gone -= alive
    live = {e for n in alive for e in ends(n)}
    ask = {e: n for n in gone for e in ends(n) if e not in live}
    out = []
    for p, blob in b.items():
        ids, paths = r.ment(blob, p)
        own = {e for n in r.names(blob) for e in ends(n)} if p.endswith(".lean") else ()
        for w in ids.keys() & ask.keys():
            if w not in own: out.append((p, ids[w][0], len(ids[w]), w, ask[w]))
        for w in paths.keys() & gonep: out.append((p, paths[w][0], len(paths[w]), w, w))
    return gone, gonep, sorted(out)


def replay(r, ref):
    commits = r.git("log", "--first-parent", "--format=%H %cs %s", ref).strip().split("\n")
    order = [c.split(" ", 2) for c in commits][::-1]
    found, stats = [], collections.Counter()
    for (base, *_), (head, day, title) in zip(order, order[1:]):
        gone, gonep, out = dead(r, base, head)
        stats["commits"] += 1; stats["remove a name or file"] += bool(gone or gonep); stats["with a mention"] += bool(out)
        found += [dict(commit=head[:9], day=day, title=title, path=p, line=l, count=c, word=w, name=n) for p, l, c, w, n in out]
    index = {h[:9]: i for i, (h, *_) in enumerate(order)}
    blobs = {}
    for f in found:   # What became of it: the first later commit where the file no longer has the word.
        i = index[f["commit"]]; f["fixed"] = None
        log = r.git("log", "--first-parent", "--reverse", "--format=%h %cs %s", "--abbrev=9", f"{f['commit']}..{ref}", "--", f["path"]).strip()
        for l in filter(None, log.split("\n")):
            h = l.split(" ", 1)[0]
            if (h, f["path"]) not in blobs:
                e = r.git("ls-tree", h, "--", f["path"]).split()
                blobs[h, f["path"]] = r.ment(e[2], f["path"]) if e else None
            m = blobs[h, f["path"]]
            if m is None or (f["word"] not in m[0] and f["word"] not in m[1]):
                f["fixed"] = ("file removed " if m is None else "") + l; f["after"] = index[h] - i; break
    return stats, found


def unknown(r, rev):
    """Full names of the repository, in docs, comments and cases, that no file declares."""
    t = r.tree(rev); lean = [p for p in t if p.endswith(".lean")]
    have = {e for p in lean for n in r.names(t[p]) for e in (n, *(n.rsplit(".", k)[0] for k in range(1, n.count(".") + 1)))}
    last = {n.rsplit(".", 1)[-1] for n in have}
    have |= {".".join(q[i:]) for p in lean for q in [p[:-5].split("/")] for i in range(len(q))}
    have |= {n.rsplit(".", k)[0] for n in list(have) for k in range(1, n.count(".") + 1)}
    roots = {n.split(".")[0] for n in have if re.match(r"(Mitos|Models|Plugins|Mutant)", n)}
    for p, b in sorted(t.items()):
        for w, l in r.ment(b, p)[0].items():
            if w.split(".")[0] in roots and "." in w and w not in have: yield p, l[0], w, w.rsplit(".", 1)[-1] in last


if __name__ == "__main__":
    r = Repo(sys.argv[1])
    if sys.argv[2] == "--unknown":
        for p, l, w, near in unknown(r, sys.argv[3]): print(f"{p}:{l}  {w}" + ("  (another name ends so)" if near else ""))
        sys.exit()
    if sys.argv[2] == "--replay":
        stats, found = replay(r, sys.argv[3])
        print(dict(stats), len(found), "mentions", file=sys.stderr)
        json.dump(found, open(sys.argv[4], "w") if len(sys.argv) > 4 else sys.stdout, indent=1)
    else:
        gone, gonep, out = dead(r, sys.argv[2], sys.argv[3])
        print(f"{len(gone)} names and {len(gonep)} files removed, {len(out)} mentions left")
        for p, l, c, w, n in out: print(f"{p}:{l}  {w}" + (f"  ({n})" if w != n else "") + (f"  {c} times" if c > 1 else ""))
