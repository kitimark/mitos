#!/usr/bin/env bash
# Usage: pre-pr-check.sh [--base <ref>] [--task <tasks/file.md>] [--body-file <file>]
#
# It reads the diff from the merge base of <ref> (default origin/main) to HEAD and the files at
# HEAD, not the working tree, so commit first; it reads the --task and --body-file files as given.
# It prints one line per finding, `pre-pr-check: <kind>: <detail>`,
# and exits 1 when there is any finding. When there is none, it prints one `clean at <head>` line
# and exits 0. A bad argument, a missing ref or a failed git call exits 2.
#
# The kinds are a closed list:
#   stale-name       a name the diff renamed that a tracked file at HEAD still holds
#   untested-script  a test script the diff adds that no workflow, or docs/process.md, names
#   mirror           the diff touches .claude/skills/, .claude/agents/ or .agents/, and
#                    `python3 .agents/scripts/agents-skills.py check` fails on HEAD's tree
#   run-log          the diff changes or deletes a run record that is on the base
#   touches          with --task, a changed file that the task file's touches: list leaves out
#   body             with --body-file, a session or project link, a Claude-Session: line, or a
#                    footer other than one blank line, `---`, then the Claude Code footer line
#   review           with --body-file, no `## Local review` section, no `head:` line in it, a
#                    `head:` line that names no commit or one that is not an ancestor of HEAD,
#                    a lens line (drift, pin, scope, Comment Sicko) missing from it, or a lens
#                    line whose value starts with `<`, `not run`, `pending`, `tbd` or `todo`
set -u

usage() { echo "usage: pre-pr-check.sh [--base <ref>] [--task <tasks/file.md>] [--body-file <file>]"; }
die() { printf 'pre-pr-check: %s\n' "$1" >&2; exit 2; }

base=origin/main task= body=
while [ $# -gt 0 ]; do
  case $1 in
    --base|--task|--body-file)
      if [ $# -lt 2 ] || [ -z "$2" ]; then usage >&2; exit 2; fi
      case $1 in --base) base=$2 ;; --task) task=$2 ;; --body-file) body=$2 ;; esac
      shift 2 ;;
    -h|--help) usage; exit 0 ;;
    *) usage >&2; exit 2 ;;
  esac
done

command -v python3 >/dev/null 2>&1 || die "python3 is not installed"
for f in "$task" "$body"; do
  [ -z "$f" ] || [ -f "$f" ] || die "no file $f"
done
[ -z "$task" ] || task=$(cd "$(dirname "$task")" && pwd -P)/$(basename "$task")
[ -z "$body" ] || body=$(cd "$(dirname "$body")" && pwd -P)/$(basename "$body")
top=$(git rev-parse --show-toplevel 2>/dev/null) || die "not inside a git work tree"
cd "$top" || die "cannot enter $top"
git rev-parse -q --verify "$base^{commit}" >/dev/null || die "no commit $base; fetch it first"
git rev-parse -q --verify "HEAD^{commit}" >/dev/null || die "HEAD has no commit"
git merge-base "$base" HEAD >/dev/null 2>&1 || die "$base and HEAD have no merge base"

exec python3 -I - "$base" "$task" "$body" <<'PY'
import enum
import io
import os
import re
import subprocess
import sys
import tarfile
import tempfile
import typing
from difflib import SequenceMatcher

base, task, body = sys.argv[1:4]
rng = f"{base}...HEAD"
found = 0


def say(kind, detail):
    global found
    found += 1
    print(f"pre-pr-check: {kind}: {detail}", flush=True)


def git(*args, ok=(0,), raw=False, code=False):
    p = subprocess.run(["git", "-c", "core.quotePath=false", *args], capture_output=True)
    if p.returncode not in ok:
        err = p.stderr.decode("utf-8", "replace").strip().splitlines()
        sys.stderr.write(f"pre-pr-check: git {args[0]} failed: {err[0] if err else p.returncode}\n")
        sys.exit(2)
    if code:
        return p.returncode
    return p.stdout if raw else p.stdout.decode("utf-8", "replace")


def zlist(*args):
    return [p for p in git(*args).split("\0") if p]


def head_text(path):
    p = subprocess.run(["git", "cat-file", "blob", f"HEAD:{path}"], capture_output=True)
    return p.stdout.decode("utf-8", "replace") if p.returncode == 0 else ""


def basename(path):
    return path.rsplit("/", 1)[-1]


FROZEN_AFTER_RENAME = ("ops/runs/", "reports/", "research_notes/", "gate/vendor/")


def frozen_after_rename(path):
    return (path.startswith(FROZEN_AFTER_RENAME)
            or any(d.endswith("fixtures") for d in path.split("/")[:-1]))


changed = zlist("diff", "--name-only", "-z", "--no-renames", rng)
added_files = zlist("diff", "--name-only", "-z", "--no-renames", "--diff-filter=A", rng)
head_files = zlist("ls-tree", "-r", "-z", "--name-only", "HEAD")
head_set = set(head_files)
head_names = {basename(p) for p in head_files}
extensions = {basename(p).rsplit(".", 1)[1] for p in head_files if "." in basename(p)}

TOKEN = re.compile(r"[A-Za-z0-9_.-]+|[^\sA-Za-z0-9_.-]")
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_.-]{3,}")
WORD = re.compile(r"[A-Za-z_][A-Za-z0-9_.-]*")


def tokens(line):
    out = []
    for t in TOKEN.findall(line):
        out.append(t.rstrip(".-") or t if len(t) > 1 else t)
    return out


def is_name(tok, quoted):
    if not NAME.fullmatch(tok):
        return False
    return bool(
        re.search(r"[A-Za-z0-9]_[A-Za-z0-9]", tok)
        or re.search(r"[a-z][A-Z]", tok)
        or re.search(r"\.[A-Za-z]", tok)
        or (quoted and re.search(r"[A-Za-z]-[A-Za-z]", tok))
    )


def quoted_at(toks, i):
    return 0 < i < len(toks) - 1 and toks[i - 1] == "`" and toks[i + 1] == "`"


UNRENAMABLE_LEAN_LIBRARY_NAMESPACES = {
    "Array", "Bool", "Char", "Classical", "Decidable", "Eq", "Except", "Fin", "Function", "IO",
    "Iff", "Init", "Int", "Lean", "List", "Mathlib", "Nat", "Option", "Prod", "Std", "String",
    "Subtype", "Sum", "System", "UInt8", "UInt16", "UInt32", "UInt64"}
DECLARE = {"def", "theorem", "lemma", "abbrev", "structure", "inductive", "class", "instance",
           "opaque", "axiom", "function"}


def renamed_from(path, tr, i):
    old = tr[i]
    if not is_name(old, quoted_at(tr, i)):
        return False
    parts = old.split(".")
    if parts[0] in UNRENAMABLE_LEAN_LIBRARY_NAMESPACES:
        return False
    if len(parts) > 1 and re.fullmatch(r"[a-z]+", parts[0]) and parts[-1] not in extensions:
        return False
    if path.endswith(".lean") and tr[:i].count("[") > tr[:i].count("]"):
        return False
    module = "/" + old.replace(".", "/") + ".lean"
    return not any(("/" + f).endswith(module) for f in head_files)


def renamed_to(tr, i, ta, j):
    new = ta[j]
    if not WORD.fullmatch(new):
        return False
    return is_name(new, quoted_at(ta, j)) or (i > 0 and tr[i - 1] in DECLARE)


def hunks():
    path, removed, added, in_hunk = None, [], [], False
    for line in git("diff", "-U0", "-M", "--no-color", "--no-ext-diff",
                    "--no-textconv", rng).split("\n"):
        if line.startswith("diff --git ") or line.startswith("@@"):
            if in_hunk:
                yield path, removed, added
            removed, added = [], []
            in_hunk = line.startswith("@@")
            if not in_hunk:
                path = None
            continue
        if not in_hunk:
            if line.startswith("+++ "):
                target = line[4:]
                path = target[2:] if target.startswith("b/") else path
            elif line.startswith("--- ") and line[4:].startswith("a/"):
                path = line[6:]
            continue
        if line.startswith("-"):
            removed.append(line[1:])
        elif line.startswith("+"):
            added.append(line[1:])
    if in_hunk:
        yield path, removed, added


def boundary_re(name):
    return re.compile(r"(?<![A-Za-z0-9_])" + re.escape(name) + r"(?![A-Za-z0-9_])")


class RenameSource(enum.Enum):
    FILE_RENAME = "file rename"
    LINE_SWAP = "line swap"


class Rename(typing.NamedTuple):
    new: str
    source: RenameSource


def file_renames():
    renames = {}
    items = zlist("diff", "--name-status", "-z", "-M", "--diff-filter=R", rng)
    for k in range(0, len(items) - 2, 3):
        old, new = items[k + 1], items[k + 2]
        if frozen_after_rename(old):
            continue
        if basename(old) != basename(new):
            if len(basename(old)) >= 4:
                renames.setdefault(basename(old), Rename(basename(new), RenameSource.FILE_RENAME))
        else:
            renames.setdefault(old, Rename(new, RenameSource.FILE_RENAME))
    return renames


def line_swap_renames(diff_hunks):
    renames = {}
    for path, removed, added in diff_hunks:
        if not removed or not added:
            continue
        added_toks = [tokens(a) for a in added]
        for i, r in enumerate(removed):
            tr = tokens(r)
            if len(removed) == 1 and len(added) == 1:
                best = 0
            else:
                centre = i * len(added) // len(removed)
                best, floor = None, 0.5
                sm = SequenceMatcher(None, autojunk=False)
                sm.set_seq2(tr)
                for j in range(max(0, centre - 40), min(len(added), centre + 41)):
                    sm.set_seq1(added_toks[j])
                    if sm.real_quick_ratio() < floor or sm.quick_ratio() < floor:
                        continue
                    got = sm.ratio()
                    if got > floor or (best is None and got == floor):
                        best, floor = j, got
                if best is None:
                    continue
            ta = added_toks[best]
            for tag, i1, i2, j1, j2 in SequenceMatcher(None, tr, ta, autojunk=False).get_opcodes():
                if tag != "replace" or i2 - i1 != 1 or j2 - j1 != 1:
                    continue
                if renamed_from(path, tr, i1) and renamed_to(tr, i1, ta, j1):
                    renames.setdefault(tr[i1], Rename(ta[j1], RenameSource.LINE_SWAP))
    return renames


def check_stale_name():
    diff_hunks = [h for h in hunks() if h[0] is not None and not frozen_after_rename(h[0])]
    added_text = "\n".join(line for _, _, added in diff_hunks for line in added)
    renames = file_renames()
    for old, rename in line_swap_renames(diff_hunks).items():
        renames.setdefault(old, rename)
    changed_set = set(changed)
    excludes = [f":(exclude){h.rstrip('/')}" for h in FROZEN_AFTER_RENAME]
    excludes += [":(exclude,glob)**/*fixtures/**"]
    for old, rename in renames.items():
        if boundary_re(old).search(added_text) or old in head_set or old in head_names:
            continue
        escaped = re.sub(r"([.\[\]()*+?{}|^$\\])", r"\\\1", old)
        pattern = "(^|[^A-Za-z0-9_])" + escaped + "($|[^A-Za-z0-9_])"
        out = git("grep", "-I", "-n", "-z", "-E", "-e", pattern, "HEAD", "--", ".", *excludes,
                  ok=(0, 1))
        hits = []
        for rec in out.split("\n"):
            parts = rec.split("\0")
            if len(parts) >= 2 and parts[0].startswith("HEAD:"):
                hits.append((parts[0][5:], parts[1]))
        if (rename.source is RenameSource.LINE_SWAP
                and any(path in changed_set for path, _ in hits)):
            continue
        hits = [f"{path}:{n}" for path, n in hits]
        if hits:
            more = f" and {len(hits) - 3} more" if len(hits) > 3 else ""
            say("stale-name", f"`{old}` became `{rename.new}` in the diff, but it is still in "
                f"{', '.join(hits[:3])}{more}")


def names_path(text, path):
    for needle in (path, basename(path)):
        if re.search(r"(?<![A-Za-z0-9_.-])" + re.escape(needle) + r"(?![A-Za-z0-9_-])", text):
            return True
    for glob in re.findall(r"[A-Za-z0-9_./*-]*\*[A-Za-z0-9_./*-]*", text):
        if "/" in glob:
            rx = re.escape(glob).replace(r"\*\*", ".*").replace(r"\*", "[^/]*")
            if re.fullmatch(rx, path):
                return True
    return False


def check_untested_script():
    tests = [p for p in added_files if re.search(r"[.-]test\.sh\Z", basename(p))]
    if not tests:
        return
    workflows = "\n".join(head_text(p) for p in head_files
                          if p.startswith(".github/workflows/") or p == ".github/scripts/ci-lane.sh")
    docs = head_text("docs/process.md")
    gate_glob = 'glob("*-test.sh")' in head_text(".github/scripts/gate-tests.py")
    github_tests = "script tests under `.github/scripts/`" in " ".join(docs.split())
    for p in tests:
        in_ci = names_path(workflows, p) or (gate_glob and re.fullmatch(r"gate/[^/]*-test\.sh", p))
        in_docs = names_path(docs, p) or (
            github_tests and re.fullmatch(r"\.github/scripts/[^/]*\.test\.sh", p))
        if not in_ci:
            say("untested-script", f"{p}: no workflow under .github/workflows/ runs it")
        if not in_docs:
            say("untested-script", f"{p}: docs/process.md does not name it")


def check_mirror():
    touched = any(p.startswith((".claude/skills/", ".claude/agents/", ".agents/"))
                  for p in changed)
    if not touched:
        return
    if ".agents/scripts/agents-skills.py" not in head_set:
        say("mirror", "HEAD has no .agents/scripts/agents-skills.py to check the mirror with")
        return
    tops = sorted({p.split("/", 1)[0] for p in head_files if "/" in p} & {".agents", ".claude",
                                                                           ".cursor"})
    tops += [p for p in ("AGENTS.md",) if p in head_set]
    with tempfile.TemporaryDirectory(prefix="pre-pr-check.") as tree:
        data = git("archive", "--format=tar", "HEAD", "--", *tops, raw=True)
        with tarfile.open(fileobj=io.BytesIO(data)) as tar:
            tar.extractall(tree, filter="tar")
        script = os.path.join(tree, ".agents", "scripts", "agents-skills.py")
        p = subprocess.run([sys.executable, "-I", script, "check", "--root", tree],
                           capture_output=True, text=True)
        if p.returncode != 0:
            lines = [l for l in (p.stdout + p.stderr).splitlines() if l.strip()]
            for l in lines[:20]:
                say("mirror", f"agents-skills.py check: {l.replace(tree, '.')}")
            if len(lines) > 20:
                say("mirror", f"agents-skills.py check: {len(lines) - 20} more lines")
            if not lines:
                say("mirror", f"agents-skills.py check exits {p.returncode}")


def check_run_log():
    items = zlist("diff", "--name-status", "-z", "--no-renames", rng, "--", "ops/runs",
                  ":!ops/runs/README.md")
    for k in range(0, len(items) - 1, 2):
        status, path = items[k], items[k + 1]
        if status != "A":
            say("run-log", f"{status} {path}: a record on {base} never changes; add a new "
                "attempt's record and put the correction in its note (ops/runs/README.md)")


def expand(word):
    m = re.search(r"\{([^{}]*)\}", word)
    if not m:
        return [word]
    return [v for alt in m.group(1).split(",")
            for v in expand(word[:m.start()] + alt + word[m.end():])]


def covers(pat, path):
    pat = pat[2:] if pat.startswith("./") else pat
    if pat.endswith("/"):
        return path.startswith(pat)
    if any(c in pat for c in "*?["):
        rx = (re.escape(pat).replace(r"\*\*", ".*").replace(r"\*", "[^/]*")
              .replace(r"\?", "[^/]"))
        return re.fullmatch(rx, path) is not None or re.match(rx + "/", path) is not None
    if path == pat or path.startswith(pat + "/"):
        return True
    if "." not in basename(pat) and path.startswith(pat + "."):
        return True
    return "/" not in pat and basename(path) == pat


def every_task_pr_writes(path, task_rel):
    return path == task_rel or path.startswith("ops/runs/")


def check_touches(task):
    rel = os.path.relpath(task, os.path.realpath(os.getcwd()))
    with open(task, encoding="utf-8", errors="replace") as fh:
        m = re.search(r"^touches:[ \t]*(.*)$", fh.read(), re.M)
    if not m:
        say("touches", f"{rel} has no touches: line")
        return
    pats = []
    for word in re.findall(r"(?:[^\s,;()`'\"{}]|\{[^{}]*\})+", m.group(1)):
        word = word.rstrip(".:")
        if word.startswith(("http:", "https:")):
            continue
        if "/" in word or "*" in word or re.search(r"\.[A-Za-z0-9]+\Z", word):
            pats.extend(expand(word))
    for path in changed:
        if every_task_pr_writes(path, rel):
            continue
        if not any(covers(p, path) for p in pats):
            say("touches", f"{path} is not in the touches: list of {rel}")


FOOTER = "_Generated by [Claude Code](https://claude.ai/code)_"


def body_lines(body):
    with open(body, encoding="utf-8", errors="replace") as fh:
        return fh.read().replace("\r\n", "\n").split("\n")


def check_body(lines):
    for n, line in enumerate(lines, 1):
        if "claude.ai/code/session_" in line:
            say("body", f"line {n} holds a session link (claude.ai/code/session_)")
        if "claude.ai/code/project/" in line:
            say("body", f"line {n} holds a project link (claude.ai/code/project/)")
        if re.match(r"[\s>]*Claude-Session:", line):
            say("body", f"line {n} is a Claude-Session: line")
    end = len(lines)
    while end and lines[end - 1] == "":
        end -= 1
    foot = end - 1 if end and lines[end - 1] == FOOTER else None
    if foot is None:
        say("body", f"the last line is not the footer {FOOTER}")
    elif foot < 1 or lines[foot - 1] != "---":
        say("body", "the line above the footer is not ---")
    elif foot < 2 or lines[foot - 2] != "":
        say("body", "the line above the footer's --- is not blank")
    elif foot < 3 or lines[foot - 3].strip() == "":
        say("body", "more than one blank line, or nothing, comes before the footer's ---")
    for n, line in enumerate(lines[:end], 1):
        if n - 1 == foot:
            continue
        lead = re.sub(r"^(?:[^A-Za-z<]|<[^>]*>)*", "", line)
        if re.match(r"(?i)generated (by|with)\b", lead):
            say("body", f"line {n} is another generated-by line: {line.strip()[:100]}")


LENSES = ("drift", "pin", "scope", "Comment Sicko")
PLACEHOLDER = re.compile(r"<|not run|pending|tbd|todo", re.I)


def check_review(lines):
    section, seen, inside = [], False, False
    for line in lines:
        if re.match(r"#{1,2}\s", line):
            inside = re.fullmatch(r"##\s+local review\s*", line, re.I) is not None
            seen = seen or inside
        elif inside:
            section.append(line)
    if not seen:
        say("review", "the body has no ## Local review section (pre-pr-review step 5)")
        return
    heads = [m.group(1) for m in (re.match(r"[-*]\s+head\s*:\s*(.*)", l, re.I) for l in section)
             if m]
    if not heads:
        say("review", "## Local review has no head: line")
    for text in heads:
        m = re.match(r"`?([0-9a-f]{7,40})(?![0-9A-Za-z])", text)
        if not m:
            say("review", f"the head: line names no commit SHA: {text.strip()[:60]}")
            continue
        sha = m.group(1)
        if git("rev-parse", "-q", "--verify", f"{sha}^{{commit}}", ok=(0, 1), code=True):
            say("review", f"head {sha} names no commit in this clone")
        elif git("merge-base", "--is-ancestor", sha, "HEAD", ok=(0, 1), code=True):
            say("review", f"head {sha} is not an ancestor of HEAD; name the commit the "
                "reviewers read")
    for label in LENSES:
        rx = re.compile(r"[-*]\s+" + r"\s+".join(label.split()) + r"\s*:\s*(\S.*)", re.I)
        values = [m.group(1) for m in map(rx.match, section) if m]
        if not values:
            say("review", f"## Local review has no {label}: line; give its model, or skipped "
                "and the reason")
        for value in values:
            if PLACEHOLDER.match(value):
                say("review", f"the {label}: line in ## Local review is a placeholder: "
                    f"{value.strip()[:60]}")


check_stale_name()
check_untested_script()
check_mirror()
check_run_log()
if task:
    check_touches(task)
if body:
    lines = body_lines(body)
    check_body(lines)
    check_review(lines)

if found:
    sys.exit(1)
short = git("rev-parse", "--short", "HEAD").strip()
print(f"pre-pr-check: clean at {short} against {base}")
PY
