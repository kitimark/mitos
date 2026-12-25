#!/usr/bin/env python3
"""Runs agents-skills.py on a scratch repository: a clean copy passes, and each edit below fails."""
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent / "agents-skills.py"
POLICY = "policy:\n  allow_implicit_invocation: false\n"
failed = 0


def run(root, command):
    done = subprocess.run([sys.executable, str(SCRIPT), command, "--root", str(root)], capture_output=True, text=True)
    return done.returncode, done.stdout + done.stderr


def expect(name, ok, detail=""):
    global failed
    print(f"{'ok  ' if ok else 'FAIL'} {name}{'' if ok else ': ' + str(detail)}")
    failed |= not ok


def write(root, rel, text, mode=0o644):
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    path.chmod(mode)


def skill(name, extra=""):
    return f"---\nname: {name}\ndescription: Do it.\n{extra}---\n\nBody.\n"


EXPLICIT = "disable-model-invocation: true\n"

with tempfile.TemporaryDirectory() as scratch:
    base = Path(scratch) / "base"
    write(base, ".claude/skills/rules/SKILL.md", skill("rules"))
    write(base, ".claude/skills/rules/references/more.md", "More.\n")
    write(base, ".claude/skills/typed/SKILL.md", skill("typed", EXPLICIT))
    write(base, ".claude/skills/pstack/skills/vend/SKILL.md", skill("vend", EXPLICIT))
    write(base, ".claude/skills/pstack/skills/vend/run.sh", "echo\n", 0o755)
    write(base, ".claude/skills/pstack/skills/own/SKILL.md", skill("own", EXPLICIT))
    write(base, ".claude/skills/pstack/skills/own/agents/openai.yaml", "policy: {}\n")
    write(base, ".claude/skills/pstack/agents/helper.md", "Helper.\n")
    write(base, ".agents/skills/gone/SKILL.md", skill("gone"))
    write(base, ".agents/scripts/tool.py", "\n")
    write(base, "AGENTS.md", "Read the rules.\n")
    subprocess.run(["git", "init", "-q", str(base)], check=True)
    subprocess.run(["git", "-C", str(base), "add", "-A"], check=True)

    code, out = run(base, "sync")
    expect("sync writes the copies", code == 0 and out == "", out)
    copy = base / ".agents"
    expect("a mitos skill is copied whole",
           all((copy / "skills/rules" / f).read_bytes() == (base / ".claude/skills/rules" / f).read_bytes()
               for f in ("SKILL.md", "references/more.md")))
    expect("a skill that a person starts gets the policy",
           (copy / "skills/typed/agents/openai.yaml").read_text() == POLICY)
    expect("any other skill gets none", not (copy / "skills/rules/agents").exists())
    expect("a skill's own policy stays", (copy / "skills/own/agents/openai.yaml").read_text() == "policy: {}\n")
    expect("a vendored script stays executable", (copy / "skills/vend/run.sh").stat().st_mode & 0o111)
    expect("a vendored agent is copied", (copy / "agents/helper.md").read_text() == "Helper.\n")
    expect("a skill with no source is deleted", not (copy / "skills/gone").exists())
    expect("the scripts stay", (copy / "scripts/tool.py").exists())

    def case(name, edit, message):
        root = Path(scratch) / "case"
        shutil.rmtree(root, ignore_errors=True)
        shutil.copytree(base, root, symlinks=True)
        edit(root)
        code, out = run(root, "check")
        expect(name, code == 1 and message in out, f"exit {code}: {out}")

    def append(rel):
        return lambda root: write(root, rel, (root / rel).read_text() + "x\n")

    def nested(root):
        write(root, "docs/AGENTS.md", "Other rules.\n")
        subprocess.run(["git", "-C", str(root), "add", "docs"], check=True)

    case("only the copy changed", append(".agents/skills/rules/SKILL.md"), ".agents/skills/rules/SKILL.md: differs")
    case("only the source changed", append(".claude/skills/rules/SKILL.md"), ".agents/skills/rules/SKILL.md: differs")
    case("a vendored copy changed", append(".agents/skills/vend/SKILL.md"), ".agents/skills/vend/SKILL.md: differs")
    case("the vendored agent's copy changed", append(".agents/agents/helper.md"), ".agents/agents/helper.md: differs")
    case("a copy lost its executable bit", lambda r: (r / ".agents/skills/vend/run.sh").chmod(0o644), "run.sh: differs")
    case("a file is missing", lambda r: (r / ".agents/skills/rules/references/more.md").unlink(), "more.md: missing")
    case("a skill has no source", lambda r: write(r, ".agents/skills/new/SKILL.md", skill("new")), "new/SKILL.md: extra")
    case("a new source has no copy", lambda r: write(r, ".claude/skills/new/SKILL.md", skill("new")), "new/SKILL.md: missing")
    case("two skills share a name", lambda r: write(r, ".claude/skills/vend/SKILL.md", skill("vend")), "vend is both")
    case("the name is not the folder's", lambda r: write(r, ".claude/skills/rules/SKILL.md", skill("other")), "the name rules")
    case("a copy is a link", lambda r: ((r / ".agents/skills/rules/SKILL.md").unlink(),
         (r / ".agents/skills/rules/SKILL.md").symlink_to("/dev/null")), "is not a regular file")
    case("a second AGENTS.md", nested, "docs/AGENTS.md: only the root")
    case("a long AGENTS.md", lambda r: write(r, "AGENTS.md", "x\n" * 41), "41 lines")

for args in ([], ["stamp"], ["check", "--root"], ["check", "x"]):
    done = subprocess.run([sys.executable, str(SCRIPT), *args], capture_output=True)
    expect(f"usage: {args}", done.returncode == 2)
sys.exit(failed)
