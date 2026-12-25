#!/usr/bin/env python3
"""`.agents/` holds plain copies of the skills and agents under `.claude/`, for hosts that load only
that tree.

    agents-skills.py check [--root <root>]   print each file that differs, and exit 1 if one does
    agents-skills.py sync [--root <root>]    write the copies, delete every other file, then check

The sources are `.claude/skills/<name>` and the vendored `.claude/skills/pstack/skills/<name>` and
`.claude/skills/pstack/agents/*.md`. A skill that only a person starts (`disable-model-invocation:
true`) gets the policy file that says so to Codex, unless it brings its own. `check` also keeps the
root AGENTS.md a short pointer and refuses any other one, because a host would load it as rules.
"""
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

POLICY = "agents/openai.yaml"
POLICY_BYTES = b"policy:\n  allow_implicit_invocation: false\n"
AGENTS_MD_MAX_LINES = 40


def files(base):
    """Each file under `base`: its relative path, its bytes and whether it is executable."""
    found = {}
    for folder, folders, names in os.walk(base):
        for name in names + [f for f in folders if (Path(folder) / f).is_symlink()]:
            path = Path(folder) / name
            if path.is_symlink() or not path.is_file():
                raise ValueError(f"{path} is not a regular file")
            found[path.relative_to(base).as_posix()] = (path.read_bytes(), os.access(path, os.X_OK))
    return found


def frontmatter(text):
    head = re.match(r"---\n(.*?\n)---\n", text, re.S)
    return dict(re.findall(r"^([A-Za-z-]+):[ \t]*(.+)$", head[1], re.M)) if head else {}


def wanted(root):
    """What `.agents/skills` and `.agents/agents` must hold, by path under `.agents`."""
    mitos = root / ".claude" / "skills"
    pstack = mitos / "pstack"
    if mitos.is_symlink() or pstack.is_symlink():
        raise ValueError(".claude/skills or its pstack folder is a link")
    want, seen = {}, set()
    for folder in sorted(mitos.glob("*/")) + sorted((pstack / "skills").glob("*/")):
        if folder == pstack:
            continue
        name = folder.name
        if name in seen:
            raise ValueError(f"{name} is both a mitos skill and a pstack skill; rename the mitos one")
        seen.add(name)
        skill = files(folder)
        head = frontmatter(skill.get("SKILL.md", (b"", False))[0].decode())
        if folder.parent == mitos and (head.get("name", "").strip("\"'") != name or not head.get("description")):
            raise ValueError(f"{folder}/SKILL.md needs a description and the name {name}")
        if head.get("disable-model-invocation") == "true":
            skill.setdefault(POLICY, (POLICY_BYTES, False))
        want.update({f"skills/{name}/{rel}": entry for rel, entry in skill.items()})
    for path in sorted((pstack / "agents").glob("*.md")):
        want[f"agents/{path.name}"] = (path.read_bytes(), False)
    return want


def held(root):
    return {f"{part}/{rel}": entry for part in ("skills", "agents")
            for rel, entry in files(root / ".agents" / part).items()}


def agents_md(root):
    listed = subprocess.run(["git", "-C", str(root), "ls-files", "-z", "--", "AGENTS.md", "**/AGENTS.md",
                             "AGENTS.override.md", "**/AGENTS.override.md"],
                            check=True, capture_output=True, text=True).stdout.split("\0")
    problems = [f"{path}: only the root AGENTS.md is allowed" for path in listed if path not in ("", "AGENTS.md")]
    if "AGENTS.md" in listed:
        lines = len((root / "AGENTS.md").read_text().splitlines())
        if lines > AGENTS_MD_MAX_LINES:
            problems.append(f"AGENTS.md: {lines} lines, more than {AGENTS_MD_MAX_LINES}; it only points to the rules")
    return problems


def check(root):
    want, have = wanted(root), held(root)
    problems = [f".agents/{path}: {what}; edit the file under .claude/, then run agents-skills.py sync"
                for what, paths in (("missing", want.keys() - have.keys()), ("extra", have.keys() - want.keys()),
                                    ("differs", {p for p in want.keys() & have.keys() if want[p] != have[p]}))
                for path in sorted(paths)]
    return problems + agents_md(root)


def sync(root):
    want = wanted(root)
    for part in ("skills", "agents"):
        path = root / ".agents" / part
        if path.is_symlink():
            path.unlink()
        elif path.exists():
            shutil.rmtree(path)
    for rel, (data, executable) in want.items():
        path = root / ".agents" / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        path.chmod(0o755 if executable else 0o644)
    return check(root)


def main(args):
    if args[:1] not in (["check"], ["sync"]) or args[1:2] not in ([], ["--root"]) or len(args) not in (1, 3):
        print(__doc__, file=sys.stderr)
        return 2
    root = Path(args[2]) if len(args) == 3 else Path(__file__).resolve().parents[2]
    try:
        problems = (check if args[0] == "check" else sync)(root)
    except ValueError as why:
        problems = [str(why)]
    print("\n".join(problems), end="\n" if problems else "")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
