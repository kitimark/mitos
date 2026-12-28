#!/usr/bin/env python3
"""Every relative link in Mitos's own Markdown, and every repository path that a rule file names in
backticks, points at something in the tree.

    doc-links.py [<root>]

Links are checked in every tracked .md file but the vendored pstack and the skill copies under .agents,
which agents-skills.py checks. The backtick check covers RULE_FILES only: plans, reports and
research notes name files of their time on purpose. It reads a token as a path when its first part
is a tracked top-level folder. It skips a token with a placeholder or a glob, one under .lake and
one that a line of ALLOWED names. It does not check #anchors or web links.
"""
import posixpath
import re
import subprocess
import sys

RULE_FILES = ("AGENTS.md", "CLAUDE.md", ".claude/README.md", "docs/land.md", "docs/process.md")
RULE_DIRS = (".claude/skills/kitimark-mode/", ".claude/skills/pre-pr-review/",
             ".claude/skills/principle-optimize-lean/", ".claude/skills/principle-split-by-topic/")
SKIPPED = (".claude/skills/pstack/", ".agents/skills/", ".agents/agents/")
# A placeholder that `<` does not mark.
ALLOWED = ("plan/phase-N.md",)

FENCE = re.compile(r"^\s*(```|~~~).*?^\s*\1\s*$", re.M | re.S)
LINK = re.compile(r"\]\(<?([^)\s>]+)>?(?:\s+\"[^\"]*\")?\)")
TICK = re.compile(r"`([^`\n]+)`")
PATH = re.compile(r"[A-Za-z0-9._/-]+")


def tree(files):
    """The tracked files and every folder above one."""
    known = {"."}
    for path in files:
        while path and path not in known:
            known.add(path)
            path = posixpath.dirname(path)
    return known


def blank(match):
    return "\n" * match.group().count("\n")


def dead(name, text, known):
    """The (line, token) pairs of `text`, the file `name`, that point at nothing in `known`."""
    text = FENCE.sub(blank, text)
    found = []
    for m in LINK.finditer(re.sub(TICK, lambda m: " " * len(m.group()), text)):
        target = m.group(1).split("#")[0]
        if not target or re.match(r"[A-Za-z][A-Za-z0-9+.-]*:", target):
            continue
        if posixpath.normpath(posixpath.join(posixpath.dirname(name), target)) not in known:
            found.append((text.count("\n", 0, m.start()) + 1, m.group(1)))
    if name in RULE_FILES or name.startswith(RULE_DIRS):
        for m in TICK.finditer(text):
            token = m.group(1).rstrip("/")
            parts = token.split("/")
            if (len(parts) > 1 and PATH.fullmatch(token) and parts[0] in known
                    and ".lake" not in parts and token not in ALLOWED and token not in known):
                found.append((text.count("\n", 0, m.start()) + 1, m.group(1)))
    return sorted(found)


def main(root):
    out = subprocess.run(["git", "-C", root, "ls-files", "-z"], capture_output=True, check=True, text=True).stdout
    files = [f for f in out.split("\0") if f]
    known, docs, bad = tree(files), 0, 0
    for name in files:
        if not name.endswith(".md") or name.startswith(SKIPPED):
            continue
        docs += 1
        with open(posixpath.join(root, name), encoding="utf-8") as f:
            for line, token in dead(name, f.read(), known):
                bad += 1
                print(f"{name}:{line}: {token} is not in the tree. Name the file that replaced it, "
                      "or delete the reference.")
    if not docs:
        print("Git lists no Markdown file, so nothing was checked.")
    return 1 if bad or not docs else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else posixpath.join(posixpath.dirname(__file__), "../..")))
