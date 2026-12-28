#!/usr/bin/env python3
"""Cases for doc-links.py: what `dead` reports, then the script on a scratch repository."""
import importlib.util
import pathlib
import subprocess
import sys
import tempfile

script = pathlib.Path(__file__).resolve().with_name("doc-links.py")
spec = importlib.util.spec_from_file_location("doc_links", script)
links = importlib.util.module_from_spec(spec)
sys.dont_write_bytecode = True
spec.loader.exec_module(links)

failed = 0


def expect(what, got, want):
    global failed
    if got != want:
        failed += 1
        print(f"FAIL {what}: got {got!r}, wanted {want!r}")


FILES = ["AGENTS.md", "README.md", "docs/process.md", "docs/notes.md", "gate/A/B.lean",
         ".claude/skills/kitimark-mode/references/root.md"]
known = links.tree(FILES)
expect("the folders above a file are known", {"gate", "gate/A", "gate/A/B.lean", "."} <= known, True)

for name, text, want in [
    ("docs/notes.md", "[a](process.md) [b](../gate/A) [c](../README.md#top) [d](#here)", []),
    ("docs/notes.md", "[a](https://x.test/gone.md) [m](mailto:a@x.test)", []),
    ("docs/notes.md", "one\n[a](gone.md)", [(2, "gone.md")]),
    ("docs/notes.md", "[a](gone.md#part) [b](<gone2.md>) ![i](gone.png \"t\")",
     [(1, "gone.md#part"), (1, "gone.png"), (1, "gone2.md")]),
    ("docs/notes.md", "[a](../../outside.md)", [(1, "../../outside.md")]),
    ("docs/notes.md", "```\n[a](gone.md)\n```\n[b](gone.md)", [(4, "gone.md")]),
    ("docs/notes.md", "`[a](gone.md)`", []),
    # Only a rule file's backticks are read.
    ("docs/notes.md", "`gate/Gone.lean`", []),
    ("docs/process.md", "`gate/A/` `gate/A/B.lean`", []),
    ("docs/process.md", "x\n`gate/Gone.lean` and `docs/gone/`", [(2, "docs/gone/"), (2, "gate/Gone.lean")]),
    ("AGENTS.md", "`gate/Gone.lean`", [(1, "gate/Gone.lean")]),
    (".claude/skills/kitimark-mode/references/root.md", "`gate/Gone.lean`", [(1, "gate/Gone.lean")]),
    # A command, a placeholder, a glob, a build output and a name that starts at no tracked folder.
    ("docs/process.md", "`gate/A run` `gate/<X>.lean` `gate/*.lean` `gate/.lake/x` `a/b` `gone.md`", []),
]:
    expect(f"{name}: {text!r}", links.dead(name, text, known), want)

# For every file and folder of the tree, a link and a backtick to it are alive, and both are dead
# once the name changes.
for path in sorted(known - {"."}):
    expect(f"live {path}", links.dead("AGENTS.md", f"[x]({path}) `{path}`", known), [])
    gone = path + "x"
    want = [(1, gone)] * (2 if "/" in path else 1)
    expect(f"dead {gone}", links.dead("AGENTS.md", f"[x]({gone}) `{gone}`", known), want)


def run(root):
    done = subprocess.run([sys.executable, "-I", str(script), str(root)], capture_output=True, text=True)
    return done.returncode, done.stdout


with tempfile.TemporaryDirectory() as tmp:
    root = pathlib.Path(tmp)

    def write(name, text):
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_text(text, encoding="utf-8")
        subprocess.run(["git", "-C", tmp, "add", "-f", name], check=True)

    subprocess.run(["git", "init", "-q", tmp], check=True)
    write("a.txt", "")
    expect("no Markdown file", run(root), (1, "Git lists no Markdown file, so nothing was checked.\n"))
    write("docs/process.md", "[a](../a.txt) `docs/process.md`\n")
    write(".claude/skills/pstack/x.md", "[a](gone.md)\n")
    expect("a clean tree, with a dead link in the vendored copy", run(root), (0, ""))
    write("README.md", "\n[a](docs/gone.md)\n")
    advice = "is not in the tree. Name the file that replaced it, or delete the reference.\n"
    expect("a dead link", run(root), (1, f"README.md:2: docs/gone.md {advice}"))
    (root / "docs/gone.md").write_text("", encoding="utf-8")
    expect("an untracked target", run(root)[0], 1)

print(f"doc-links.test.py: {failed} failed")
sys.exit(1 if failed else 0)
