#!/usr/bin/env python3

from __future__ import annotations

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


SCRIPT = Path(__file__).resolve().parent / "agents-skills.py"
REPO = Path(__file__).resolve().parents[2]

KEPT = (
    "kitimark-mode",
    "mitos-architect",
    "mitos-no-comments",
    "mitos-poteto-mode",
    "mitos-pstack",
    "mitos-reflect",
    "mitos-show-me-your-work",
    "mitos-swarm",
    "pre-pr-review",
    "principle-split-by-topic",
)

MERGE_RULE_RELS = (
    ".agents/skills/mitos-pstack/SKILL.md",
    ".agents/skills/mitos-poteto-mode/SKILL.md",
    ".agents/skills/mitos-poteto-mode/worker.md",
    ".agents/skills/mitos-poteto-mode/playbooks/orchestrate.md",
)

MERGE_TEXT = (
    "docs/process.md wins where this file says to merge. "
    "Never enable auto-merge, and never post a merge command.\n"
)

MERGE_PLAYBOOKS = ("shipping.md", "autopilot-full.md", "autopilot-stack.md", "babysit.md", "pause-safely.md")

OVERRIDE_TEXT = (
    "docs/process.md wins where a playbook says to merge, as in "
    "shipping.md, autopilot-full.md, autopilot-stack.md, babysit.md and pause-safely.md. "
    "Never enable auto-merge, and never post a merge command.\n"
)

MITOS_AGENT = "---\nname: mitos-helper\ndescription: Help with the task.\n---\n\nRead the task.\n"

FANOUT = (
    "spawn a subagent with your host's tool "
    "(Codex `spawn_agent`, Antigravity `invoke_subagent`, "
    "Cursor `Task`, Claude Code `Agent`); "
    "if none, run the steps one at a time."
)

KITIMARK = f"""\
# kitimark mode

The process lives in `docs/process.md`. Never add the label `spec-approved`. The owner merges a PR that needs that label or that touches a path the owner keeps. Never enable auto-merge, and never post a merge command. The root `AGENTS.md` only points to this skill and `docs/process.md`.

{FANOUT}

Inherit the parent model, or the host's default.
"""

HEADER = (
    "name\tclass\tsource\tinvocation\tcursor\tcursor_sha256\tclaude_sha256\n"
)

REVIEWERS = ("drift-reviewer.md", "pin-reviewer.md", "scope-reviewer.md")

VENDORED = ".claude/skills/pstack"

CANONICAL_POLICY = "policy:\n  allow_implicit_invocation: false\n"

ROOT_AGENTS = (
    "# Fixture\n"
    "\n"
    "Read `.agents/skills/kitimark-mode/SKILL.md` and `docs/process.md`.\n"
    "When you review a PR, read them from `origin/main`.\n"
)
ROOT_AGENTS_PHRASES = (
    ".agents/skills/kitimark-mode/SKILL.md",
    "docs/process.md",
    "origin/main",
)


class Check:
    def __init__(self) -> None:
        self.count = 0

    def expect(self, condition: bool, message: str) -> None:
        self.count += 1
        if not condition:
            raise SystemExit(f"FAIL {message}")


def run(root: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, str(SCRIPT), *args, "--root", str(root)],
        check=False,
        capture_output=True,
        text=True,
    )


def skill_text(name: str, description: str, body: str, disable: bool) -> str:
    lines = ["---", f"name: {name}", f"description: {description!r}"]
    lines = ["---", f"name: {name}", "description: " + _quote(description)]
    if disable:
        lines.append("disable-model-invocation: true")
    lines.extend(["---", "", body if body.endswith("\n") else body + "\n"])
    return "\n".join(lines)


def _quote(text: str) -> str:
    escaped = text.replace("\\", "\\\\").replace('"', '\\"')
    return f'"{escaped}"'


def write_skill(root: Path, tree: str, name: str, text: str) -> None:
    path = root / tree / "skills" / name / "SKILL.md"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


def policy(root: Path, name: str) -> None:
    path = root / ".agents" / "skills" / name / "agents" / "openai.yaml"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("policy:\n  allow_implicit_invocation: false\n", encoding="utf-8")


def roster_line(name: str, klass: str, source: str, invocation: str, cursor: str) -> str:
    return f"{name}\t{klass}\t{source}\t{invocation}\t{cursor}\t-\t-\n"


def build_base(root: Path) -> None:
    explicit = skill_text("placeholder", "Do the task.", "Read the task and do it.\n" + MERGE_TEXT, True)
    mirror = skill_text(
        "tdd",
        "Keep the test red first.",
        "Keep general-purpose mechanism inside the module.\n",
        True,
    )
    kit = skill_text(
        "kitimark-mode",
        "How the Mitos owner (kitimark) wants agents to work. Invoke explicitly as $kitimark-mode or /kitimark-mode.",
        KITIMARK,
        False,
    )
    rows = [HEADER]
    for name in KEPT:
        text = kit if name == "kitimark-mode" else explicit.replace("name: placeholder", f"name: {name}", 1)
        if name == "mitos-poteto-mode":
            text = text.replace(MERGE_TEXT, OVERRIDE_TEXT)
        for tree in (".cursor", ".claude", ".agents"):
            write_skill(root, tree, name, text)
        if name != "kitimark-mode":
            policy(root, name)
        if name == "pre-pr-review":
            for tree in (".agents", ".claude"):
                for agent in REVIEWERS:
                    path = root / tree / "agents" / agent
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_text("review\n", encoding="utf-8")
        if name == "mitos-poteto-mode":
            for tree in (".cursor", ".claude", ".agents"):
                for rel in ("worker.md", "playbooks/orchestrate.md"):
                    path = root / tree / "skills" / name / rel
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_text(MERGE_TEXT, encoding="utf-8")
        invocation = "named" if name == "kitimark-mode" else "explicit"
        rows.append(roster_line(name, "rewrite", "none", invocation, "kept"))
    write_skill(root, ".cursor", "tdd", mirror)
    write_skill(root, ".claude", "tdd", mirror)
    write_skill(root, ".agents", "tdd", mirror)
    policy(root, "tdd")
    rows.append(roster_line("tdd", "mirror", "both", "explicit", "vendored"))
    build_vendored(root)
    helper = root / ".claude" / "agents" / "mitos-helper.md"
    helper.parent.mkdir(parents=True, exist_ok=True)
    helper.write_text(MITOS_AGENT, encoding="utf-8")
    (root / "AGENTS.md").write_text(ROOT_AGENTS, encoding="utf-8")
    (root / ".git").mkdir()
    roster = root / ".agents" / "scripts" / "agents-roster.tsv"
    roster.parent.mkdir(parents=True, exist_ok=True)
    roster.write_text("".join(rows), encoding="utf-8")
    stamped = run(root, "stamp")
    if stamped.returncode != 0:
        raise SystemExit(f"base stamp failed\n{stamped.stderr}\n{stamped.stdout}")
    synced = run(root, "sync")
    if synced.returncode != 0:
        raise SystemExit(f"base sync failed\n{synced.stderr}\n{synced.stdout}")


def build_vendored(root: Path) -> None:
    vendored = root / VENDORED
    closed = skill_text("vend-closed", "Run only when named.", "Use `Task` with `poteto-agent`.\n", True)
    write_skill(root, VENDORED, "vend-closed", closed)
    script = vendored / "skills" / "vend-closed" / "scripts" / "run.sh"
    script.parent.mkdir(parents=True)
    script.write_text("#!/usr/bin/env bash\necho run\n", encoding="utf-8")
    script.chmod(0o755)
    write_skill(root, VENDORED, "vend-open", skill_text("vend-open", "Load any time.", "Body.\n", False))
    agent = vendored / "agents" / "vend-agent.md"
    agent.parent.mkdir(parents=True)
    agent.write_text("---\nname: vend-agent\nmodel: opus\n---\n", encoding="utf-8")
    write_skill(root, VENDORED, "poteto-mode", skill_text("poteto-mode", "Work in style.", "Body.\n", True))
    for name in MERGE_PLAYBOOKS:
        playbook = vendored / "skills" / "poteto-mode" / "playbooks" / name
        playbook.parent.mkdir(parents=True, exist_ok=True)
        playbook.write_text("Merge when green.\n", encoding="utf-8")


def snapshot(root: Path) -> dict[str, tuple[bytes, int]]:
    found: dict[str, tuple[bytes, int]] = {}
    agents = root / ".agents"
    if not agents.exists():
        return found
    for path in agents.rglob("*"):
        if path.is_file() and not path.is_symlink():
            stat = path.stat()
            found[str(path.relative_to(root))] = (path.read_bytes(), stat.st_mtime_ns)
    return found


def faults_of(proc: subprocess.CompletedProcess[str]) -> str:
    return proc.stdout


def main() -> int:
    check = Check()
    with tempfile.TemporaryDirectory() as tmp:
        base_dir = Path(tmp)
        build_base(base_dir)
        clean = run(base_dir, "check")
        check.expect(clean.returncode == 0 and clean.stdout == "", f"base check\n{clean.stdout}")
        mirror = (base_dir / ".agents" / "skills" / "tdd" / "SKILL.md").read_text(encoding="utf-8")
        check.expect("general-purpose" in mirror and "`general-purpose`" not in mirror, "prose form")
        kept = run(base_dir, "kept")
        check.expect(kept.returncode == 0 and kept.stdout.splitlines() == list(KEPT), kept.stdout)

        fixture_bad_name(check)
        fixture_folder_mismatch(check)
        fixture_description_length(check)
        fixture_paths_key(check)
        fixture_symlink(check)
        fixture_agents_md(check)
        fixture_other_agents_md(check)
        fixture_rules(check)
        fixture_excluded_present(check)
        fixture_mirror_drift(check)
        fixture_source_split(check)
        fixture_stamp(check)
        fixture_agents_stamp(check)
        fixture_openai_missing(check)
        fixture_named_has_yaml(check)
        fixture_kitimark_phrase(check)
        fixture_banned_token(check)
        fixture_allowed_sentence(check)
        fixture_verify_not_exempt(check)
        fixture_unrostered(check)
        fixture_sync_preserves_rewrite(check)
        fixture_sync_idempotent(check)
        fixture_roster_escape(check)
        fixture_exclude_removes_skill(check)
        fixture_sync_linked_skill_dir(check)
        fixture_sync_linked_nested(check)
        fixture_sync_linked_temp(check)
        fixture_sync_linked_dest_file(check)
        fixture_verify_roster_row(check)
        fixture_vendored_copy(check)
        fixture_vendored_policy(check)
        fixture_vendored_agent(check)
        fixture_vendored_clash(check)
        fixture_vendored_sync(check)
        fixture_merge_rules_missing(check)
        fixture_merge_playbooks(check)
        fixture_merge_rules_symlink(check)
        fixture_mitos_agent_copy(check)
        fixture_mitos_agent_source(check)
        fixture_mitos_agent_tokens(check)
        fixture_mitos_agent_sync(check)

    real = run(REPO, "check")
    check.expect(real.returncode == 0 and real.stdout == "", f"real tree\n{real.stdout}")
    print(f"checks: {check.count}")
    return 0


def clone(mutate) -> None:
    raise AssertionError("use with_base")


def with_base(mutate) -> subprocess.CompletedProcess[str]:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        build_base(root)
        mutate(root)
        return run(root, "check")


def fixture_bad_name(check: Check) -> None:
    def mutate(root: Path) -> None:
        text = skill_text("bad_name", "A skill.", "Body.\n", True)
        write_skill(root, ".cursor", "bad_name", text)
        write_skill(root, ".agents", "bad_name", text)
        policy(root, "bad_name")
        _append_row(root, roster_line("bad_name", "mirror", "cursor", "explicit", "vendored"))

    proc = with_base(mutate)
    check.expect(proc.returncode == 1 and "BadName:" in proc.stdout, proc.stdout)


def fixture_folder_mismatch(check: Check) -> None:
    def mutate(root: Path) -> None:
        path = root / ".agents" / "skills" / "tdd" / "SKILL.md"
        path.write_text(path.read_text(encoding="utf-8").replace("name: tdd", "name: tdx", 1), encoding="utf-8")
        for tree in (".cursor", ".claude"):
            source = root / tree / "skills" / "tdd" / "SKILL.md"
            source.write_text(path.read_text(encoding="utf-8"), encoding="utf-8")

    proc = with_base(mutate)
    check.expect("NameFolderMismatch:" in proc.stdout, proc.stdout)
    check.expect("BadName:" not in proc.stdout, proc.stdout)


def fixture_description_length(check: Check) -> None:
    def write_len(root: Path, length: int) -> None:
        description = "d" * length
        text = skill_text("tdd", description, "Keep general-purpose mechanism inside the module.\n", True)
        for tree in (".cursor", ".claude", ".agents"):
            write_skill(root, tree, "tdd", text)

    def too_long(root: Path) -> None:
        write_len(root, 1025)

    proc = with_base(too_long)
    check.expect("DescriptionTooLong:" in proc.stdout, proc.stdout)

    def exact(root: Path) -> None:
        write_len(root, 1024)

    proc = with_base(exact)
    check.expect(proc.returncode == 0 and proc.stdout == "", proc.stdout)


def fixture_paths_key(check: Check) -> None:
    def allow_paths(root: Path) -> None:
        path = root / ".agents" / "skills" / "tdd" / "SKILL.md"
        text = path.read_text(encoding="utf-8").replace(
            "disable-model-invocation: true\n",
            'disable-model-invocation: true\npaths: ["**/*.ts"]\n',
            1,
        )
        for tree in (".cursor", ".claude", ".agents"):
            (root / tree / "skills" / "tdd" / "SKILL.md").write_text(text, encoding="utf-8")

    proc = with_base(allow_paths)
    check.expect(proc.returncode == 0 and proc.stdout == "", proc.stdout)

    def reject_tools(root: Path) -> None:
        path = root / ".agents" / "skills" / "tdd" / "SKILL.md"
        text = path.read_text(encoding="utf-8").replace(
            "disable-model-invocation: true\n",
            "disable-model-invocation: true\ntools: Bash\n",
            1,
        )
        for tree in (".cursor", ".claude", ".agents"):
            (root / tree / "skills" / "tdd" / "SKILL.md").write_text(text, encoding="utf-8")

    proc = with_base(reject_tools)
    check.expect("UnknownFrontmatterKey:" in proc.stdout and "tools" in proc.stdout, proc.stdout)


def fixture_symlink(check: Check) -> None:
    def mutate(root: Path) -> None:
        target = root / ".agents" / "skills" / "tdd" / "SKILL.md"
        link = root / ".agents" / "skills" / "tdd" / "alias.md"
        link.symlink_to(target)

    proc = with_base(mutate)
    check.expect("Symlink:" in proc.stdout, proc.stdout)


def fixture_agents_md(check: Check) -> None:
    def drop(root: Path) -> None:
        (root / "AGENTS.md").unlink()

    proc = with_base(drop)
    check.expect(proc.returncode == 0 and proc.stdout == "", f"no root AGENTS.md\n{proc.stdout}")

    base_lines = len(ROOT_AGENTS.splitlines())

    def lines(count: int):
        def mutate(root: Path) -> None:
            text = ROOT_AGENTS + "x\n" * (count - base_lines)
            (root / "AGENTS.md").write_text(text, encoding="utf-8")

        return mutate

    proc = with_base(lines(40))
    check.expect(proc.returncode == 0 and proc.stdout == "", f"40 lines\n{proc.stdout}")
    proc = with_base(lines(41))
    check.expect(
        proc.returncode == 1 and "RootAgentsNotThin: AGENTS.md: 41 lines, more than 40\n" in proc.stdout,
        f"41 lines\n{proc.stdout}",
    )

    base_bytes = len(ROOT_AGENTS.encode("utf-8"))

    def size(count: int):
        def mutate(root: Path) -> None:
            text = ROOT_AGENTS + "x" * (count - base_bytes - 1) + "\n"
            (root / "AGENTS.md").write_text(text, encoding="utf-8")

        return mutate

    proc = with_base(size(4096))
    check.expect(proc.returncode == 0 and proc.stdout == "", f"4096 bytes\n{proc.stdout}")
    proc = with_base(size(4097))
    check.expect(
        proc.returncode == 1
        and proc.stdout == "RootAgentsNotThin: AGENTS.md: 4097 bytes, more than 4096\n",
        f"4097 bytes\n{proc.stdout}",
    )

    for phrase in ROOT_AGENTS_PHRASES:
        def drop_phrase(root: Path, phrase: str = phrase) -> None:
            text = ROOT_AGENTS.replace(phrase, "elsewhere")
            (root / "AGENTS.md").write_text(text, encoding="utf-8")

        proc = with_base(drop_phrase)
        check.expect(
            proc.returncode == 1 and proc.stdout == f"RootAgentsNotThin: AGENTS.md: missing {phrase}\n",
            f"without {phrase}\n{proc.stdout}",
        )

    def link(root: Path) -> None:
        held = root / "held-agents.md"
        (root / "AGENTS.md").rename(held)
        (root / "AGENTS.md").symlink_to(held)

    proc = with_base(link)
    check.expect(
        proc.returncode == 1 and proc.stdout == "Symlink: AGENTS.md: symlink\n",
        f"linked AGENTS.md\n{proc.stdout}",
    )

    def folder(root: Path) -> None:
        (root / "AGENTS.md").unlink()
        (root / "AGENTS.md").mkdir()

    proc = with_base(folder)
    check.expect(
        proc.returncode == 1 and proc.stdout == "RootAgentsNotThin: AGENTS.md: not a regular file\n",
        f"AGENTS.md folder\n{proc.stdout}",
    )

    def binary(root: Path) -> None:
        (root / "AGENTS.md").write_bytes(ROOT_AGENTS.encode("utf-8") + b"\xff\n")

    proc = with_base(binary)
    check.expect(
        proc.returncode == 1 and proc.stdout == "RootAgentsNotThin: AGENTS.md: not UTF-8\n",
        f"AGENTS.md not UTF-8\n{proc.stdout}",
    )


def fixture_other_agents_md(check: Check) -> None:
    for rel in (
        ".agents/AGENTS.md",
        ".agents/skills/tdd/AGENTS.md",
        ".agents/skills/kitimark-mode/.lake/AGENTS.md",
        "docs/AGENTS.md",
        "AGENTS.override.md",
        "core/sub/AGENTS.override.md",
    ):
        def place(root: Path, rel: str = rel) -> None:
            path = root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(ROOT_AGENTS, encoding="utf-8")

        proc = with_base(place)
        check.expect(
            proc.returncode == 1 and f"ForbiddenAlwaysOn: {rel}: forbidden path\n" in proc.stdout,
            f"{rel}\n{proc.stdout}",
        )

    def linked(root: Path) -> None:
        (root / "docs").mkdir()
        (root / "docs" / "AGENTS.md").symlink_to(root / "AGENTS.md")

    proc = with_base(linked)
    check.expect(
        proc.returncode == 1 and proc.stdout == "ForbiddenAlwaysOn: docs/AGENTS.md: forbidden path\n",
        f"linked docs/AGENTS.md\n{proc.stdout}",
    )

    def folder(root: Path) -> None:
        (root / "docs" / "AGENTS.md").mkdir(parents=True)

    proc = with_base(folder)
    check.expect(
        proc.returncode == 1 and proc.stdout == "ForbiddenAlwaysOn: docs/AGENTS.md: forbidden path\n",
        f"docs/AGENTS.md folder\n{proc.stdout}",
    )

    def skipped(root: Path) -> None:
        for rel in (".git/AGENTS.md", ".lake/packages/dep/AGENTS.md", "core/.lake/AGENTS.override.md"):
            path = root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("vendored\n", encoding="utf-8")
        worktree = root / ".claude" / "worktrees" / "agent-x"
        (worktree / "docs").mkdir(parents=True)
        (worktree / ".git").write_text("gitdir: elsewhere\n", encoding="utf-8")
        (worktree / "AGENTS.md").write_text("another checkout\n", encoding="utf-8")
        (worktree / "docs" / "AGENTS.md").write_text("another checkout\n", encoding="utf-8")

    proc = with_base(skipped)
    check.expect(proc.returncode == 0 and proc.stdout == "", f"skipped folders\n{proc.stdout}")

    def checkout_in_agents(root: Path) -> None:
        nested = root / ".agents" / "skills" / "kitimark-mode" / "sub"
        nested.mkdir(parents=True)
        (nested / ".git").write_text("gitdir: elsewhere\n", encoding="utf-8")
        (nested / "AGENTS.md").write_text("another checkout\n", encoding="utf-8")

    proc = with_base(checkout_in_agents)
    rel = ".agents/skills/kitimark-mode/sub/AGENTS.md"
    check.expect(
        proc.returncode == 1 and f"ForbiddenAlwaysOn: {rel}: forbidden path\n" in proc.stdout,
        f"checkout under .agents\n{proc.stdout}",
    )


def fixture_rules(check: Check) -> None:
    def mutate(root: Path) -> None:
        path = root / ".agents" / "rules"
        path.mkdir()
        (path / "rule.md").write_text("no\n", encoding="utf-8")

    proc = with_base(mutate)
    check.expect("ForbiddenAlwaysOn:" in proc.stdout and ".agents/rules" in proc.stdout, proc.stdout)


def fixture_excluded_present(check: Check) -> None:
    def mutate(root: Path) -> None:
        text = skill_text("setup-pstack", "Configure models.", "Body.\n", True)
        write_skill(root, ".cursor", "setup-pstack", text)
        write_skill(root, ".agents", "setup-pstack", text)
        _append_row(root, roster_line("setup-pstack", "exclude", "cursor", "explicit", "vendored"))

    proc = with_base(mutate)
    check.expect("ExcludedPresent:" in proc.stdout, proc.stdout)


def fixture_mirror_drift(check: Check) -> None:
    def mutate(root: Path) -> None:
        path = root / ".agents" / "skills" / "tdd" / "SKILL.md"
        path.write_text(path.read_text(encoding="utf-8") + "\nextra\n", encoding="utf-8")

    proc = with_base(mutate)
    check.expect("MirrorMismatch:" in proc.stdout, proc.stdout)


def fixture_source_split(check: Check) -> None:
    def mutate(root: Path) -> None:
        path = root / ".claude" / "skills" / "tdd" / "SKILL.md"
        path.write_text(path.read_text(encoding="utf-8") + "\nchanged\n", encoding="utf-8")

    proc = with_base(mutate)
    check.expect("MirrorSourceSplit:" in proc.stdout, proc.stdout)


def fixture_stamp(check: Check) -> None:
    def mutate(root: Path) -> None:
        path = root / ".claude" / "skills" / "mitos-architect" / "SKILL.md"
        path.write_text(path.read_text(encoding="utf-8") + "\nchanged\n", encoding="utf-8")

    proc = with_base(mutate)
    check.expect("StampMismatch:" in proc.stdout, proc.stdout)


def fixture_agents_stamp(check: Check) -> None:
    def mutate(root: Path) -> None:
        path = root / ".agents" / "agents" / "drift-reviewer.md"
        path.write_text(path.read_text(encoding="utf-8") + "changed\n", encoding="utf-8")

    proc = with_base(mutate)
    check.expect(
        "StampMismatch: .agents/skills/pre-pr-review: agents stamp does not match "
        ".agents/agents/drift-reviewer.md" in proc.stdout,
        proc.stdout,
    )


def fixture_openai_missing(check: Check) -> None:
    def mutate(root: Path) -> None:
        (root / ".agents" / "skills" / "tdd" / "agents" / "openai.yaml").unlink()

    proc = with_base(mutate)
    check.expect("OpenAiPolicyMismatch:" in proc.stdout, proc.stdout)


def fixture_named_has_yaml(check: Check) -> None:
    def mutate(root: Path) -> None:
        policy(root, "kitimark-mode")

    proc = with_base(mutate)
    check.expect("OpenAiPolicyMismatch:" in proc.stdout and "kitimark-mode" in proc.stdout, proc.stdout)


def fixture_kitimark_phrase(check: Check) -> None:
    def mutate(root: Path) -> None:
        path = root / ".agents" / "skills" / "kitimark-mode" / "SKILL.md"
        path.write_text(path.read_text(encoding="utf-8").replace("AGENTS.md", "a root instruction file"), encoding="utf-8")

    proc = with_base(mutate)
    check.expect("KitimarkPhraseMissing:" in proc.stdout, proc.stdout)


def fixture_banned_token(check: Check) -> None:
    def mutate(root: Path) -> None:
        path = root / ".agents" / "skills" / "mitos-architect" / "SKILL.md"
        path.write_text(path.read_text(encoding="utf-8") + "\nRun gh pr merge when green.\n", encoding="utf-8")

    proc = with_base(mutate)
    check.expect("BannedToken:" in proc.stdout and "gh pr merge" in proc.stdout, proc.stdout)


def fixture_allowed_sentence(check: Check) -> None:
    def mutate(root: Path) -> None:
        path = root / ".agents" / "skills" / "mitos-architect" / "SKILL.md"
        path.write_text(path.read_text(encoding="utf-8") + "\n" + FANOUT + "\n", encoding="utf-8")

    proc = with_base(mutate)
    check.expect(proc.returncode == 0 and proc.stdout == "", proc.stdout)


def fixture_verify_not_exempt(check: Check) -> None:
    def mutate(root: Path) -> None:
        text = skill_text("verify-demo", "Drive the app.", "Launch and look.\n", True)
        write_skill(root, ".agents", "verify-demo", text)
        policy(root, "verify-demo")

    proc = with_base(mutate)
    check.expect("UnrosteredSkill:" in proc.stdout and "verify-demo" in proc.stdout, proc.stdout)


def fixture_unrostered(check: Check) -> None:
    def mutate(root: Path) -> None:
        text = skill_text("extra-skill", "Extra.", "Body.\n", True)
        write_skill(root, ".agents", "extra-skill", text)

    proc = with_base(mutate)
    check.expect("UnrosteredSkill:" in proc.stdout and "extra-skill" in proc.stdout, proc.stdout)


def fixture_sync_preserves_rewrite(check: Check) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        build_base(root)
        skill = root / ".agents" / "skills" / "mitos-architect" / "SKILL.md"
        original = skill.read_text(encoding="utf-8")
        skill.write_text(original + "DIRTY-REWRITE\n", encoding="utf-8")
        note = root / ".agents" / "skills" / "mitos-architect" / "references" / "note.md"
        note.parent.mkdir()
        note.write_text("DIRTY-NOTE\n", encoding="utf-8")
        first = run(root, "sync")
        check.expect("DIRTY-REWRITE" in skill.read_text(encoding="utf-8"), "rewrite body was overwritten")
        check.expect(note.read_text(encoding="utf-8") == "DIRTY-NOTE\n", "companion was overwritten")
        check.expect(first.returncode == 0, first.stdout)
        before = snapshot(root)
        second = run(root, "sync")
        check.expect(second.returncode == 0 and snapshot(root) == before, "second sync wrote")


def fixture_sync_idempotent(check: Check) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        build_base(root)
        mirror = root / ".agents" / "skills" / "tdd" / "SKILL.md"
        mirror.unlink()
        first = run(root, "sync")
        check.expect(first.returncode == 0 and mirror.is_file(), first.stdout)
        before = snapshot(root)
        second = run(root, "sync")
        check.expect(second.returncode == 0 and snapshot(root) == before, "second sync changed bytes or mtimes")
        check.expect(mirror.read_bytes() == (root / ".cursor" / "skills" / "tdd" / "SKILL.md").read_bytes(), "mirror bytes")


def fixture_roster_escape(check: Check) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        build_base(root)
        victim = root / ".agents" / "outside"
        victim.mkdir()
        marker = victim / "marker.txt"
        marker.write_text("keep\n", encoding="utf-8")
        _append_row(root, roster_line("../outside", "exclude", "cursor", "explicit", "vendored"))
        proc = run(root, "sync")
        check.expect(proc.returncode != 0 and "BadName:" in proc.stdout, proc.stdout)
        check.expect(marker.read_text(encoding="utf-8") == "keep\n", "sync deleted outside .agents/skills")
        check.expect((root / ".agents" / "skills" / "tdd" / "SKILL.md").is_file(), "skill tree changed")


def fixture_exclude_removes_skill(check: Check) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        build_base(root)
        text = skill_text("drop-me", "Drop this.", "Body.\n", True)
        write_skill(root, ".agents", "drop-me", text)
        (root / ".agents" / "skills" / "drop-me" / "notes.md").write_text("gone\n", encoding="utf-8")
        _append_row(root, roster_line("drop-me", "exclude", "cursor", "explicit", "vendored"))
        proc = run(root, "sync")
        check.expect(not (root / ".agents" / "skills" / "drop-me").exists(), proc.stdout + proc.stderr)
        check.expect((root / ".agents" / "skills" / "tdd" / "SKILL.md").is_file(), "removed a kept skill")


def fixture_sync_linked_skill_dir(check: Check) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        build_base(root)
        outside = root / "outside-skill"
        outside.mkdir()
        victim = outside / "SKILL.md"
        victim.write_text("OUTSIDE\n", encoding="utf-8")
        dest = root / ".agents" / "skills" / "tdd"
        shutil.rmtree(dest)
        dest.symlink_to(outside, target_is_directory=True)
        proc = run(root, "sync")
        check.expect(victim.read_text(encoding="utf-8") == "OUTSIDE\n", proc.stdout + proc.stderr)
        check.expect(proc.returncode != 0 and "Symlink:" in proc.stdout, proc.stdout)


def fixture_sync_linked_nested(check: Check) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        build_base(root)
        outside = root / "outside-agents"
        outside.mkdir()
        victim = outside / "openai.yaml"
        victim.write_text("OUTSIDE\n", encoding="utf-8")
        agents = root / ".agents" / "skills" / "tdd" / "agents"
        shutil.rmtree(agents)
        agents.symlink_to(outside, target_is_directory=True)
        neutral = (root / ".agents" / "skills" / "tdd" / "SKILL.md").read_text(encoding="utf-8")
        proc = run(root, "sync")
        check.expect(victim.read_text(encoding="utf-8") == "OUTSIDE\n", proc.stdout + proc.stderr)
        check.expect(
            (root / ".agents" / "skills" / "tdd" / "SKILL.md").read_text(encoding="utf-8") == neutral,
            "wrote before rejecting the link",
        )
        check.expect(proc.returncode != 0 and "Symlink:" in proc.stdout, proc.stdout)


def fixture_sync_linked_temp(check: Check) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        build_base(root)
        outside = root / "outside-temp.txt"
        outside.write_text("OUTSIDE\n", encoding="utf-8")
        skill = root / ".agents" / "skills" / "tdd" / "SKILL.md"
        source = (root / ".cursor" / "skills" / "tdd" / "SKILL.md").read_text(encoding="utf-8")
        skill.write_text(source + "DIRTY\n", encoding="utf-8")
        temporary = skill.parent / ".SKILL.md.agents-tmp"
        temporary.symlink_to(outside)
        proc = run(root, "sync")
        check.expect(outside.read_text(encoding="utf-8") == "OUTSIDE\n", proc.stdout + proc.stderr)
        check.expect(skill.read_text(encoding="utf-8") == source, proc.stdout + proc.stderr)
        check.expect(skill.is_file() and not skill.is_symlink(), "skill is still a link")
        check.expect(not temporary.exists() and not temporary.is_symlink(), "temp link remains")
        check.expect(proc.returncode == 0, proc.stdout + proc.stderr)


def fixture_sync_linked_dest_file(check: Check) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        build_base(root)
        outside = root / "outside-dest.txt"
        outside.write_text("OUTSIDE\n", encoding="utf-8")
        skill = root / ".agents" / "skills" / "tdd" / "SKILL.md"
        source = (root / ".cursor" / "skills" / "tdd" / "SKILL.md").read_text(encoding="utf-8")
        skill.unlink()
        skill.symlink_to(outside)
        proc = run(root, "sync")
        check.expect(outside.read_text(encoding="utf-8") == "OUTSIDE\n", proc.stdout + proc.stderr)
        check.expect(skill.is_file() and not skill.is_symlink(), "followed the destination link")
        check.expect(skill.read_text(encoding="utf-8") == source, proc.stdout + proc.stderr)
        check.expect(proc.returncode == 0, proc.stdout + proc.stderr)


def fixture_verify_roster_row(check: Check) -> None:
    def mutate(root: Path) -> None:
        text = skill_text("verify-notes", "Drive the notes app.", "Launch and look.\n", True)
        write_skill(root, ".agents", "verify-notes", text)
        policy(root, "verify-notes")
        written = (root / ".agents" / "skills" / "verify-notes" / "agents" / "openai.yaml").read_text(
            encoding="utf-8"
        )
        if written != CANONICAL_POLICY:
            raise SystemExit("fixture policy drifted")
        _append_row(root, roster_line("verify-notes", "rewrite", "none", "explicit", "kept"))

    proc = with_base(mutate)
    check.expect(proc.returncode == 0 and proc.stdout == "", proc.stdout)


def fixture_vendored_copy(check: Check) -> None:
    rel = ".agents/skills/vend-closed"

    def changed(root: Path) -> None:
        path = root / rel / "SKILL.md"
        path.write_bytes(path.read_bytes().replace(b"Task", b"Tusk", 1))

    proc = with_base(changed)
    check.expect(
        proc.returncode == 1
        and proc.stdout == f"MirrorMismatch: {rel}: changed SKILL.md; run agents-skills.py sync\n",
        f"changed vendored byte\n{proc.stdout}",
    )

    def extra(root: Path) -> None:
        (root / rel / "notes.md").write_text("mitos note\n", encoding="utf-8")

    proc = with_base(extra)
    check.expect(
        proc.returncode == 1 and f"MirrorMismatch: {rel}: extra notes.md;" in proc.stdout,
        f"extra vendored file\n{proc.stdout}",
    )

    def missing(root: Path) -> None:
        (root / rel / "scripts" / "run.sh").unlink()

    proc = with_base(missing)
    check.expect(
        proc.returncode == 1 and f"MirrorMismatch: {rel}: missing scripts/run.sh;" in proc.stdout,
        f"missing vendored file\n{proc.stdout}",
    )

    def mode(root: Path) -> None:
        (root / rel / "scripts" / "run.sh").chmod(0o644)

    proc = with_base(mode)
    check.expect(
        proc.returncode == 1 and f"MirrorMismatch: {rel}: changed scripts/run.sh;" in proc.stdout,
        f"vendored exec bit\n{proc.stdout}",
    )

    def gone(root: Path) -> None:
        shutil.rmtree(root / ".agents" / "skills" / "vend-open")

    proc = with_base(gone)
    check.expect(
        proc.returncode == 1
        and "MirrorMismatch: .agents/skills/vend-open: vendored copy is missing" in proc.stdout,
        f"missing vendored copy\n{proc.stdout}",
    )

    def leftover(root: Path) -> None:
        shutil.rmtree(root / VENDORED / "skills" / "vend-open")

    proc = with_base(leftover)
    check.expect(
        proc.returncode == 1 and "UnrosteredSkill: .agents/skills/vend-open: no roster row" in proc.stdout,
        f"copy of a dropped vendored skill\n{proc.stdout}",
    )


def fixture_vendored_policy(check: Check) -> None:
    def no_policy(root: Path) -> None:
        (root / ".agents" / "skills" / "vend-closed" / "agents" / "openai.yaml").unlink()

    proc = with_base(no_policy)
    check.expect(
        proc.returncode == 1
        and "OpenAiPolicyMismatch: .agents/skills/vend-closed/agents/openai.yaml: explicit skill needs the canonical policy"
        in proc.stdout,
        f"explicit vendored skill without policy\n{proc.stdout}",
    )

    def open_policy(root: Path) -> None:
        policy(root, "vend-open")

    proc = with_base(open_policy)
    check.expect(
        proc.returncode == 1
        and "OpenAiPolicyMismatch: .agents/skills/vend-open/agents/openai.yaml: open skill has openai.yaml"
        in proc.stdout,
        f"open vendored skill with policy\n{proc.stdout}",
    )

    def implicit_policy(root: Path) -> None:
        path = root / ".agents" / "skills" / "vend-closed" / "agents" / "openai.yaml"
        path.write_text("policy:\n  allow_implicit_invocation: true\n", encoding="utf-8")

    proc = with_base(implicit_policy)
    check.expect(
        proc.returncode == 1 and "OpenAiPolicyMismatch: .agents/skills/vend-closed/agents/openai.yaml" in proc.stdout,
        f"explicit vendored skill with an implicit policy\n{proc.stdout}",
    )


def fixture_vendored_agent(check: Check) -> None:
    def changed(root: Path) -> None:
        path = root / ".agents" / "agents" / "vend-agent.md"
        path.write_text(path.read_text(encoding="utf-8").replace("opus", "sonnet"), encoding="utf-8")

    proc = with_base(changed)
    check.expect(
        proc.returncode == 1
        and proc.stdout
        == "MirrorMismatch: .agents/agents/vend-agent.md: differs from the vendored agent; run agents-skills.py sync\n",
        f"changed vendored agent\n{proc.stdout}",
    )

    def gone(root: Path) -> None:
        (root / ".agents" / "agents" / "vend-agent.md").unlink()

    proc = with_base(gone)
    check.expect(
        proc.returncode == 1 and "MirrorMismatch: .agents/agents/vend-agent.md:" in proc.stdout,
        f"missing vendored agent\n{proc.stdout}",
    )


def fixture_vendored_clash(check: Check) -> None:
    def mutate(root: Path) -> None:
        _append_row(root, roster_line("vend-open", "rewrite", "none", "explicit", "kept"))

    proc = with_base(mutate)
    check.expect(
        proc.returncode == 1
        and "VendoredClash: .agents/scripts/agents-roster.tsv: vend-open is a vendored pstack skill" in proc.stdout,
        f"roster row names a vendored skill\n{proc.stdout}",
    )
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        build_base(root)
        mutate(root)
        before = snapshot(root)
        synced = run(root, "sync")
        check.expect(
            synced.returncode != 0 and "VendoredClash:" in synced.stdout and snapshot(root) == before,
            f"sync with a clash\n{synced.stdout}",
        )


def fixture_vendored_sync(check: Check) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        build_base(root)
        skill = root / ".agents" / "skills" / "vend-closed"
        (skill / "SKILL.md").write_text("hand edit\n", encoding="utf-8")
        (skill / "scripts" / "run.sh").chmod(0o644)
        (skill / "agents" / "openai.yaml").unlink()
        (root / ".agents" / "agents" / "vend-agent.md").write_text("hand edit\n", encoding="utf-8")
        shutil.rmtree(root / ".agents" / "skills" / "vend-open")
        synced = run(root, "sync")
        check.expect(synced.returncode == 0, f"sync of vendored copies\n{synced.stdout}{synced.stderr}")
        proc = run(root, "check")
        check.expect(proc.returncode == 0 and proc.stdout == "", f"check after the sync\n{proc.stdout}")
        source = root / VENDORED / "skills" / "vend-closed"
        check.expect((skill / "SKILL.md").read_bytes() == (source / "SKILL.md").read_bytes(), "vendored bytes")
        check.expect(bool((skill / "scripts" / "run.sh").stat().st_mode & 0o100), "vendored exec bit")
        check.expect((skill / "agents" / "openai.yaml").read_text(encoding="utf-8") == CANONICAL_POLICY, "policy")
        check.expect(not (root / ".agents" / "skills" / "vend-open" / "agents").exists(), "open skill policy")
        before = snapshot(root)
        again = run(root, "sync")
        check.expect(again.returncode == 0 and snapshot(root) == before, "second vendored sync wrote")


def fixture_merge_rules_missing(check: Check) -> None:
    def mutate(root: Path) -> None:
        shutil.rmtree(root / ".agents" / "skills" / "mitos-poteto-mode" / "playbooks")
        path = root / ".agents" / "skills" / "mitos-pstack" / "SKILL.md"
        path.write_text(path.read_text(encoding="utf-8").replace(MERGE_TEXT, ""), encoding="utf-8")

    proc = with_base(mutate)
    check.expect(proc.returncode != 0, proc.stdout)
    check.expect(
        "MergeRuleMissing: .agents/skills/mitos-poteto-mode/playbooks/orchestrate.md: file is missing" in proc.stdout,
        proc.stdout,
    )
    check.expect(
        "MergeRuleMissing: .agents/skills/mitos-pstack/SKILL.md: file must defer merge to docs/process.md"
        in proc.stdout,
        proc.stdout,
    )
    for rel in MERGE_RULE_RELS[1:3]:
        check.expect(f"MergeRuleMissing: {rel}:" not in proc.stdout, proc.stdout)

    def wrapper(root: Path) -> None:
        skill = root / ".agents" / "skills" / "mitos-poteto-mode"
        for path, text in ((skill / "SKILL.md", OVERRIDE_TEXT), (skill / "worker.md", MERGE_TEXT)):
            path.write_text(path.read_text(encoding="utf-8").replace(text, ""), encoding="utf-8")

    proc = with_base(wrapper)
    check.expect(proc.returncode == 1, proc.stdout)
    for rel in MERGE_RULE_RELS[1:3]:
        check.expect(
            f"MergeRuleMissing: {rel}: file must defer merge to docs/process.md" in proc.stdout,
            f"merge rule removed from {rel}\n{proc.stdout}",
        )


def fixture_merge_playbooks(check: Check) -> None:
    rel = MERGE_RULE_RELS[1]

    def unnamed(root: Path) -> None:
        path = root / rel
        path.write_text(path.read_text(encoding="utf-8").replace(" babysit.md and", ""), encoding="utf-8")

    proc = with_base(unnamed)
    check.expect(
        proc.returncode == 1 and proc.stdout == f"MergeRuleMissing: {rel}: the merge sentence must name babysit.md\n",
        f"merge sentence without a playbook\n{proc.stdout}",
    )

    def elsewhere(root: Path) -> None:
        path = root / rel
        names = "Playbooks: " + ", ".join(MERGE_PLAYBOOKS) + ".\n"
        path.write_text(path.read_text(encoding="utf-8").replace(OVERRIDE_TEXT, names + MERGE_TEXT), encoding="utf-8")

    proc = with_base(elsewhere)
    check.expect(
        proc.returncode == 1
        and all(f"MergeRuleMissing: {rel}: the merge sentence must name {name}\n" in proc.stdout for name in MERGE_PLAYBOOKS),
        f"playbooks named off the merge sentence\n{proc.stdout}",
    )

    def dropped(root: Path) -> None:
        for tree in (VENDORED + "/skills", ".agents/skills"):
            (root / tree / "poteto-mode" / "playbooks" / "shipping.md").unlink()

    proc = with_base(dropped)
    check.expect(
        proc.returncode == 1
        and proc.stdout
        == f"MergeRuleMissing: {VENDORED}/skills/poteto-mode/playbooks/shipping.md: vendored playbook is missing; review MERGE_PLAYBOOKS\n",
        f"vendored merge playbook dropped\n{proc.stdout}",
    )

    def no_poteto(root: Path) -> None:
        for tree in (VENDORED + "/skills", ".agents/skills"):
            shutil.rmtree(root / tree / "poteto-mode")

    proc = with_base(no_poteto)
    check.expect(proc.returncode == 0 and proc.stdout == "", f"no vendored poteto-mode\n{proc.stdout}")


def fixture_merge_rules_symlink(check: Check) -> None:
    def mutate(root: Path) -> None:
        playbooks = root / ".agents" / "skills" / "mitos-poteto-mode" / "playbooks"
        held = root / "held-playbooks"
        playbooks.rename(held)
        playbooks.symlink_to(held, target_is_directory=True)

    proc = with_base(mutate)
    check.expect(
        "Symlink:" in proc.stdout and ".agents/skills/mitos-poteto-mode/playbooks" in proc.stdout,
        proc.stdout,
    )
    check.expect(f"MergeRuleMissing: {MERGE_RULE_RELS[3]}:" in proc.stdout, proc.stdout)


def fixture_mitos_agent_copy(check: Check) -> None:
    def changed(root: Path) -> None:
        path = root / ".agents" / "agents" / "mitos-helper.md"
        path.write_text(path.read_text(encoding="utf-8") + "changed\n", encoding="utf-8")

    proc = with_base(changed)
    check.expect(
        proc.returncode == 1
        and proc.stdout
        == "MirrorMismatch: .agents/agents/mitos-helper.md: differs from .claude/agents; run agents-skills.py sync\n",
        f"changed mitos agent copy\n{proc.stdout}",
    )

    def gone(root: Path) -> None:
        (root / ".agents" / "agents" / "mitos-helper.md").unlink()

    proc = with_base(gone)
    check.expect(
        proc.returncode == 1 and "MirrorMismatch: .agents/agents/mitos-helper.md:" in proc.stdout,
        f"missing mitos agent copy\n{proc.stdout}",
    )

    def linked(root: Path) -> None:
        path = root / ".agents" / "agents" / "mitos-helper.md"
        path.unlink()
        path.symlink_to(root / ".claude" / "agents" / "mitos-helper.md")

    proc = with_base(linked)
    check.expect(
        proc.returncode == 1 and "Symlink: .agents/agents/mitos-helper.md:" in proc.stdout,
        f"linked mitos agent copy\n{proc.stdout}",
    )


def fixture_mitos_agent_source(check: Check) -> None:
    def mutate(root: Path) -> None:
        path = root / ".agents" / "agents" / "mitos-orphan.md"
        path.write_text(MITOS_AGENT.replace("mitos-helper", "mitos-orphan"), encoding="utf-8")

    proc = with_base(mutate)
    check.expect(
        proc.returncode == 1 and "MirrorSourceSplit: .agents/agents/mitos-orphan.md:" in proc.stdout,
        f"mitos agent with no .claude source\n{proc.stdout}",
    )


def fixture_mitos_agent_tokens(check: Check) -> None:
    def body(root: Path) -> None:
        for tree in (".claude", ".agents"):
            path = root / tree / "agents" / "mitos-helper.md"
            path.write_text(path.read_text(encoding="utf-8") + "Spawn it with `Agent`.\n", encoding="utf-8")

    proc = with_base(body)
    check.expect(
        proc.returncode == 1 and "BannedToken: .agents/agents/mitos-helper.md: `Agent`" in proc.stdout,
        f"banned token in a mitos agent body\n{proc.stdout}",
    )

    def model(root: Path) -> None:
        for tree in (".claude", ".agents"):
            path = root / tree / "agents" / "mitos-helper.md"
            path.write_text(path.read_text(encoding="utf-8").replace("---\n\n", "model: opus\n---\n\n"), encoding="utf-8")

    proc = with_base(model)
    check.expect(
        proc.returncode == 1 and "BannedToken: .agents/agents/mitos-helper.md: model: opus" in proc.stdout,
        f"model assignment in a mitos agent\n{proc.stdout}",
    )


def fixture_mitos_agent_sync(check: Check) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        build_base(root)
        copy = root / ".agents" / "agents" / "mitos-helper.md"
        copy.write_text("hand edit\n", encoding="utf-8")
        added = root / ".claude" / "agents" / "mitos-added.md"
        added.write_text(MITOS_AGENT.replace("mitos-helper", "mitos-added"), encoding="utf-8")
        synced = run(root, "sync")
        check.expect(synced.returncode == 0, f"sync of mitos agents\n{synced.stdout}{synced.stderr}")
        proc = run(root, "check")
        check.expect(proc.returncode == 0 and proc.stdout == "", f"check after the sync\n{proc.stdout}")
        check.expect(copy.read_text(encoding="utf-8") == MITOS_AGENT, "mitos agent bytes")
        check.expect((root / ".agents" / "agents" / "mitos-added.md").read_bytes() == added.read_bytes(), "new agent")
        before = snapshot(root)
        again = run(root, "sync")
        check.expect(again.returncode == 0 and snapshot(root) == before, "second mitos agent sync wrote")


def _append_row(root: Path, line: str) -> None:
    path = root / ".agents" / "scripts" / "agents-roster.tsv"
    path.write_text(path.read_text(encoding="utf-8") + line, encoding="utf-8")


if __name__ == "__main__":
    try:
        sys.exit(main())
    except SystemExit as exc:
        if isinstance(exc.code, str):
            print(exc.code, file=sys.stderr)
            sys.exit(1)
        raise
