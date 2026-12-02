import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


sys.path.insert(0, str(Path(__file__).resolve().parent))
from review_receipts import ReviewReceipts
from test_land_current_review import capture_archive
from test_review_receipts import (BOT_USER, REPO, REPO_ID, REPOSITORY, FixtureGitHub,
                                  publication, pull, push)

ROOT = Path(__file__).resolve().parents[1]
GATE = ROOT / ".lake/build/bin/mitos-gate"
PREFIX = f"repos/{REPO}"

GH = r"""#!/usr/bin/env python3
import json, sys
from pathlib import Path
from urllib.parse import unquote

args = sys.argv[1:]
assert args[0] == "api" and not set(args) & {"-X", "--input"}
if "--method" in args:
    assert args[args.index("--method") + 1] == "GET"
route = unquote(next(a for a in args if a.startswith(("repos/", "users/")) or a == "rate_limit"))
root = Path(__file__).resolve().parents[1]
with (root / "calls").open("a") as log:
    print(route, file=log)
if route == "rate_limit":
    print(1000)
    sys.exit(0)
rows = json.loads((root / "responses").read_text())
if route not in rows:
    sys.exit(1)
value = rows[route]
if route.endswith("/zip"):
    sys.stdout.buffer.write((root / value).read_bytes())
    sys.exit(0)
if "--include" in args:
    print("HTTP/2.0 200 OK\r\n\r\n", end="")
if "--jq" in args:
    assert args[-1] == ".commit.sha"
    print(value["commit"]["sha"])
else:
    print(json.dumps([value] if "--slurp" in args else value))
"""


class ConsumerRoutes(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.repo = self.root / "repo"
        self.repo.mkdir()
        self.bin = self.root / "bin"
        self.bin.mkdir()
        (self.bin / "gh").write_text(GH)
        (self.bin / "gh").chmod(0o755)
        self.tool = self.root / "main-tool"
        bindir = self.tool / ".lake/build/bin"
        bindir.mkdir(parents=True)
        (bindir / "mitos-gate").symlink_to(GATE)
        self.env = {
            "PATH": f"{self.bin}:/usr/bin:/bin", "HOME": str(self.root),
            "MITOS_OWNER": REPOSITORY["owner"]["login"],
            "CLAUDE_PROJECT_DIR": str(self.repo), "MITOS_MAIN_TOOL": str(self.tool),
            "MITOS_GATE": str(GATE), "SNAPSHOT_FETCH": str(ROOT / "gate/snapshot-fetch.sh"),
            "GIT_CONFIG_NOSYSTEM": "1", "GIT_TERMINAL_PROMPT": "0", "GIT_ALLOW_PROTOCOL": "file",
        }
        isolated = patch.dict(os.environ, self.env, clear=True)
        isolated.start()
        self.addCleanup(isolated.stop)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Test")
        self.git("config", "user.email", "test@example.invalid")
        self.git("remote", "add", "origin", f"https://github.com/{REPO}.git")
        (self.repo / "gate").mkdir()
        for name in ("read-review-route.sh", "land_current_review.py", "land_capture.py", "review_receipts.py"):
            shutil.copy(ROOT / "gate" / name, self.repo / "gate" / name)
        self.git("add", "gate")
        self.git("commit", "-qm", "Base")
        self.base = self.git("rev-parse", "HEAD")
        (self.tool / ".lake/main-tool.built").write_text(self.base + "\n")
        self.git("checkout", "-qb", "topic")
        (self.repo / "ordinary.txt").write_text("change\n")
        self.git("add", "ordinary.txt")
        self.git("commit", "-qm", "Change")
        self.head = self.git("rev-parse", "HEAD")
        self.git("checkout", "-q", "main")
        self.pull = pull(self.head, pr=7, ref="refs/heads/topic")
        self.pull.update(changed_files=1, merged=False, draft=False, user={"login": "builder"},
                         labels=[], assignees=[], body="Review this change.")
        self.pull["base"]["sha"] = self.base
        self.receipt_data = {}
        self.files = [{"status": "modified", "filename": "ordinary.txt"}]
        self.serial = 0

    def cmd(self, *args):
        return subprocess.run(args, input="", capture_output=True, text=True, check=True,
                              cwd=self.repo, env=self.env, timeout=30).stdout

    def git(self, *args):
        return self.cmd("git", *args).strip()

    def compare(self, expected, legacy=False, mixed=False):
        self.serial += 1
        pulls = [self.pull]
        if mixed:
            pulls.append(dict(self.pull, number=8, user=dict(REPOSITORY["owner"]), labels=[{"name": "spec-approved"}]))
        data = {
            PREFIX: REPOSITORY,
            PREFIX + "/pulls?state=open&per_page=100": pulls,
            PREFIX + "/pulls?state=open&per_page=11": pulls,
            PREFIX + "/pulls?state=closed&sort=updated&direction=desc&per_page=50": [],
            PREFIX + "/branches/main": {"commit": {"sha": self.base}},
            PREFIX + "/actions/workflows/ci.yml/runs?branch=main&event=push&per_page=1": {"workflow_runs": []},
            PREFIX + "/issues/comments?sort=created&direction=desc&per_page=100": [],
            PREFIX + "/pulls/comments?sort=created&direction=desc&per_page=100": [],
            PREFIX + "/stacks?per_page=100": [],
            PREFIX + "/issues/586": {"user": REPOSITORY["owner"], "title": "Provenance record",
                                     "state": "open", "body": "Independent fixture."},
        }
        for pull in pulls:
            n = pull["number"]
            data.update({
                f"{PREFIX}/pulls/{n}": pull, f"{PREFIX}/pulls/{n}/files?per_page=100": self.files,
                f"{PREFIX}/issues/{n}": {"number": n, "user": pull["user"]},
                f"{PREFIX}/issues/{n}/comments?per_page=100": [],
                f"{PREFIX}/pulls/{n}/reviews?per_page=100": [], f"{PREFIX}/pulls/{n}/comments?per_page=100": [],
            })
        data.update(self.receipt_data)
        (self.root / "responses").write_text(json.dumps(data))
        log = self.root / "calls"
        log.write_text("")
        work = self.root / f"land-{self.serial}"
        self.cmd(ROOT / ".github/scripts/land-decide.sh", REPO, "586", work)
        self.assertEqual((PREFIX + "/issues/586") in log.read_text().splitlines(), legacy)
        result = json.loads((work / "record.json").read_text())["outcome"]
        self.assertEqual(result["kind"], "decided")
        self.assertEqual(result["decision"]["plan"]["kind"], "idle")
        self.assertFalse(next(p for p in result["snapshot"]["prs"] if p["pr"] == 7)["rest"])
        self.assertTrue(any(expected in line and "#7" in line for line in result["notes"]), result["notes"])
        log.write_text("")
        hook = self.cmd(ROOT / ".claude/hooks/pr-state.sh")
        self.assertEqual((PREFIX + "/issues/586") in log.read_text().splitlines(), legacy)
        line = next(line for line in hook.splitlines() if line.startswith("open #7 "))
        self.assertIn(f"merge-hold={expected}", line)
        self.assertNotIn("merge-ready #7", hook)

    def opening_and_review(self, record):
        api = FixtureGitHub(pr=7, ref="refs/heads/topic")
        api.current = self.pull
        api.opened["pull_request"] = self.pull
        api.statuses = {self.head: []}
        api.activity = [push(5, 2, "0" * 40, self.head, "branch_creation", api.ref)]
        event = publication(22, 40, self.head, "fail", pr=7)
        api.comments = [event["comment"]]
        if record:
            receipts = ReviewReceipts(REPO, REPO_ID, BOT_USER["id"], api.get)
            receipts.record(api.opened, event, api.post)
            self.assertEqual(len(api.writes), 1)
            api.comments = []
        self.env["LAND_RECEIPT_BOT_ID"] = str(BOT_USER["id"])
        self.receipt_data.update({
            "users/mitos-pr-updater[bot]": BOT_USER,
            f"{PREFIX}/activity?ref={api.ref}&direction=desc&per_page=100": api.activity,
            f"{PREFIX}/commits/{self.head}/statuses?per_page=100": api.statuses[self.head],
            f"{PREFIX}/issues/7/comments?per_page=100": api.comments,
        })
        return api.opened

    def install_opening(self, opening):
        name = "land-opening-7"
        data, artifact, run = capture_archive(name, "opening.json", "pull_request_target",
                                              {"event": opening}, ident=50, run=110, revision=self.base)
        (self.root / "opening.zip").write_bytes(data)
        self.receipt_data.update({
            f"{PREFIX}/actions/artifacts?name={name}&per_page=2": {"total_count": 1, "artifacts": [artifact]},
            f"{PREFIX}/actions/artifacts/50": artifact,
            f"{PREFIX}/actions/runs/110": run,
            f"{PREFIX}/actions/artifacts/50/zip": "opening.zip",
        })

    def test_deleted_fail_and_delayed_receipt_through_both_entry_points(self):
        for record, why in [(True, "adverse-fail-unresolved"), (False, "review-receipt-pending")]:
            with self.subTest(record=record):
                opening = self.opening_and_review(record)
                self.install_opening(opening)
                self.compare(why)
                self.assertIn(f"{PREFIX}/commits/{self.head}/statuses?per_page=100",
                              (self.root / "calls").read_text().splitlines())

    def test_ordinary_and_retry_hold_without_a_legacy_read(self):
        self.compare("review-history-unavailable")
        self.compare("review-history-unavailable")

    def test_incomplete_listing_holds_without_legacy_fallback(self):
        self.pull["changed_files"] = 2
        self.compare("review-route-unavailable")

    def test_protected_neighbor_does_not_supply_the_ordinary_decision(self):
        self.compare("review-history-unavailable", legacy=True, mixed=True)


if __name__ == "__main__":
    unittest.main()
