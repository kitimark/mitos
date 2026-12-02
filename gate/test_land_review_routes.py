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
from land_capture import Runner, owner_capture, publication_capture
from review_receipts import ReviewReceipts
from test_land_capture import OWNER_APP, owner_event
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
        self.files = [{"status": "added", "filename": "ordinary.txt"}]
        self.immutable_files = self.files.copy()
        self.serial = 0

    def cmd(self, *args):
        return subprocess.run(args, input="", capture_output=True, text=True, check=True,
                              cwd=self.repo, env=self.env, timeout=30).stdout

    def git(self, *args):
        return self.cmd("git", *args).strip()

    def assert_ledger_reads(self, calls, expected):
        ledger = PREFIX + "/issues/586"
        self.assertEqual(any(path == ledger or path.startswith((ledger + "/", ledger + "?"))
                             for path in calls), expected)

    def compare(self, expected, legacy=False, mixed=False, wrong_hook_identity=False):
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
        compare_route = f"{PREFIX}/compare/{self.base}...{self.head}"
        data[compare_route] = {"url": f"https://api.github.com/{compare_route}",
                               "base_commit": {"sha": self.base}, "commits": [{"sha": self.head}],
                               "files": self.immutable_files}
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
        self.assert_ledger_reads(log.read_text().splitlines(), legacy)
        result = json.loads((work / "record.json").read_text())["outcome"]
        self.assertEqual(result["kind"], "decided")
        self.assertEqual(result["decision"]["plan"]["kind"], "idle")
        self.assertFalse(next(p for p in result["snapshot"]["prs"] if p["pr"] == 7)["rest"])
        self.assertTrue(any(expected in line and "#7" in line for line in result["notes"]), result["notes"])
        log.write_text("")
        overrides = {"LAND_RECEIPT_BOT_ID": "12345", "LAND_OWNER_APP_ID": "987", "LAND_OWNER_APP_SLUG": "other"}
        with patch.dict(self.env, overrides if wrong_hook_identity else {}):
            hook = self.cmd(ROOT / ".claude/hooks/pr-state.sh")
        variable_reads = [s for s in log.read_text().splitlines() if "/actions/variables/" in s]
        names = ["LAND_RECEIPT_BOT_ID", "LAND_OWNER_APP_ID", "LAND_OWNER_APP_SLUG"]
        expected_reads = [] if expected == "review-route-unavailable" else [f"{PREFIX}/actions/variables/{n}" for n in names]
        self.assertCountEqual(variable_reads, expected_reads)
        self.assert_ledger_reads(log.read_text().splitlines(), legacy)
        line = next(line for line in hook.splitlines() if line.startswith("open #7 "))
        self.assertIn(f"merge-hold={expected}", line)
        self.assertNotIn("merge-ready #7", hook)

    def review_source(self):
        self.receipt_data.clear()
        api = FixtureGitHub(pr=7, ref="refs/heads/topic")
        api.current = self.pull
        api.opened["pull_request"] = self.pull
        self.install_capture("land-opening-7", "opening.json", "pull_request_target", {"event": api.opened}, 50)
        api.statuses = {self.head: []}
        api.activity = [push(5, 2, "0" * 40, self.head, "branch_creation", api.ref)]
        self.env["LAND_RECEIPT_BOT_ID"] = str(BOT_USER["id"])
        self.receipt_data.update({
            f"{PREFIX}/actions/variables/LAND_RECEIPT_BOT_ID": {"name": "LAND_RECEIPT_BOT_ID", "value": str(BOT_USER["id"])},
            "users/mitos-pr-updater[bot]": BOT_USER,
            f"{PREFIX}/activity?ref={api.ref}&direction=desc&per_page=100": api.activity,
            f"{PREFIX}/commits/{self.head}/statuses?per_page=100": api.statuses[self.head],
            f"{PREFIX}/issues/7/comments?per_page=100": api.comments,
        })
        return api

    def add_fail_review(self, record):
        api = self.review_source()
        event = publication(22, 40, self.head, "fail", pr=7)
        api.comments.append(event["comment"])
        if record:
            receipts = ReviewReceipts(REPO, REPO_ID, BOT_USER["id"], api.get)
            receipts.record(api.opened, event, api.post)
            self.assertEqual(len(api.writes), 1)
            api.comments.clear()

    def install_capture(self, name, member, trigger, saved, ident):
        run_id = ident + 60
        data, artifact, run = capture_archive(name, member, trigger, saved,
                                              ident=ident, run=run_id, revision=self.base)
        filename = f"{ident}.zip"
        (self.root / filename).write_bytes(data)
        listing = self.receipt_data.setdefault(f"{PREFIX}/actions/artifacts?per_page=100",
                                               {"total_count": 0, "artifacts": []})
        listing["artifacts"].insert(0, artifact)
        listing["total_count"] = len(listing["artifacts"])
        self.receipt_data.update({
            f"{PREFIX}/actions/artifacts?name={name}&per_page=2": {"total_count": 1, "artifacts": [artifact]},
            f"{PREFIX}/actions/artifacts/{ident}": artifact,
            f"{PREFIX}/actions/runs/{run_id}": run,
            f"{PREFIX}/actions/artifacts/{ident}/zip": filename,
        })

    def local_route(self, files, compare_files=None):
        head = self.git("rev-parse", "HEAD")
        detail = dict(self.pull, changed_files=len(files), head=dict(self.pull["head"], sha=head))
        before, pages, after, compare = [self.root / name for name in ("before", "pages", "after", "comparison")]
        for path, data in [(before, detail), (pages, [files]), (after, detail)]:
            path.write_text(json.dumps(data))
        if compare_files is not None:
            compare.write_text(json.dumps({
                "url": f"https://api.github.com/{PREFIX}/compare/{self.base}...{head}",
                "base_commit": {"sha": self.base}, "commits": [{"sha": head}], "files": compare_files,
            }))
        else:
            compare.unlink(missing_ok=True)
        return self.cmd(GATE, "review-route", REPO, "7", head, self.base, before, pages, after, compare).strip()

    def test_capped_comparison_needs_the_complete_local_diff(self):
        self.git("checkout", "-q", "topic")
        files = self.files.copy()
        for name in [f"ordinary-{i:03}.txt" for i in range(299)] + ["statements.lock"]:
            (self.repo / name).write_text("fixture\n")
            files.append({"filename": name, "status": "added"})
        self.git("add", ".")
        self.git("commit", "-qm", "Large change")
        first_page = files[:300]
        self.assertEqual(self.local_route(files, first_page), "protected")
        files[-1] = {"filename": "summary.txt", "status": "added"}
        self.assertEqual(self.local_route(files, first_page), "unavailable")

    def test_local_comparison_preserves_both_rename_paths_and_filename_bytes(self):
        self.git("checkout", "-q", "topic")
        old, new = "gate/land_capture.py", "notes\nétude.py"
        self.git("mv", old, new)
        self.git("commit", "-qm", "Move file")
        move = {"filename": new, "previous_filename": old, "status": "renamed"}
        self.assertEqual(self.local_route(self.files + [move]), "protected")
        self.assertEqual(self.local_route(self.files + [dict(move, previous_filename="old.py")]), "unavailable")

    def test_deleted_fail_and_delayed_receipt_through_both_entry_points(self):
        for record, why in [(True, "adverse-fail-unresolved"), (False, "review-receipt-pending")]:
            with self.subTest(record=record):
                self.add_fail_review(record)
                self.compare(why, wrong_hook_identity=True)
                self.assertIn(f"{PREFIX}/commits/{self.head}/statuses?per_page=100",
                              (self.root / "calls").read_text().splitlines())

    def test_publication_archive_retains_adverse_review_before_any_owner_command(self):
        for result in ("fail", "hold"):
            with self.subTest(result=result):
                api = self.review_source()
                receipts = ReviewReceipts(REPO, REPO_ID, BOT_USER["id"], api.get)
                event = publication(22, 40, self.head, result, pr=7)
                api.comments.append(event["comment"])
                owner = REPOSITORY["owner"]
                runner = Runner(REPO, REPO_ID, (owner["login"], owner["id"]), 111, self.base)
                saved = publication_capture(receipts, runner, api.opened, 50, event, api.post)
                self.assertEqual(len(api.writes), 1)
                self.install_capture("land-capture-7-22", "capture.json", "issue_comment", saved, 51)
                api.comments.clear()
                api.statuses[self.head].clear()
                self.compare(f"adverse-{result}-unresolved")

    def capture_owner(self, api, receipts, body, *, comment_id=23, second=45, artifact_id=51):
        event = owner_event(body=body, second=second)
        event["issue"] = {"number": 7, "pull_request": {"url": f"https://api.github.com/{PREFIX}/pulls/7"}}
        event["comment"]["id"] = comment_id
        event["comment"]["issue_url"] = f"https://api.github.com/{PREFIX}/issues/7"
        api.comments.append(event["comment"])
        owner = REPOSITORY["owner"]
        runner = Runner(REPO, REPO_ID, (owner["login"], owner["id"]), artifact_id + 60, self.base)
        capture = owner_capture(receipts, runner, api.opened, 50, event, (OWNER_APP["slug"], OWNER_APP["id"]))
        self.install_capture(f"land-capture-7-{comment_id}", "capture.json", "issue_comment", capture, artifact_id)
        for name, value in [("LAND_OWNER_APP_ID", str(OWNER_APP["id"])), ("LAND_OWNER_APP_SLUG", OWNER_APP["slug"])]:
            self.env[name] = value
            self.receipt_data[f"{PREFIX}/actions/variables/{name}"] = {"name": name, "value": value}
        return event["comment"]

    def test_owner_identity_comes_from_the_repository_variables(self):
        api = self.review_source()
        receipts = ReviewReceipts(REPO, REPO_ID, BOT_USER["id"], api.get)
        self.capture_owner(api, receipts, f"/land {self.head} 22")
        self.compare("creation-history-unavailable", wrong_hook_identity=True)

    def test_delayed_earlier_hold_survives_a_later_pass_and_owner_command(self):
        api = self.review_source()
        receipts = ReviewReceipts(REPO, REPO_ID, BOT_USER["id"], api.get)
        earlier = publication(21, 30, self.head, "hold", reviewer="second-reviewer", pr=7)
        later = publication(22, 40, self.head, "pass", pr=7)
        api.comments.append(later["comment"])
        receipts.record(api.opened, later, api.post)
        self.capture_owner(api, receipts, "/land")
        self.compare("creation-history-unavailable")

        api.comments.insert(0, earlier["comment"])
        self.compare("review-receipt-pending")
        checked = receipts.record(api.opened, earlier, api.post)
        self.assertEqual([(r["order"], r["head"], r["result"]) for r in checked["reviews"]],
                         [(21, self.head, "hold"), (22, self.head, "pass")])
        api.comments.remove(earlier["comment"])
        self.compare("adverse-hold-unresolved")

        self.receipt_data[f"{PREFIX}/actions/artifacts/50"]["expired"] = True
        self.compare("review-history-unavailable")

    def test_captured_fail_remains_when_the_current_response_loses_its_receipt(self):
        api = self.review_source()
        receipts = ReviewReceipts(REPO, REPO_ID, BOT_USER["id"], api.get)
        failed = publication(21, 30, self.head, "fail", reviewer="earlier-reviewer", pr=7)
        passed = publication(22, 40, self.head, "pass", pr=7)
        for event in (failed, passed):
            api.comments.append(event["comment"])
            receipts.record(api.opened, event, api.post)
        self.capture_owner(api, receipts, f"/land {self.head} 22")
        api.comments.remove(failed["comment"])
        failed_url = f"https://github.com/{REPO}/pull/7#issuecomment-21"
        statuses = api.statuses[self.head]
        statuses.remove(next(row for row in statuses if row["target_url"] == failed_url))
        self.compare("adverse-fail-unresolved")

    def legacy_adverse_status(self, result):
        actor = "fixture-reviewer"
        description = {"a": actor, "e": "low", "m": "claude-opus-4-6", "r": result}
        row = {"context": f"mitos/verdict/claude/{actor}", "state": {"fail": "failure", "hold": "error"}[result],
               "description": json.dumps(description, sort_keys=True, separators=(",", ":")),
               "target_url": f"https://github.com/{REPO}/pull/7#issuecomment-21"}
        path = self.root / "legacy-write.json"
        path.write_text(json.dumps(dict(row, sha=self.head)))
        self.assertEqual(self.cmd(GATE, "record", "check-write", REPO, "7", "21", path).strip(), "true")
        return dict(row, id=101, creator=BOT_USER, url=f"https://api.github.com/{PREFIX}/statuses/{self.head}")

    def test_legacy_adverse_receipt_keeps_its_pr_and_witness_identity(self):
        api = self.review_source()
        for result in ("fail", "hold"):
            with self.subTest(result=result):
                api.statuses[self.head][:] = [self.legacy_adverse_status(result)]
                self.compare(f"adverse-{result}-unresolved")
        row = self.legacy_adverse_status("fail")
        wrong_bot = dict(row, creator=dict(BOT_USER, id=BOT_USER["id"] + 1))
        other_pr = dict(row, id=102, target_url=f"https://github.com/{REPO}/pull/8#issuecomment-24")
        api.statuses[self.head][:] = [other_pr, wrong_bot]
        self.compare("owner-capture-unavailable")

    def test_earlier_owner_archive_retains_a_missing_legacy_fail_after_another_command(self):
        api = self.review_source()
        receipts = ReviewReceipts(REPO, REPO_ID, BOT_USER["id"], api.get)
        failed = self.legacy_adverse_status("fail")
        api.statuses[self.head].append(failed)
        passed = publication(22, 40, self.head, "pass", pr=7)
        api.comments.append(passed["comment"])
        receipts.record(api.opened, passed, api.post)
        earlier_owner = self.capture_owner(api, receipts, f"/land {self.head} 22")
        api.statuses[self.head].remove(failed)
        self.capture_owner(api, receipts, "/land", comment_id=24, second=49, artifact_id=52)
        self.compare("adverse-fail-unresolved")
        api.comments.remove(earlier_owner)
        self.compare("adverse-fail-unresolved")
        self.receipt_data[f"{PREFIX}/actions/artifacts/51"]["expired"] = True
        self.compare("review-history-unavailable")

    def test_ordinary_and_retry_hold_without_a_legacy_read(self):
        self.compare("review-history-unavailable")
        self.compare("review-history-unavailable")

    def test_incomplete_listing_holds_without_legacy_fallback(self):
        self.pull["changed_files"] = 2
        self.compare("review-route-unavailable")

    def test_same_count_stale_paths_hold_without_legacy_fallback(self):
        self.files = [{"status": "added", "filename": "gate/kept.txt"}]
        self.compare("review-route-unavailable")

    def test_protected_neighbor_does_not_supply_the_ordinary_decision(self):
        self.compare("review-history-unavailable", legacy=True, mixed=True)


if __name__ == "__main__":
    unittest.main()
