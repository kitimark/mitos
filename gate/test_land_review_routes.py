import copy
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import shlex
import subprocess
import sys
import tempfile
from threading import Barrier
import unittest
import zipfile
from unittest.mock import patch


sys.path.insert(0, str(Path(__file__).resolve().parent))
from land_capture import Runner, owner_capture, publication_capture
from review_receipts import ReviewReceipts
from test_land_capture import OWNER_APP, owner_event
from test_land_current_review import capture_archive
from test_opening_fixture import PRODUCER, WORKFLOW, producer_files
from test_ordinary_merge_fixture import SimulatedMerge
from test_review_receipts import (BOT_USER, REPO, REPO_ID, REPOSITORY, FixtureGitHub, at,
                                  publication, pull, push)

ROOT = Path(__file__).resolve().parents[1]
GATE = ROOT / ".lake/build/bin/mitos-gate"
PREFIX = f"repos/{REPO}"

GH = r"""#!/usr/bin/env python3
import json, sys
from pathlib import Path
from urllib.parse import unquote

args = sys.argv[1:]
root = Path(__file__).resolve().parents[1]
options = {"--hostname", "--include", "--method", "-H", "--paginate", "--slurp", "--jq"}
if (args[0] != "api" or any(arg.startswith("-") and arg not in options for arg in args) or
        any(args[i + 1:i + 2] != ["GET"] for i, arg in enumerate(args) if arg == "--method")):
    (root / "attempted-write").write_text("unexpected gh invocation")
    sys.exit(2)
route = unquote(next(a for a in args if a.startswith(("repos/", "users/")) or a == "rate_limit"))
if route.endswith("/stacks?per_page=100"):
    assert "X-GitHub-Api-Version: 2026-03-10" in args
with (root / "calls").open("a") as log:
    print(route, file=log)
if route == "rate_limit":
    print(1000)
    sys.exit(0)
switch = root / "switch-on"
if switch.exists() and [route, (root / "calls").read_text().splitlines().count(route)] == json.loads(switch.read_text()):
    (root / "final-reads").touch()
    if (root / "withhold-object").exists():
        oid = (root / "withhold-object").read_text()
        (root / "repo/.git/objects" / oid[:2] / oid[2:]).rename(root / oid)
    if (root / "changed-authority").exists():
        (root / "originals.json").write_bytes((root / "changed-authority").read_bytes())
source = "after-decision" if (root / "final-reads").exists() else "responses"
rows = json.loads((root / source).read_text())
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
    replacement = root / "second-main"
    if replacement.exists():
        print(replacement.read_text())
    else:
        print(value["commit"]["sha"])
elif "--slurp" in args and isinstance(value, dict) and "fixture_pages" in value:
    print(json.dumps(value["fixture_pages"]))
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
        self.registry = {}
        self.registry_path = self.root / "verified.json"
        self.registry_path.write_text("{}")
        reader_driver = ROOT / "gate/test_opening_fixture.py"
        python = self.bin / "python3"
        python.write_text('#!/bin/sh\ncase "$2" in */land_current_review.py)\n' +
                          '  shift\n  exec ' + shlex.join([sys.executable, "-IB", str(reader_driver),
                                                          str(self.registry_path)]) + ' "$@" ;;\n' +
                          'esac\nexec ' + shlex.quote(sys.executable) + ' "$@"\n')
        python.chmod(0o755)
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
        self.git("commit", "--allow-empty", "-qm", "Initial main")
        (self.repo / "gate").mkdir()
        for name in ("read-review-route.sh", "read-ordinary-ci.sh", "land_current_review.py",
                     "land_capture.py", "review_receipts.py", "opening_attestation.py"):
            shutil.copy(ROOT / "gate" / name, self.repo / "gate" / name)
        for path in (WORKFLOW, PRODUCER):
            (self.repo / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(ROOT / path, self.repo / path)
        self.git("add", "gate", WORKFLOW)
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

    def save_responses(self, pulls, mixed=False):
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
            head = pull["head"]["sha"]
            compare_route = f"{PREFIX}/compare/{self.base}...{head}"
            if self.immutable_files is not None:
                data[compare_route] = {"url": f"https://api.github.com/{compare_route}",
                                       "base_commit": {"sha": self.base}, "commits": [{"sha": head}],
                                       "files": self.immutable_files}
            detail = dict(pull, labels=[{"name": "spec-approved"}]) if mixed and n == 8 else pull
            data.update({
                f"{PREFIX}/pulls/{n}": detail, f"{PREFIX}/pulls/{n}/files?per_page=100": self.files,
                f"{PREFIX}/issues/{n}": {"number": n, "user": pull["user"]},
                f"{PREFIX}/issues/{n}/comments?per_page=100": [],
                f"{PREFIX}/pulls/{n}/reviews?per_page=100": [], f"{PREFIX}/pulls/{n}/comments?per_page=100": [],
            })
        data.update(self.receipt_data)
        (self.root / "responses").write_text(json.dumps(data))

    def compare(self, expected, legacy=False, mixed=False, wrong_hook_identity=False):
        self.serial += 1
        pulls = [self.pull]
        if mixed:
            pulls.append(dict(self.pull, number=8, user=dict(REPOSITORY["owner"]), labels=[]))
        self.save_responses(pulls, mixed)
        log = self.root / "calls"
        log.write_text("")
        if expected == "awaiting-replay":
            before = self.git("cat-file", "--batch-all-objects", "--batch-check")
            self.assertIn("merge-hold=awaiting-replay", self.cmd(ROOT / ".claude/hooks/pr-state.sh"))
            self.assertEqual(self.git("cat-file", "--batch-all-objects", "--batch-check"), before)
            self.assert_ledger_reads(log.read_text().splitlines(), False)
            log.write_text("")
        work = self.root / f"land-{self.serial}"
        outputs = self.root / f"outputs-{self.serial}"
        with patch.dict(self.env, {"GITHUB_OUTPUT": str(outputs)}):
            self.cmd(ROOT / ".github/scripts/land-decide.sh", REPO, "586", work)
        self.assert_ledger_reads(log.read_text().splitlines(), legacy)
        result = json.loads((work / "record.json").read_text())["outcome"]
        self.assertEqual(result["kind"], "decided")
        pin = result["decision"].get("ordinary")
        if pin is not None:
            self.assertEqual(dict(line.split("=", 1) for line in outputs.read_text().splitlines()),
                             {"answers": "[]", "plan": ""})
        if expected == "ordinary-ready":
            self.assertEqual(result["decision"]["plan"], {"kind": "merge", "pr": 7,
                                                         "head": self.head, "onto": self.base})
            self.assertEqual((pin["owner"], pin["review"]), (23, 22))
        elif expected == "awaiting-replay":
            plan = result["decision"]["plan"]
            self.assertEqual((plan["kind"], plan["pr"], plan["expect"], plan["onto"]),
                             ("push", 7, self.head, self.base))
            self.assertRegex(plan["replay"], r"^[a-f0-9]{40}$")
            self.assertEqual((pin["owner"], pin["review"]), (23, 22))
        else:
            self.assertEqual(result["decision"]["plan"]["kind"], "idle")
            if not any(row["pr"] == 7 for row in result["snapshot"].get("ordinary", [])):
                self.assertFalse(next(row for row in result["snapshot"]["prs"] if row["pr"] == 7)["rest"])
            snapshot_note = next(note for note in result["snapshot"]["notes"] if note["pr"] == 7)
            self.assertTrue(expected in snapshot_note["unmet"] or
                            any(expected in line and "#7" in line for line in result["notes"]), result)
        log.write_text("")
        (self.root / "final-reads").unlink(missing_ok=True)
        overrides = {"LAND_RECEIPT_BOT_ID": "12345", "LAND_OWNER_APP_ID": "987", "LAND_OWNER_APP_SLUG": "other"}
        with patch.dict(self.env, overrides if wrong_hook_identity else {}):
            hook = self.cmd(ROOT / ".claude/hooks/pr-state.sh")
        variable_reads = [s for s in log.read_text().splitlines() if "/actions/variables/" in s]
        names = ["LAND_RECEIPT_BOT_ID", "LAND_OWNER_APP_ID", "LAND_OWNER_APP_SLUG"]
        expected_reads = [] if expected == "review-route-unavailable" else [f"{PREFIX}/actions/variables/{n}" for n in names]
        self.assertCountEqual(variable_reads, expected_reads)
        self.assert_ledger_reads(log.read_text().splitlines(), legacy)
        line = next(line for line in hook.splitlines() if line.startswith("open #7 "))
        if expected == "ordinary-ready":
            self.assertIn("provenance=ordinary-ready", line)
            self.assertIn("queue-eligible #7, read-only candidate with no write handoff", hook)
            self.assertNotIn("merge-ready #7", hook)
            self.assertNotIn("gh api -X PUT", hook)
        else:
            self.assertIn(f"merge-hold={expected}", line)
            self.assertNotIn("merge-ready #7", hook)
            self.assertNotIn("queue-eligible #7", hook)
        return work

    def use_fixture_authority(self, originals):
        source = self.root / "originals.json"
        source.write_text(json.dumps(originals))
        reader = GATE.with_name("mitos-ordinary-test")
        driver = self.root / "fixture-gate"
        driver.write_text("#!/bin/sh\ncase \"$1\" in\nsnapshot|provenance) exec " +
                          shlex.quote(str(reader)) + " " + shlex.quote(str(source)) + ' "$@" ;;\nesac\nexec ' +
                          shlex.quote(str(GATE)) + ' "$@"\n')
        driver.chmod(0o755)
        self.env["MITOS_GATE"] = str(driver)
        trusted = self.tool / ".lake/build/bin/mitos-gate"
        trusted.unlink()
        trusted.symlink_to(driver)

    def review_source(self, opening_id=50, append=False):
        if not append:
            self.receipt_data.clear()
        number = self.pull["number"]
        api = FixtureGitHub(pr=number, ref="refs/heads/" + self.pull["head"]["ref"])
        api.current = self.pull
        api.opened["pull_request"] = self.pull
        self.install_capture(f"land-opening-{number}", "opening.json", "pull_request_target", {"event": api.opened}, opening_id)
        api.statuses = {self.head: []}
        api.activity = [push(5, 2, "0" * 40, self.head, "branch_creation", api.ref)]
        self.env["LAND_RECEIPT_BOT_ID"] = str(BOT_USER["id"])
        self.receipt_data.update({
            f"{PREFIX}/actions/variables/LAND_RECEIPT_BOT_ID": {"name": "LAND_RECEIPT_BOT_ID", "value": str(BOT_USER["id"])},
            "users/mitos-pr-updater[bot]": BOT_USER,
            f"{PREFIX}/activity?ref={api.ref}&direction=desc&per_page=100": api.activity,
            f"{PREFIX}/commits/{self.head}/statuses?per_page=100": api.statuses[self.head],
            f"{PREFIX}/issues/{number}/comments?per_page=100": api.comments,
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
                                              ident=ident, run=run_id, revision=self.base, registry=self.registry)
        self.registry_path.write_text(json.dumps(self.registry))
        if member == "opening.json":
            self.receipt_data.update({key.lstrip("/"): value for key, value in producer_files(REPO, self.base).items()})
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

    def test_historical_base_uses_the_current_comparison_through_both_entry_points(self):
        reported = self.git("rev-parse", f"{self.base}^")
        self.pull["base"]["sha"] = reported
        self.original_approval("/land")
        self.install_ci()
        comparison = f"{PREFIX}/compare/{self.base}...{self.head}"
        for source in ("REST", "local Git"):
            with self.subTest(source=source):
                if source == "local Git":
                    self.immutable_files = None
                work = self.compare("ordinary-ready")
                observed = json.loads((work / "reads/review-observed-7.json").read_text())
                self.assertEqual((observed["reported_base"], observed["base"], observed["head"]),
                                 (reported, self.base, self.head))
                self.assertEqual((work / "reads/review-compare-7.json").exists(), source == "REST")
                self.assertIn(comparison, (self.root / "calls").read_text().splitlines())

        self.files = [{"status": "added", "filename": "different.txt"}]
        self.compare("review-route-unavailable")
        self.files = [{"status": "added", "filename": "ordinary.txt"}]
        self.receipt_data[comparison] = {"url": f"https://api.github.com/{comparison}",
                                         "base_commit": {"sha": reported}, "commits": [{"sha": self.head}],
                                         "files": self.files}
        self.compare("review-route-unavailable")
        self.assertFalse((self.root / "attempted-write").exists())

    def test_ordinary_read_holds_when_the_routed_pull_or_main_moves(self):
        self.pull["base"]["sha"] = self.git("rev-parse", f"{self.base}^")
        self.original_approval("/land")
        self.install_ci()
        self.save_responses([self.pull])
        baseline = (self.root / "responses").read_text()
        for label, start, resource, key, replacement in (
            ("routed base", "/actions/artifacts?name=land-opening-7&per_page=2", "/pulls/7", "base", self.base),
            ("reported base", "/actions/artifacts?per_page=100", "/pulls/7", "base", self.base),
            ("head", "/actions/artifacts?per_page=100", "/pulls/7", "head", self.base),
            ("main", "/actions/artifacts?per_page=100", "/branches/main", "commit", self.head),
        ):
            with self.subTest(movement=label):
                later = json.loads(baseline)
                later[PREFIX + resource][key]["sha"] = replacement
                (self.root / "after-decision").write_text(json.dumps(later))
                (self.root / "switch-on").write_text(json.dumps([PREFIX + start, 1]))
                (self.root / "final-reads").unlink(missing_ok=True)
                self.compare("review-history-unavailable")
                outputs = dict(line.split("=", 1) for line in (self.root / f"outputs-{self.serial}").read_text().splitlines())
                self.assertEqual((outputs["plan"], outputs["answers"]), ("", "[]"))
                self.assertTrue((self.root / "final-reads").exists())
                self.assertFalse((self.root / "attempted-write").exists())

    def test_deleted_fail_and_delayed_receipt_through_both_entry_points(self):
        self.pull["base"]["sha"] = self.git("rev-parse", f"{self.base}^")
        for record, why in [(True, "adverse-fail-unresolved"), (False, "review-receipt-pending")]:
            with self.subTest(record=record):
                self.add_fail_review(record)
                self.compare(why, wrong_hook_identity=True)
                self.assertIn(f"{PREFIX}/commits/{self.head}/statuses?per_page=100",
                              (self.root / "calls").read_text().splitlines())

    def test_unverified_opening_holds_both_readers_with_an_idle_writer(self):
        self.original_approval("/land")
        self.install_ci()
        self.registry_path.write_text("{}")
        self.compare("review-history-unavailable")
        self.assertFalse((self.root / "attempted-write").exists())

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

    def capture_owner(self, api, receipts, body, *, comment_id=23, second=45, artifact_id=51, opening_id=50):
        event = owner_event(body=body, second=second)
        number = api.pr
        event["issue"] = {"number": number, "pull_request": {"url": f"https://api.github.com/{PREFIX}/pulls/{number}"}}
        event["comment"]["id"] = comment_id
        event["comment"]["issue_url"] = f"https://api.github.com/{PREFIX}/issues/{number}"
        api.comments.append(event["comment"])
        owner = REPOSITORY["owner"]
        runner = Runner(REPO, REPO_ID, (owner["login"], owner["id"]), artifact_id + 60, self.base)
        capture = owner_capture(receipts, runner, api.opened, opening_id, event, (OWNER_APP["slug"], OWNER_APP["id"]))
        self.install_capture(f"land-capture-{number}-{comment_id}", "capture.json", "issue_comment", capture, artifact_id)
        for name, value in [("LAND_OWNER_APP_ID", str(OWNER_APP["id"])), ("LAND_OWNER_APP_SLUG", OWNER_APP["slug"])]:
            self.env[name] = value
            self.receipt_data[f"{PREFIX}/actions/variables/{name}"] = {"name": name, "value": value}
        return event["comment"]

    def install_ci(self, run_id=701, job_id=702, tested_base=None):
        run = {"id": run_id, "run_attempt": 1, "path": ".github/workflows/ci.yml", "event": "pull_request",
               "status": "completed", "conclusion": "success", "head_sha": self.head,
               "head_repository": REPOSITORY, "repository": REPOSITORY,
               "pull_requests": [{"number": self.pull["number"], "head": {"sha": self.head},
                                  "base": {"ref": "main", "sha": tested_base or self.base}}]}
        job = {"name": "gate", "id": job_id, "run_id": run_id, "run_attempt": 1, "head_sha": self.head,
               "status": "completed", "conclusion": "success"}
        check = dict(job, app={"slug": "github-actions", "id": 990},
                     details_url=f"https://github.com/{REPO}/actions/runs/{run_id}/job/{job_id}")
        checks = {"total_count": 1, "check_runs": [check]}
        for query in ("filter=all&per_page=100", "check_name=gate&filter=all&per_page=100",
                      "check_name=gate&per_page=30"):
            self.receipt_data[f"{PREFIX}/commits/{self.head}/check-runs?{query}"] = checks
        self.receipt_data[f"{PREFIX}/actions/runs/{run_id}"] = run
        self.receipt_data[f"{PREFIX}/actions/runs/{run_id}/attempts/1/jobs?per_page=100"] = {
            "total_count": 1, "jobs": [job]}
        self.install_protection()
        return run

    def install_protection(self):
        listing = f"{PREFIX}/actions/workflows/land-protection.yml/runs?branch=main&exclude_pull_requests=true&per_page=30"
        runs = self.receipt_data.setdefault(listing, {"workflow_runs": []})["workflow_runs"]
        if any(run["head_sha"] == self.base for run in runs):
            return
        run_id = 704 + 10 * len(runs)
        artifact_id = run_id + 2
        filename = f"protection-{run_id}.zip"
        protection = {"enforce_admins": {"enabled": True}, "required_status_checks": {
            "strict": True, "contexts": ["gate"], "checks": [{"context": "gate", "app_id": 990}]}}
        protected_run = {"id": run_id, "run_attempt": 1, "path": ".github/workflows/land-protection.yml",
                         "event": "workflow_run", "head_branch": "main", "head_sha": self.base, "updated_at": at(4),
                         "head_repository": REPOSITORY, "repository": REPOSITORY,
                         "status": "completed", "conclusion": "success"}
        runs.insert(0, protected_run)
        with zipfile.ZipFile(self.root / filename, "w") as bundle:
            bundle.writestr("read.json", json.dumps({"v": 1, "repo": REPO, "ref": "refs/heads/main",
                                                     "run": run_id, "attempt": 1, "read": at(3), "protection": protection}))
        name = f"land-protection-{run_id}-1"
        self.receipt_data.update({
            f"{PREFIX}/branches/main/protection": protection,
            f"{PREFIX}/actions/runs/{run_id + 1}": {"run_started_at": at(2)},
            f"{PREFIX}/actions/runs/{run_id}/artifacts?name={name}&per_page=100":
                {"artifacts": [{"id": artifact_id, "name": name, "expired": False,
                                "size_in_bytes": (self.root / filename).stat().st_size, "workflow_run": {"id": run_id}}]},
            f"{PREFIX}/actions/artifacts/{artifact_id}/zip": filename,
        })
        self.env["GITHUB_RUN_ID"] = str(run_id + 1)
        self.env["LAND_DIGEST_SCRIPT"] = str(ROOT / ".github/scripts/land-digest.sh")

    def original_approval(self, body, *, review_id=22, second=40, opening_id=50, append=False):
        number = self.pull["number"]
        owner_id, owner_archive, review_archive = review_id + 1, opening_id + 1, opening_id + 2
        self.pull.update(body="Small change.\n\n_Generated by fixture_", mergeable=True,
                         mergeable_state="clean", rebaseable=True)
        api = self.review_source(opening_id, append)
        receipts = ReviewReceipts(REPO, REPO_ID, BOT_USER["id"], api.get)
        event = publication(review_id, second, self.head, "pass", pr=number)
        event["comment"]["performed_via_github_app"] = None
        api.comments.append(event["comment"])
        owner = REPOSITORY["owner"]
        runner = Runner(REPO, REPO_ID, (owner["login"], owner["id"]), review_archive + 60, self.base)
        if append:
            api.next_status_id = 1000 + review_id
        saved = publication_capture(receipts, runner, api.opened, opening_id, event, api.post)
        api.next_status_id = None
        self.install_capture(f"land-capture-{number}-{review_id}", "capture.json", "issue_comment", saved, review_archive)
        prefix = {"heads": [{"head": self.head, "statuses": copy.deepcopy(api.statuses[self.head])}],
                  "comments": copy.deepcopy(api.comments)}
        command = self.capture_owner(api, receipts, body, comment_id=owner_id, second=second + 5,
                                     artifact_id=owner_archive, opening_id=opening_id)
        def archive_digest(ident):
            return "sha256:" + hashlib.sha256((self.root / f"{ident}.zip").read_bytes()).hexdigest()
        digest = hashlib.sha256(event["comment"]["body"].encode()).hexdigest()
        diff = {"base": self.base, "head": self.head, "contributors": [301],
                "reviews": [{"review_id": review_id, "reviewer_id": 401, "head": self.head, "body_sha256": digest}]}
        originals = {
            "repo": REPO, "pr": number, "bot_id": BOT_USER["id"], "epoch": at(1), "cutover": at(1),
            "enrolled": at(11), "lineage": [], "lifecycle": [],
            "opening": {"repository_id": REPO_ID, "pull_id": self.pull["id"], "artifact_id": opening_id,
                        "digest": archive_digest(opening_id), "created_at": self.pull["created_at"], "head": self.head},
            "owner": {"id": owner_id, "created_at": command["created_at"], "body": command["body"],
                      "head_at_creation": self.head, "artifact_id": owner_archive, "digest": archive_digest(owner_archive)},
            "publications": [{"review_id": review_id, "artifact_id": review_archive, "digest": archive_digest(review_archive),
                              "status_id": api.statuses[self.head][0]["id"]}],
            "prefix": prefix, "at_creation": diff, "current": diff,
        }
        if append:
            first = json.loads((self.root / "originals.json").read_text())
            originals = {"repo": REPO, "epoch": at(1), "pulls": {str(first["pr"]): first, str(number): originals}}
        self.use_fixture_authority(originals)
        return api, receipts

    def preflight(self, decision, fresh, expect, *, merge_only=False, legacy=False):
        log = self.root / "calls"
        log.write_text("")
        mode = "--check-ordinary-merge" if merge_only else "--check-ordinary"
        output = self.root / "apply-output"
        result = subprocess.run([ROOT / ".github/scripts/land-apply.sh", mode, REPO, "586",
                                 decision / "decision.json", self.root / fresh],
                                cwd=self.repo, env=self.env | {"GITHUB_OUTPUT": str(output)}, capture_output=True,
                                text=True, timeout=60)
        self.assertEqual(result.returncode == 0, expect, result.stderr)
        self.assertFalse(output.exists())
        self.assertFalse((self.root / "attempted-write").exists())
        self.assert_ledger_reads(log.read_text().splitlines(), legacy)
        return result

    def test_bare_approval_rechecks_the_pinned_queue_and_is_cancelled_by_hold(self):
        api, receipts = self.original_approval("/land")
        self.install_ci()
        decided = self.compare("ordinary-ready")
        self.preflight(decided, "still-current", True)
        body = self.pull["body"]
        self.pull["body"] = "Fixture without a generation footer."
        self.compare("ordinary-controls-pending")
        self.pull["body"] = body
        second = self.root / "second-main"
        for label, value in (("main-moved", "a" * 40), ("main-unavailable", "")):
            second.write_text(value)
            self.preflight(decided, label, False)
        second.unlink()
        self.capture_owner(api, receipts, "/hold", comment_id=24, second=49, artifact_id=53)
        self.compare("owner-hold")
        self.preflight(decided, "owner-hold", False)

    def simulated_preflight(self, decided, directory, authority=None):
        if authority is None:
            selected = json.loads((decided / "decision.json").read_bytes())
            authority = SimulatedMerge(self.root / (directory + ".db"), selected)
        revision = authority.state().revision
        self.preflight(decided, directory, True, merge_only=True)
        terminal = self.root / directory / "final/decision-after.json"
        return authority, revision, json.loads(terminal.read_bytes())

    def assert_stale_offer_refused(self, authority, revision, offer, current):
        authority.observe(current)
        before = authority.state()
        self.assertFalse(authority.merge(revision, offer))
        self.assertFalse(authority.merge(before.revision, offer))
        self.assertEqual(authority.state(), before)
        self.assertIsNone(before.receipt)

    def test_simulated_merge_consumes_a_frozen_ordinary_candidate_once(self):
        self.original_approval("/land")
        self.install_ci()
        decided = self.compare("ordinary-ready")
        authority, revision, offer = self.simulated_preflight(decided, "preflight")

        for key, value in (("owner", 25), ("review", 21), ("binding", "e" * 64),
                           ("reviewedBase", self.head), ("reviewedHead", self.base)):
            with self.subTest(key=key):
                different = dict(offer, ordinary=dict(offer["ordinary"], **{key: value}))
                before = authority.state()
                self.assertFalse(authority.merge(revision, different))
                self.assertEqual(authority.state(), before)
        for different in (dict(offer, next=8), dict(offer, plan=dict(offer["plan"], pr=8)),
                          dict(offer, plan=dict(offer["plan"], onto=self.head)), dict(offer, ordinary=None)):
            before = authority.state()
            self.assertFalse(authority.merge(revision, different))
            self.assertEqual(authority.state(), before)

        start = Barrier(2)

        def attempt():
            start.wait(timeout=10)
            return authority.merge(revision, offer)

        with ThreadPoolExecutor(max_workers=2) as workers:
            attempts = [workers.submit(attempt) for _ in range(2)]
            self.assertCountEqual([job.result() for job in attempts], [True, False])
        committed = authority.state()
        self.assertEqual(committed.revision, revision + 1)
        self.assertIsNone(committed.candidate)
        self.assertEqual(json.loads(committed.receipt), offer["ordinary"])
        authority.observe(offer)
        self.assertFalse(authority.merge(revision, offer))
        self.assertFalse(authority.merge(committed.revision, offer))
        self.assertEqual(authority.state(), committed)

    def test_simulated_merge_refuses_changes_after_successful_preflight(self):
        api, receipts = self.original_approval("/land")
        run = self.install_ci()
        decided = self.compare("ordinary-ready")
        authority, revision, offer = self.simulated_preflight(decided, "before-change")

        def current(reason):
            work = self.compare(reason)
            return json.loads((work / "decision.json").read_bytes())

        def refuse(decision):
            self.assert_stale_offer_refused(authority, revision, offer, decision)

        run["conclusion"] = "failure"
        refuse(current("exact-head-ci-pending"))
        run["conclusion"] = "success"
        restored = current("ordinary-ready")
        authority.observe(restored)
        before = authority.state()
        self.assertEqual(restored["ordinary"], offer["ordinary"])
        self.assertFalse(authority.merge(revision, offer))
        self.assertEqual(authority.state(), before)
        responses = self.root / "responses"
        missing = json.loads(responses.read_bytes())
        del missing[PREFIX + "/branches/main/protection"]
        responses.write_text(json.dumps(missing))
        self.preflight(decided, "protection-unavailable", False, merge_only=True)
        refuse(None)
        self.capture_owner(api, receipts, "/hold", comment_id=24, second=49, artifact_id=53)
        refuse(current("owner-hold"))
        late = publication(25, 50, self.head, "fail", reviewer="another-reviewer", pr=7)
        api.comments.append(late["comment"])
        receipts.record(api.opened, late, api.post)
        api.comments.remove(late["comment"])
        refuse(current("adverse-fail-unresolved"))

    def push_at_second_49(self, api):
        api.activity[:0] = [push(7, 49, self.base, self.head, "force_push", api.ref),
                            push(6, 48, self.head, self.base, "force_push", api.ref)]
        api.statuses[self.base] = []
        self.receipt_data[f"{PREFIX}/commits/{self.base}/statuses?per_page=100"] = api.statuses[self.base]

    def test_deleted_hold_during_a_push_does_not_restore_an_earlier_approval(self):
        api, receipts = self.original_approval("/land")
        self.install_ci()
        decided = self.compare("ordinary-ready")
        self.push_at_second_49(api)
        hold = self.capture_owner(api, receipts, "/hold", comment_id=24, second=49, artifact_id=53)
        active = self.compare("owner-hold")
        observed = json.loads((active / "reads/review-observed-7.json").read_bytes())
        self.assertIsNone(observed["owner"]["head_at_creation"])
        self.assertIsNone(observed["owner"]["observed_prior_receipts"])
        api.comments.remove(hold)
        self.compare("adverse-hold-unresolved")
        self.preflight(decided, "deleted-hold", False, merge_only=True)
        self.assertFalse((self.root / "attempted-write").exists())

    def test_unresolved_later_land_retires_the_pinned_decision(self):
        api, receipts = self.original_approval("/land")
        self.install_ci()
        decided = self.compare("ordinary-ready")
        self.push_at_second_49(api)
        later = self.capture_owner(api, receipts, f"/land {self.head} 22", comment_id=24, second=49, artifact_id=53)
        visible = self.compare("review-history-unavailable")
        self.assertIsNone(json.loads((visible / "reads/review-observed-7.json").read_bytes())["owner"])
        api.comments.remove(later)
        self.compare("review-history-unavailable")
        self.preflight(decided, "superseded-approval", False, merge_only=True)

    def test_explicit_approval_needs_the_required_ci_run_for_this_head(self):
        api, receipts = self.original_approval(f"/land {self.head} 22")
        run = self.install_ci()
        decided = self.compare("ordinary-ready")
        with patch.dict(self.env, {"MITOS_GATE": str(GATE)}):
            self.preflight(decided, "normal-binary-holds", False, merge_only=True)
        run["path"] = ".github/workflows/record.yml"
        self.compare("exact-head-ci-pending")
        run.update(path=".github/workflows/ci.yml", conclusion="failure")
        self.compare("exact-head-ci-pending")
        self.preflight(decided, "failed-gate", False)
        run["conclusion"] = "success"
        checks = self.receipt_data[f"{PREFIX}/commits/{self.head}/check-runs?filter=all&per_page=100"]
        app = checks["check_runs"][0]["app"]
        app["id"] = 991
        self.compare("exact-head-ci-pending")
        app["id"] = 990
        late = publication(24, 49, self.head, "fail", reviewer="another-reviewer", pr=7)
        api.comments.append(late["comment"])
        receipts.record(api.opened, late, api.post)
        api.comments.remove(late["comment"])
        self.compare("adverse-fail-unresolved")
        self.preflight(decided, "late-adverse", False)

    def test_offline_gh_rejects_implicit_and_explicit_writes(self):
        for flags in (["-f", "test=value"], ["--field=test=value"], ["--method", "POST"], ["-XPUT"]):
            with self.subTest(flags=flags):
                run = subprocess.run(["gh", "api", PREFIX, *flags], cwd=self.repo, env=self.env)
                self.assertNotEqual(run.returncode, 0)
                self.assertTrue((self.root / "attempted-write").exists())
                (self.root / "attempted-write").unlink()

    def test_final_merge_rechecks_inputs_after_selecting_the_front(self):
        api, receipts = self.original_approval("/land")
        self.install_ci()
        decided = self.compare("ordinary-ready")
        original = (self.root / "responses").read_text()
        expected = json.loads(original)
        marker = self.root / "final-reads"

        late_read = (PREFIX + "/pulls?state=open&per_page=100", 3)
        policy_read = (PREFIX + "/branches/main/protection", 1)

        def final(label, rows, success=False, switch=late_read):
            with self.subTest(label=label):
                marker.unlink(missing_ok=True)
                (self.root / "switch-on").write_text(json.dumps(switch))
                (self.root / "after-decision").write_text(json.dumps(rows))
                self.preflight(decided, label, success, merge_only=True)
                self.assertTrue(marker.exists())

        final("unchanged", expected, True)
        calls = (self.root / "calls").read_text().splitlines()
        pull_read = (PREFIX + "/pulls/7", calls.count(PREFIX + "/pulls/7"))
        for label, route, alter in (
            ("new-required-app", "/branches/main/protection",
             lambda row: row["required_status_checks"]["checks"][0].update(app_id=991)),
            ("admins-off", "/branches/main/protection", lambda row: row["enforce_admins"].update(enabled=False)),
            ("check-pending", f"/commits/{self.head}/check-runs?check_name=gate&filter=all&per_page=100",
             lambda row: row["check_runs"][0].update(status="in_progress", conclusion=None)),
            ("wrong-tested-base", "/actions/runs/701",
             lambda row: row["pull_requests"][0]["base"].update(sha=self.head)),
            ("wrong-job-head", "/actions/runs/701/attempts/1/jobs?per_page=100",
             lambda row: row["jobs"][0].update(head_sha=self.base)),
            ("candidate-moved", "/pulls/7", lambda row: row["head"].update(sha=self.base)),
            ("protected-label", "/pulls/7", lambda row: row["labels"].append({"name": "spec-approved"})),
            ("queue-changed", "/pulls?state=open&per_page=100", lambda rows: rows.append(dict(self.pull, number=8))),
            ("main-moved-last", "/branches/main", lambda row: row["commit"].update(sha=self.head)),
        ):
            rows = copy.deepcopy(expected)
            alter(rows[PREFIX + route])
            switch = policy_read if route.endswith("/protection") else late_read
            if route == "/pulls/7":
                switch = pull_read
            final(label, rows, switch=switch)
        for label, route in (("protection-unread", "/branches/main/protection"),
                             ("jobs-unread", "/actions/runs/701/attempts/1/jobs?per_page=100"),
                             ("open-unread", "/pulls?state=open&per_page=100")):
            final(label, {key: value for key, value in expected.items() if key != PREFIX + route},
                  switch=policy_read if route.endswith("/protection") else late_read)

        missing_opener = dict(expected)
        del missing_opener[PREFIX + "/issues/7"]
        (self.root / "responses").write_text(json.dumps(missing_opener))
        final("first-scan-unread", expected, switch=policy_read)
        (self.root / "responses").write_text(original)
        final("second-scan-unread", missing_opener, switch=policy_read)

        late = publication(24, 49, self.head, "fail", reviewer="another-reviewer", pr=7)
        api.comments.append(late["comment"])
        receipts.record(api.opened, late, api.post)
        api.comments.remove(late["comment"])
        self.save_responses([self.pull])
        adverse = json.loads((self.root / "responses").read_text())
        (self.root / "responses").write_text(original)
        final("late-adverse", adverse)
        self.assertEqual(adverse[PREFIX + "/issues/7/comments?per_page=100"],
                         expected[PREFIX + "/issues/7/comments?per_page=100"])
        api.statuses[self.head][:] = expected[f"{PREFIX}/commits/{self.head}/statuses?per_page=100"]
        self.capture_owner(api, receipts, "/hold", comment_id=25, second=50, artifact_id=53)
        self.save_responses([self.pull])
        held = json.loads((self.root / "responses").read_text())
        (self.root / "responses").write_text(original)
        final("latest-hold", held)
        authority = self.root / "originals.json"
        original_authority = authority.read_text()
        changed = json.loads(original_authority)
        for when in ("at_creation", "current"):
            changed[when]["reviews"][0]["reviewer_id"] += 1
        replacement = self.root / "changed-authority"
        replacement.write_text(json.dumps(changed))
        final("binding-replaced", expected)
        observed = json.loads((self.root / "binding-replaced/final/decision-after.json").read_text())
        prior = json.loads((decided / "decision.json").read_text())
        self.assertEqual(observed["plan"], prior["plan"])
        self.assertNotEqual(observed["ordinary"]["binding"], prior["ordinary"]["binding"])
        authority.write_text(original_authority)
        replacement.write_text(json.dumps({"repo": REPO, "pulls": {}}))
        final("authority-withdrawn", expected)
        final_dir = self.root / "authority-withdrawn/final"
        final_snapshot = json.loads((final_dir / "snapshot-after.json").read_text())
        self.assertFalse(final_snapshot.get("ordinary"))
        self.assertIn("creation-history-unavailable", final_snapshot["notes"][0]["unmet"])

    def test_original_opening_and_work_lineage_gate_the_empty_queue(self):
        self.original_approval("/land")
        self.install_ci()
        source = self.root / "originals.json"
        facts = json.loads(source.read_text())
        birth = facts["opening"]["created_at"]
        source.write_text(json.dumps(dict(facts, epoch=birth, cutover=birth)))
        self.compare("creation-history-unavailable")
        source.write_text(json.dumps(dict(facts, lifecycle=[803])))
        self.compare("creation-history-unavailable")
        previous = dict(repo=REPO, pr=6, head=self.head)
        source.write_text(json.dumps(dict(facts, lineage=[previous])))
        self.compare("lineage-unresolved")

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
        hook = self.cmd(ROOT / ".claude/hooks/pr-state.sh")
        self.assertIn("merge-hold=owner-label-recheck-required", next(
            line for line in hook.splitlines() if line.startswith("open #8 ")))
        self.assertNotIn("merge-ready #8", hook)

    def test_final_merge_needs_git_observations_for_the_protected_neighbor(self):
        self.original_approval("/land")
        self.install_ci()
        self.git("checkout", "-qb", "protected", "main")
        (self.repo / "gate/contract.txt").write_text("Protected change.\n")
        self.git("add", "gate/contract.txt")
        self.git("commit", "-qm", "Protected change")
        tip = self.git("rev-parse", "HEAD")
        blob = self.git("rev-parse", "HEAD:gate/contract.txt")
        self.git("checkout", "-q", "main")
        neighbor = dict(self.pull, **pull(tip, pr=8, ref="refs/heads/protected"))
        neighbor["base"]["sha"] = self.base
        neighbor["user"] = REPOSITORY["owner"]
        files = [{"status": "added", "filename": "gate/contract.txt"}]
        author = {"head": tip, "provider": "claude", "actor": "builder", "actualModel": "claude-sonnet-5-5"}
        verdict = {"head": tip, "provider": "claude", "actor": "reviewer", "actualModel": "claude-opus-4-6",
                   "effort": "xhigh", "result": "pass", "order": 1,
                   "evidence": f"https://github.com/{REPO}/pull/8#issuecomment-1"}
        source = self.root / "protected-source.json"
        source.write_text(json.dumps({"version": 1, "repository": REPO, "pulls": [
            {"number": 8, "author": author, "verdicts": [verdict]}]}, sort_keys=True, separators=(",", ":")))
        self.save_responses([self.pull, neighbor])
        rows = json.loads((self.root / "responses").read_text())
        rows[PREFIX + "/issues/586"]["body"] = self.cmd(GATE, "provenance", "render", REPO, source)
        rows[PREFIX + "/issues/8"]["performed_via_github_app"] = {"id": 1, "slug": "claude"}
        rows[PREFIX + "/pulls/8/files?per_page=100"] = files
        rows[f"{PREFIX}/compare/{self.base}...{tip}"]["files"] = files
        rows[f"{PREFIX}/commits/{tip}/check-runs?filter=all&per_page=100"] = {"total_count": 0, "check_runs": []}
        ref = "refs/heads/protected"
        rows[f"{PREFIX}/activity?ref={ref}&direction=desc&per_page=100"] = [push(6, 2, "0" * 40, tip, "branch_creation", ref)]
        rows[PREFIX + "/issues/8/comments?per_page=100"] = [
            {"id": 30, "user": REPOSITORY["owner"], "performed_via_github_app": None,
             "created_at": at(50), "updated_at": at(50), "body": f"/land {tip}"}]
        (self.root / "responses").write_text(json.dumps(rows))
        before = self.root / "mixed-before"
        self.cmd(ROOT / ".github/scripts/land-decide.sh", "--read-only", REPO, "586", before)
        result = json.loads((before / "record.json").read_text())["outcome"]
        self.assertEqual((result["decision"]["next"], result["decision"]["plan"]["kind"]), (7, "merge"))
        protected = next(row for row in result["snapshot"]["prs"] if row["pr"] == 8)
        self.assertEqual((protected["paths"], protected["base"]["kind"]), (["gate/contract.txt"], "current"))
        self.assertTrue(protected["rest"])
        self.assertEqual(protected["words"][0]["kind"], "ownerLand")
        self.preflight(before, "mixed-readable", True, merge_only=True, legacy=True)
        later = (self.root / "responses").read_text()
        rows[PREFIX + "/issues/8/comments?per_page=100"][0].update(id=18, created_at=at(35), updated_at=at(35))
        (self.root / "responses").write_text(json.dumps(rows))
        earlier = self.root / "protected-first"
        self.cmd(ROOT / ".github/scripts/land-decide.sh", "--read-only", REPO, "586", earlier)
        self.assertEqual(json.loads((earlier / "decision.json").read_text())["next"], 8)

        for oid, missing in ((tip, "base or replay unavailable"), (blob, f"no content id for {tip}")):
            with self.subTest(missing=missing):
                obj = self.repo / ".git/objects" / oid[:2] / oid[2:]
                saved = self.root / oid
                obj.rename(saved)
                try:
                    folder = "mixed-missing-" + oid
                    self.preflight(before, folder, False, merge_only=True, legacy=True)
                    outcome = json.loads((self.root / folder / "record.json").read_text())["outcome"]
                    self.assertEqual((outcome["kind"], outcome["stage"]), ("refused", "snapshot"))
                    self.assertIn("snapshot: #8: " + missing, outcome["said"])
                finally:
                    saved.rename(obj)

        (self.root / "responses").write_text(later)
        (self.root / "after-decision").write_text(later)
        (self.root / "withhold-object").write_text(blob)
        obj = self.repo / ".git/objects" / blob[:2] / blob[2:]
        saved = self.root / blob
        for label, route, count in (("second-scan", "/branches/main/protection", 1),
                                    ("terminal", "/pulls?state=open&per_page=100", 3)):
            with self.subTest(stage=label):
                (self.root / "final-reads").unlink(missing_ok=True)
                (self.root / "switch-on").write_text(json.dumps([PREFIX + route, count]))
                try:
                    run = self.preflight(before, label, False, merge_only=True, legacy=True)
                    self.assertTrue(saved.is_file())
                    final = self.root / label / "final"
                    outcome = json.loads((final / "record.json").read_text())["outcome"]
                    reason = f"snapshot: #8: no content id for {tip}"
                    if label == "second-scan":
                        self.assertEqual((outcome["kind"], outcome["stage"]), ("refused", "snapshot"))
                        self.assertIn(reason, outcome["said"])
                    else:
                        self.assertEqual(outcome["decision"]["next"], 7)
                        self.assertIn(reason, run.stderr)
                        self.assertFalse((final / "decision-after.json").exists())
                finally:
                    if saved.exists():
                        saved.rename(obj)

    def test_updater_replay_retains_original_owner_binding_and_needs_new_head_ci(self):
        api, _ = self.original_approval("/land")
        self.install_ci()
        original = self.compare("ordinary-ready")
        selected = json.loads((original / "decision.json").read_text())
        pinned = selected["ordinary"]
        authority, revision, offer = self.simulated_preflight(original, "original-merge")
        reviewed_head, reviewed_base = self.head, self.base
        cancelled = self.install_ci(run_id=703, job_id=704)
        cancelled["conclusion"] = "cancelled"
        checks = self.receipt_data[f"{PREFIX}/commits/{reviewed_head}/check-runs?filter=all&per_page=100"]
        checks["check_runs"][0]["conclusion"] = "cancelled"
        self.receipt_data[f"{PREFIX}/actions/runs/703/attempts/1/jobs?per_page=100"]["jobs"][0]["conclusion"] = "cancelled"
        self.receipt_data[f"{PREFIX}/check-runs/704/annotations?per_page=100"] = [
            {"message": "The run was canceled by @example."}]

        (self.repo / "unrelated.txt").write_text("Main change outside the reviewed diff.\n")
        self.git("add", "unrelated.txt")
        self.git("commit", "-qm", "Advance main")
        self.base = self.git("rev-parse", "HEAD")
        (self.tool / ".lake/main-tool.built").write_text(self.base + "\n")
        self.assertEqual(self.pull["base"]["sha"], reviewed_base)
        self.install_protection()
        cancelled_work = self.compare("exact-head-ci-cancelled")
        cancelled_decision = json.loads((cancelled_work / "decision.json").read_text())
        self.assertEqual((cancelled_decision["next"], cancelled_decision["plan"]), (7, {"kind": "idle"}))
        self.assertEqual(cancelled_decision["ordinary"]["binding"], pinned["binding"])
        self.install_ci(run_id=707, job_id=708, tested_base=reviewed_base)
        waiting = self.compare("awaiting-replay")
        self.preflight(waiting, "merge-refuses-replay", False, merge_only=True)
        planned = json.loads((waiting / "decision.json").read_text())
        self.assertEqual(planned["ordinary"]["binding"], pinned["binding"])
        self.assertEqual((planned["ordinary"]["base"], planned["ordinary"]["head"]), (self.base, reviewed_head))
        self.assert_stale_offer_refused(authority, revision, offer, planned)
        self.git("checkout", "-q", "topic")
        updater = {"GIT_COMMITTER_NAME": "mitos-pr-updater",
                   "GIT_COMMITTER_EMAIL": "mitos-pr-updater@users.noreply.github.com"}
        with patch.dict(self.env, dict(updater, GIT_COMMITTER_DATE=self.git("show", "-s", "--format=%cI", "main"))):
            self.git("rebase", "-q", "main")

        def observe_push(second):
            before = self.head
            self.head = self.git("rev-parse", "topic")
            self.assertNotEqual(before, self.head)
            self.pull = copy.deepcopy(self.pull)
            self.pull["head"]["sha"], self.pull["base"]["sha"] = self.head, self.base
            api.current = self.pull
            activity = push(8 + second, second, before, self.head, "force_push", api.ref)
            api.activity.insert(0, dict(activity, actor=BOT_USER))
            self.receipt_data[f"{PREFIX}/commits/{self.head}/statuses?per_page=100"] = []
            self.git("checkout", "-q", "main")

        observe_push(50)
        self.assertEqual(planned["plan"]["replay"], self.head)
        self.assertEqual(self.git("rev-parse", "topic^"), self.base)
        self.assertEqual(self.git("diff", reviewed_base, reviewed_head, "--", "ordinary.txt"),
                         self.git("diff", self.base, self.head, "--", "ordinary.txt"))
        self.install_ci(run_id=710, job_id=711)
        latest = f"{PREFIX}/commits/{self.head}/check-runs?check_name=gate&filter=all&per_page=100"
        original_checks = latest.replace(self.head, reviewed_head)
        fresh_checks = self.receipt_data[latest]
        self.receipt_data[latest] = self.receipt_data[original_checks]
        self.compare("exact-head-ci-pending")
        self.receipt_data[latest] = fresh_checks
        current = self.compare("ordinary-ready")
        updated = json.loads((current / "decision.json").read_text())
        carried = updated["ordinary"]
        self.assertEqual((carried["base"], carried["head"]), (self.base, self.head))
        self.assertEqual((carried["reviewedBase"], carried["reviewedHead"]), (reviewed_base, reviewed_head))
        self.assertEqual((carried["owner"], carried["review"], carried["binding"]),
                         (pinned["owner"], pinned["review"], pinned["binding"]))
        self.assert_stale_offer_refused(authority, revision, offer, updated)
        authority, revision, offer = self.simulated_preflight(current, "carried-merge", authority)
        self.preflight(waiting, "old-replay-lease", False)

        self.git("checkout", "-q", "topic")
        (self.repo / "ordinary.txt").write_text("Different content.\n")
        self.git("add", "ordinary.txt")
        with patch.dict(self.env, updater):
            self.git("commit", "--amend", "--no-edit", "-q")
        observe_push(52)
        self.install_ci(run_id=720, job_id=721)
        changed = self.compare("owner-command-stale-head")
        self.assert_stale_offer_refused(authority, revision, offer, json.loads((changed / "decision.json").read_bytes()))

    def test_pending_ordinary_front_keeps_its_turn_and_terminal_ci_releases_the_next_pr(self):
        self.original_approval("/land", review_id=32, second=50)
        self.install_ci()
        following = self.pull
        self.git("checkout", "-qb", "earlier-owner-word", "main")
        (self.repo / "ordinary.txt").write_text("A separate ordinary change.\n")
        self.git("add", "ordinary.txt")
        self.git("commit", "-qm", "Separate change")
        self.head = self.git("rev-parse", "HEAD")
        self.git("checkout", "-q", "main")
        self.pull = dict(following, **pull(self.head, pr=8, ref="refs/heads/earlier-owner-word"))
        self.pull["base"]["sha"] = self.base
        self.original_approval("/land", review_id=22, second=40, opening_id=60, append=True)
        cancelled_by_owner = {"message": "The run was canceled by @example."}

        def check_turn(conclusion, gate, front, action, reason, *, attempt=1, workflow="ci",
                       run_conclusion=None, sibling=None, run_pr=None, annotation_pages=((cancelled_by_owner,),)):
            status = "in_progress" if conclusion is None else "completed"
            with self.subTest(conclusion=conclusion, attempt=attempt, workflow=workflow, run_conclusion=run_conclusion,
                              sibling=sibling, run_pr=run_pr, annotation_pages=annotation_pages):
                self.serial += 1
                run_id, job_id = 801 + self.serial * 10, 802 + self.serial * 10
                run = self.install_ci(run_id=run_id, job_id=job_id)
                run.update(path=f".github/workflows/{workflow}.yml", status=status, conclusion=run_conclusion or conclusion,
                           run_attempt=attempt)
                if run_pr is not None:
                    run["pull_requests"][0].update(run_pr)
                jobs_path = f"{PREFIX}/actions/runs/{run_id}/attempts"
                jobs = self.receipt_data.pop(f"{jobs_path}/1/jobs?per_page=100")
                self.receipt_data[f"{jobs_path}/{attempt}/jobs?per_page=100"] = jobs
                checks = self.receipt_data[f"{PREFIX}/commits/{self.head}/check-runs?filter=all&per_page=100"]
                for row in (jobs["jobs"][0], checks["check_runs"][0]):
                    row.update(status=status, conclusion=conclusion, run_attempt=attempt)
                if sibling is not None:
                    jobs["jobs"].append(dict(jobs["jobs"][0], id=job_id + 1, name="lint") | sibling)
                    jobs["total_count"] += 1
                annotations = f"{PREFIX}/check-runs/{job_id}/annotations?per_page=100"
                if annotation_pages is not None:
                    self.receipt_data[annotations] = {"fixture_pages": annotation_pages}
                self.save_responses([following, self.pull])
                log = self.root / "calls"
                log.write_text("")
                work = self.root / f"fifo-{self.serial}"
                outputs = self.root / f"fifo-outputs-{self.serial}"
                with patch.dict(self.env, {"GITHUB_OUTPUT": str(outputs)}):
                    self.cmd(ROOT / ".github/scripts/land-decide.sh", REPO, "586", work)
                self.assert_ledger_reads(log.read_text().splitlines(), False)
                outcome = json.loads((work / "record.json").read_text())["outcome"]
                snapshot, decision = outcome["snapshot"], outcome["decision"]
                self.assertEqual({(p["pr"], p["owner"], p["review"], p["head"]) for p in snapshot["ordinary"]},
                                 {(8, 23, 22, self.head), (7, 33, 32, following["head"]["sha"])})
                gates = {p["pr"]: p["gate"] for p in snapshot["prs"]}
                self.assertEqual((decision["next"], decision["ordinary"]["pr"], decision["plan"]["kind"], gates),
                                 (front, front, action, {8: gate, 7: "success"}))
                if action != "idle":
                    chosen_head = self.head if front == 8 else following["head"]["sha"]
                    self.assertEqual((decision["plan"]["pr"], decision["plan"]["head"]), (front, chosen_head))
                self.assertEqual(dict(line.split("=", 1) for line in outputs.read_text().splitlines()),
                                 {"answers": "[]", "plan": ""})
                log.write_text("")
                hook = self.cmd(ROOT / ".claude/hooks/pr-state.sh")
                self.assert_ledger_reads(log.read_text().splitlines(), False)
                self.assertIn("queue-eligible #7, read-only candidate", hook)
                front_line = next(line for line in hook.splitlines() if line.startswith("open #8 "))
                self.assertIn(("provenance=" if reason == "ordinary-ready" else "merge-hold=") + reason, front_line)
                self.assertNotIn("merge-ready #", hook)
                return work

        next_pr = check_turn("failure", "failure", 7, "merge", "exact-head-ci-failed")
        authority, revision, offer = self.simulated_preflight(next_pr, "front-ready")
        failure_rows = (self.root / "responses").read_text()
        pending = check_turn(None, "pending", 8, "idle", "exact-head-ci-pending")
        self.assert_stale_offer_refused(authority, revision, offer, json.loads((pending / "decision.json").read_bytes()))
        pending_front = (self.root / "responses").read_text()
        ready = check_turn("success", "success", 8, "merge", "ordinary-ready")
        self.assert_stale_offer_refused(authority, revision, offer, json.loads((ready / "decision.json").read_bytes()))
        (self.root / "responses").write_text(failure_rows)
        blob = self.git("rev-parse", f"{self.head}:ordinary.txt")
        obj = self.repo / ".git/objects" / blob[:2] / blob[2:]
        saved = self.root / blob
        obj.rename(saved)
        try:
            self.preflight(next_pr, "ordinary-object-missing", False, merge_only=True)
            outcome = json.loads((self.root / "ordinary-object-missing/record.json").read_text())["outcome"]
            self.assertEqual((outcome["kind"], outcome["stage"]), ("refused", "snapshot"))
            self.assertIn(f"snapshot: #8: no content id for {self.head}", outcome["said"])
        finally:
            saved.rename(obj)
        (self.root / "after-decision").write_text(pending_front)
        switch = self.root / "switch-on"
        switch.write_text(json.dumps([PREFIX + "/branches/main/protection", 1]))
        self.preflight(next_pr, "fifo-front-waiting-again", False, merge_only=True)
        final_record = self.root / "fifo-front-waiting-again/final/record.json"
        self.assertEqual(json.loads(final_record.read_text())["outcome"]["decision"]["next"], 8)
        self.assertFalse((final_record.parent / "open-after.json").exists())
        (self.root / "final-reads").unlink()
        baseline = json.loads((self.root / "responses").read_text())
        open_route = PREFIX + "/pulls?state=open&per_page=100"
        later_inventory = dict(baseline, **{open_route: [following]})
        (self.root / "after-decision").write_text(json.dumps(later_inventory))
        self.preflight(next_pr, "fifo-inventory-moved-between-scans", False, merge_only=True)
        final_record = self.root / "fifo-inventory-moved-between-scans/final/record.json"
        self.assertEqual(json.loads(final_record.read_text())["outcome"]["decision"]["next"], 7)
        (self.root / "final-reads").unlink()
        switch.unlink()
        previous_base = self.git("rev-parse", f"{self.base}^")
        comparison = f"/compare/{self.base}...{self.head}"
        for label, route, reason in (
            ("unread-history", "/actions/artifacts?name=land-opening-8&per_page=2", "review-history-unavailable"),
            ("stale-rest-base", "/pulls/8", "exact-head-ci-failed"),
            ("stale-comparison", comparison, "review-route-unavailable"),
            ("unread-opener", "/issues/8", None),
            ("invalid-reviews", "/pulls/8/reviews?per_page=100", None),
        ):
            with self.subTest(label=label):
                rows = copy.deepcopy(baseline)
                if label in ("stale-rest-base", "stale-comparison"):
                    rows[PREFIX + "/pulls/8"]["base"]["sha"] = previous_base
                    if label == "stale-comparison":
                        rows[PREFIX + route]["base_commit"]["sha"] = previous_base
                elif label == "invalid-reviews":
                    rows[PREFIX + route] = {"fixture_pages": [{"reviews": []}]}
                else:
                    del rows[PREFIX + route]
                (self.root / "responses").write_text(json.dumps(rows))
                self.preflight(next_pr, label, label == "stale-rest-base", merge_only=True)
                sample = json.loads((self.root / label / "record.json").read_text())["outcome"]
                self.assertEqual(sample["decision"]["next"], 7)
                if label == "stale-rest-base":
                    observed = self.root / label / "reads/review-compare-8.json"
                    self.assertEqual(json.loads(observed.read_text()), baseline[PREFIX + comparison])
                if reason:
                    note = next(row for row in sample["snapshot"]["notes"] if row["pr"] == 8)
                    self.assertIn(reason, note["unmet"])
        (self.root / "responses").write_text(json.dumps(baseline))
        check_turn("cancelled", "cancelled", 8, "rerun", "exact-head-ci-cancelled")
        check_turn("cancelled", "pending", 8, "idle", "exact-head-ci-pending", annotation_pages=None)
        check_turn("cancelled", "pending", 8, "idle", "exact-head-ci-pending", annotation_pages=[])
        check_turn("cancelled", "pending", 8, "idle", "exact-head-ci-pending", annotation_pages=[[{"message": None}]])
        check_turn("cancelled", "failure", 7, "merge", "exact-head-ci-failed", annotation_pages=[[]])
        check_turn("cancelled", "failure", 7, "merge", "exact-head-ci-failed",
                   annotation_pages=[[cancelled_by_owner], [{"message": "The job has exceeded the maximum execution time of 20m0s"}]])
        check_turn("cancelled", "failure", 7, "merge", "exact-head-ci-failed", attempt=3)
        check_turn("timed_out", "failure", 7, "merge", "exact-head-ci-failed")
        check_turn("skipped", "skipped", 8, "idle", "exact-head-ci-skipped")
        check_turn("failure", "pending", 8, "idle", "exact-head-ci-pending", workflow="record")
        failed = {"conclusion": "failure"}
        for gate in ("success", "skipped"):
            check_turn(gate, "failure", 7, "merge", "exact-head-ci-failed", run_conclusion="failure", sibling=failed)
        check_turn("skipped", "skipped", 8, "idle", "exact-head-ci-skipped", run_conclusion="failure")
        for invalid in ({"id": None}, {"id": 0}, {"run_id": 701}, {"run_attempt": 2},
                        {"head_sha": following["head"]["sha"]}, {"status": "in_progress", "conclusion": None}):
            check_turn("skipped", "pending", 8, "idle", "exact-head-ci-pending",
                       run_conclusion="failure", sibling=failed | invalid)
        for wrong_pr in ({"number": 7}, {"base": {"ref": "main", "sha": self.head}}):
            check_turn("skipped", "pending", 8, "idle", "exact-head-ci-pending",
                       run_conclusion="failure", sibling=failed, run_pr=wrong_pr)
        check_turn("failure", "pending", 8, "idle", "exact-head-ci-pending", run_conclusion="unknown")


if __name__ == "__main__":
    unittest.main()
