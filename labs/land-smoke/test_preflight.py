import contextlib
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from datetime import datetime, timedelta, timezone
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import preflight as smoke


def date(value):
    return value.strftime("%Y-%m-%dT%H:%M:%SZ")


def run_cli(*args):
    output = io.StringIO()
    with patch.object(sys, "argv", ["preflight.py", *args]), contextlib.redirect_stdout(output):
        smoke.main()
    return json.loads(output.getvalue())


class Github:
    def __init__(self, pins):
        self.pins = pins
        self.calls = []
        self.command_reads = 0
        self.repo = {"id": smoke.REPO_ID, "full_name": smoke.REPO, "owner": {"id": smoke.OWNER_ID, "type": "User"},
                     "default_branch": "main", "fork": False, "archived": False, "allow_rebase_merge": True,
                     "allow_squash_merge": False, "allow_merge_commit": False}
        self.rule = {"type": "required_status_checks", "ruleset_id": 42,
                     "parameters": {"strict_required_status_checks_policy": True, "required_status_checks": [smoke.GATE]}}
        self.detail = {"id": 42, "source": smoke.REPO, "source_type": "Repository", "enforcement": "active", "bypass_actors": []}
        sides = {"head": {"repo": self.repo, "ref": smoke.TOPIC, "sha": pins.head},
                 "base": {"repo": self.repo, "ref": "main", "sha": pins.base}}
        self.pr = {"number": pins.pr, "state": "open", "draft": False, **sides}
        self.job_url = f"https://github.com/{smoke.REPO}/actions/runs/51/job/52"
        self.check = {"name": "gate", "id": 52, "app": {"id": 15368}, "head_sha": pins.head, "check_suite": {"id": 53},
                      "status": "completed", "conclusion": "success", "details_url": self.job_url}
        self.checks = [self.check]
        self.run = {"id": 51, "run_attempt": 2, "event": "pull_request", "path": ".github/workflows/ci.yml",
                    "repository": self.repo, "head_repository": self.repo, "head_sha": pins.head, "head_branch": smoke.TOPIC,
                    "check_suite_id": 53, "pull_requests": [dict(number=pins.pr, **sides)],
                    "status": "completed", "conclusion": "success"}
        self.job = {"name": "gate", "id": 52, "run_id": 51, "run_attempt": 2, "status": "completed",
                    "conclusion": "success", "head_sha": pins.head}
        self.main = pins.base
        self.topic = pins.head
        self.rows = lambda fresh: [self.comment(fresh, "/land")]

    def comment(self, created, body, ident=77):
        return {"id": ident, "issue_url": f"https://api.github.com/repos/{smoke.REPO}/issues/{self.pins.pr}",
                "html_url": f"https://github.com/{smoke.REPO}/pull/{self.pins.pr}#issuecomment-{ident}",
                "user": {"id": smoke.OWNER_ID, "type": "User", "login": "kitimark"}, "body": body,
                "created_at": date(created), "updated_at": date(created), "performed_via_github_app": None}

    def read(self, route):
        self.calls.append(route)
        now = datetime.now(timezone.utc)
        if route == "":
            result = self.repo
        elif route == "rules/branches/main":
            result = [self.rule]
        elif route == "rulesets/42":
            result = self.detail
        elif route == "rules/branches/land-smoke%2Fpositive-once":
            result = []
        elif route == "pulls?state=open&base=main&head=kitimark:land-smoke%2Fpositive-once&per_page=2":
            result = [self.pr]
        elif route in ("git/ref/heads/main", f"git/ref/heads/{smoke.TOPIC}"):
            ref = route.removeprefix("git/ref/")
            sha = self.main if ref == "heads/main" else self.topic
            result = {"ref": f"refs/{ref}", "object": {"sha": sha, "type": "commit",
                      "url": f"https://api.github.com/repos/{smoke.REPO}/git/commits/{sha}"}}
        elif route.startswith(f"issues/{self.pins.pr}/comments?since=") and route.endswith("&per_page=100"):
            self.command_reads += 1
            fence = smoke.utc(route.split("=")[1].split("&")[0])
            now = fence + timedelta(seconds=2)
            result = self.rows(fence + timedelta(seconds=1))
        elif route == f"commits/{self.pins.head}/check-runs?check_name=gate&filter=latest&per_page=2":
            result = {"total_count": len(self.checks), "check_runs": self.checks}
        elif route == f"actions/workflows/ci.yml/runs?event=pull_request&head_sha={self.pins.head}&per_page=1":
            result = {"workflow_runs": [self.run]}
        elif route == "actions/runs/51/attempts/2/jobs?per_page=100":
            result = {"total_count": 1, "jobs": [self.job]}
        else:
            raise AssertionError(f"unexpected GitHub route {route}")
        return result, now


class ArmTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name, "source")
        smoke.git("init", "--quiet", "--template=", "-b", "main", self.repo)
        for path in ("labs/land-smoke/preflight.py", "gate/land_local_git.py"):
            dest = self.repo / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(smoke.ROOT / path, dest)
        self.base = self.commit("stage reviewed source")
        self.git("checkout", "-qb", smoke.TOPIC)
        self.marker = self.repo / smoke.MARKER
        self.marker.write_text(smoke.PAYLOAD)
        self.head = self.commit("add smoke data")
        self.pins = smoke.Pins(17, self.head, self.base)
        self.api = Github(self.pins)
        self.enterContext(patch.object(smoke, "read", self.api.read))
        self.enterContext(patch.object(smoke, "fetch", self.fetch_local_refs))
        self.enterContext(contextlib.redirect_stderr(io.StringIO()))

    def git(self, *args):
        return smoke.git("-C", self.repo, *args)

    def commit(self, title, *options):
        self.git("add", ".")
        self.git("commit", "-qm", title, *options)
        return self.git("rev-parse", "HEAD")

    def fetch_local_refs(self, directory):
        subprocess.run(["git", "--git-dir", directory, "fetch", "--quiet", "--no-tags", self.repo,
                        "refs/heads/main:refs/heads/main", f"refs/heads/{smoke.TOPIC}:refs/heads/{smoke.TOPIC}"],
                       check=True)

    def arm(self):
        return run_cli("arm", str(self.pins.pr), self.pins.head, self.pins.base)

    def test_arm_cli_reads_fresh_native_command_only_and_reports_checkout_gap(self):
        def rows(fresh):
            return [self.api.comment(fresh - timedelta(seconds=1), "/land", 12),
                    dict(self.api.comment(fresh - timedelta(minutes=1), "/hold", 15), updated_at=date(fresh)),
                    dict(self.api.comment(fresh, "/hold", 20), user={"id": 19}),
                    dict(self.api.comment(fresh, "/land", 21), performed_via_github_app={"id": 5}),
                    self.api.comment(fresh, "/land ", 22), self.api.comment(fresh, "/land")]
        self.api.rows = rows
        result = self.arm()
        self.assertEqual((result["pr"], result["base"], result["head"], result["command_id"]),
                         (17, self.base, self.head, 77))
        check = result["required_check_observation"]
        self.assertEqual((check["state"], check["candidate"], check["job"], check["run_attempt"]),
                         ("success", self.head, self.api.job_url, 2))
        self.assertIn("unverified", check["actual_checkout"])
        self.assertIs(result["write_enabled"], False)
        self.assertEqual(self.api.command_reads, 2)

    def test_withdrawal_or_disappearance_at_last_read(self):
        for final in ("hold", "deleted"):
            with self.subTest(final=final):
                self.api.command_reads = 0
                def rows(fresh):
                    if self.api.command_reads == 1:
                        return [self.api.comment(fresh, "/land")]
                    if final == "hold":
                        return [self.api.comment(fresh, "/land"), self.api.comment(fresh, "/hold", 91)]
                    return []
                self.api.rows = rows
                with self.assertRaises(SystemExit):
                    self.arm()

    def test_restart_does_not_consume_prior_command(self):
        self.api.rows = lambda fresh: [self.api.comment(fresh - timedelta(seconds=3), "/land")]
        with patch.object(smoke.time, "monotonic", side_effect=[0, 0, 601]), patch.object(smoke.time, "sleep"):
            with self.assertRaises(SystemExit):
                self.arm()
        self.assertEqual(self.api.command_reads, 1)

    def test_main_only_and_one_exact_topic_pr(self):
        for field, value in (("number", 804), ("draft", True), ("state", "closed"),
                             ("base", dict(self.api.pr["base"], ref="other")),
                             ("base", dict(self.api.pr["base"], sha=self.head)),
                             ("head", dict(self.api.pr["head"], repo={"id": 1, "full_name": "other/repo"}))):
            with self.subTest(field=field), patch.dict(self.api.pr, {field: value}), self.assertRaises(SystemExit):
                self.arm()
        for name, value in (("main", self.head), ("topic", self.base)):
            with self.subTest(ref=name), patch.object(self.api, name, value), self.assertRaises(SystemExit):
                self.arm()
        self.assertEqual(self.api.command_reads, 0)

    def test_main_move_after_ci_stops_read(self):
        def read_and_move(route):
            reply = self.api.read(route)
            if "/jobs?" in route:
                self.api.main = "c" * 40
            return reply
        with patch.object(smoke, "read", read_and_move), self.assertRaises(SystemExit):
            self.arm()
        self.assertEqual(self.api.command_reads, 1)

    def test_check_must_match_run_attempt_pr_base_and_candidate(self):
        for evidence, field, value in ((self.api.check, "head_sha", self.base), (self.api.check, "app", {"id": 1}),
                    (self.api.check, "check_suite", {"id": 900}), (self.api.run, "head_branch", "other"),
                    (self.api.run, "pull_requests", []), (self.api.job, "run_attempt", 1),
                    (self.api.job, "id", 91), (self.api.run["pull_requests"][0]["base"], "sha", self.head)):
            with self.subTest(field=field), patch.dict(evidence, {field: value}), self.assertRaises(smoke.Stop):
                smoke.gate(self.pins, self.head)
        for state in ("failure", "cancelled", "skipped"):
            with self.subTest(state=state), patch.dict(self.api.run, conclusion=state), self.assertRaises(SystemExit):
                self.arm()
        for state in ("failure", "skipped", None):
            status = "queued" if state is None else "completed"
            with patch.dict(self.api.check, conclusion=state, status=status), patch.dict(self.api.job, conclusion=state, status=status):
                self.assertNotEqual(smoke.gate(self.pins, self.head)["state"], "success")
        self.api.checks.clear()
        with self.assertRaises(SystemExit):
            self.arm()

    def test_unreadable_edited_duplicate_future_or_misrouted_command(self):
        fence = datetime.now(timezone.utc)
        for changes in ({"id": False}, {"user": {}}, {"user": {"id": True}}, {"performed_via_github_app": {}},
                        {"created_at": date(fence + timedelta(minutes=4))}, {"issue_url": "another PR"},
                        {"body": None}, {"updated_at": date(fence - timedelta(hours=1))}):
            self.api.rows = lambda fresh: [dict(self.api.comment(fresh, "/land"), **changes)]
            with self.subTest(changes=changes), self.assertRaises((smoke.Stop, KeyError)):
                smoke.commands(self.pins, fence)
        self.api.rows = lambda fresh: [self.api.comment(fresh, "/land", n) for n in (20, 21)]
        with self.assertRaises(smoke.Stop):
            smoke.commands(self.pins, fence)

    def test_real_rebase_on_updated_main_stays_local(self):
        self.git("checkout", "-q", "main")
        (self.repo / "base.txt").write_text("base moved\n")
        new_base = self.commit("advance main")
        candidate = smoke.replay(smoke.Pins(17, self.head, new_base))
        self.assertNotIn(candidate, (self.head, new_base))
        self.assertEqual(self.git("rev-parse", smoke.TOPIC), self.head)
        self.assertEqual(self.git("rev-parse", "main"), new_base)
        self.assertEqual(smoke.gate(self.pins, candidate)["state"], "local candidate has no hosted result")
        self.assertEqual(self.api.calls, [])

    def test_extra_file_mode_content_or_history_stops_before_command(self):
        for change in ("workflow", "symlink", "executable", "payload", "second commit"):
            with self.subTest(change=change):
                self.git("reset", "--hard", self.head)
                if change == "workflow":
                    extra = self.repo / ".github/workflows/extra.yml"
                    extra.parent.mkdir(parents=True)
                    extra.write_text("unused\n")
                elif change == "symlink":
                    self.marker.unlink()
                    self.marker.symlink_to("other")
                elif change == "executable":
                    self.marker.chmod(0o755)
                else:
                    self.marker.write_text("different bytes\n")
                altered = self.commit("alter fixture", *([] if change == "second commit" else ["--amend"]))
                with self.assertRaises(smoke.Stop):
                    smoke.replay(smoke.Pins(17, altered, self.base))
        self.assertEqual(self.api.command_reads, 0)

    def test_rules_refuse_changed_required_gate_and_bypass(self):
        for obj, change in ((self.api.repo, {"allow_merge_commit": True}), (self.api.repo, {"id": 2}),
                            (self.api.detail, {"bypass_actors": [{}]}), (self.api.detail, {"enforcement": "evaluate"}),
                            (self.api.rule["parameters"], {"strict_required_status_checks_policy": False}),
                            (self.api.rule["parameters"], {"required_status_checks": [{"context": "gate"}]})):
            with self.subTest(change=change), patch.dict(obj, change), self.assertRaises(SystemExit):
                run_cli("policy")


class TransportTests(unittest.TestCase):
    def test_get_requires_a_complete_successful_read(self):
        for code, status, link in ((0, 200, ""), (0, 200, 'Link: <next>; rel="next"\n'), (1, 403, "")):
            reply = subprocess.CompletedProcess([], code, stdout=f"HTTP/2.0 {status} OK\nDate: Sat, 05 Dec 2026 08:00:00 GMT\n{link}\n[]")
            with patch.object(subprocess, "run", return_value=reply) as call:
                if not code and not link:
                    self.assertEqual(smoke.read("rules/branches/main")[0], [])
                else:
                    with self.assertRaises(smoke.Stop):
                        smoke.read("rules/branches/main")
                args = call.call_args.args[0]
                self.assertEqual(args[:7], ["gh", "api", "--hostname", "github.com", "--method", "GET", "--include"])
                self.assertEqual(args[-1], "repos/kitimark/mitos/rules/branches/main")

    def test_fetch_has_only_two_fixed_public_refs_and_no_inherited_credentials(self):
        with patch.dict(os.environ, {"GH_TOKEN": "test-only"}), patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0)) as call:
            smoke.fetch(Path("temp.git"))
        args = call.call_args.args[0]
        self.assertEqual(args[-3:], ["https://github.com/kitimark/mitos.git", "refs/heads/main:refs/heads/main",
                                    f"refs/heads/{smoke.TOPIC}:refs/heads/{smoke.TOPIC}"])
        self.assertIn("fetch", args)
        self.assertNotIn("GH_TOKEN", call.call_args.kwargs["env"])


if __name__ == "__main__":
    unittest.main()
