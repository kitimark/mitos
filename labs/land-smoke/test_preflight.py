import contextlib
import io
import json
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
        check_url = f"https://api.github.com/repos/{smoke.REPO}/check-runs/83"
        self.check = {"url": check_url, "name": "gate", "id": 83, "app": {"id": 15368}, "head_sha": pins.head, "check_suite": {"id": 53},
                      "status": "completed", "conclusion": "success", "details_url": self.job_url}
        self.checks = {"check-runs/83": self.check}
        self.prs = [self.pr]
        self.rules = [self.rule]
        self.run = {"id": 51, "run_number": 9, "run_attempt": 2, "event": "pull_request", "path": ".github/workflows/ci.yml",
                    "repository": self.repo, "head_repository": self.repo, "head_sha": pins.head, "head_branch": smoke.TOPIC,
                    "check_suite_id": 53, "pull_requests": [dict(number=pins.pr, **sides)],
                    "status": "completed", "conclusion": "success"}
        self.runs = [self.run]
        self.job = {"name": "gate", "id": 52, "run_id": 51, "run_attempt": 2, "status": "completed",
                    "conclusion": "success", "head_sha": pins.head, "html_url": self.job_url, "check_run_url": check_url}
        self.jobs = [self.job]
        self.job_pages = {"actions/runs/51/attempts/2/jobs?per_page=100": self.jobs}
        self.main = pins.base
        self.topic = pins.head
        self.rows = lambda fresh: [self.comment(fresh, "/land")]

    def add_older_suite(self, conclusion):
        run = dict(self.run, id=48, run_number=8, run_attempt=5, check_suite_id=49, conclusion=conclusion)
        job_url = f"https://github.com/{smoke.REPO}/actions/runs/48/job/47"
        check_url = f"https://api.github.com/repos/{smoke.REPO}/check-runs/47"
        job = dict(self.job, id=47, run_id=48, run_attempt=5, html_url=job_url, check_run_url=check_url, conclusion=conclusion)
        self.runs.append(run)
        self.job_pages["actions/runs/48/attempts/5/jobs?per_page=100"] = [job]
        self.checks["check-runs/47"] = dict(self.check, id=47, url=check_url, check_suite={"id": 49},
                                            details_url=job_url, conclusion=conclusion)
        return run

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
            result = self.rules
        elif route == "rulesets/42":
            result = self.detail
        elif route == "rules/branches/land-smoke%2Fpositive-once":
            result = []
        elif route == "pulls?state=open&base=main&head=kitimark:land-smoke%2Fpositive-once&per_page=2":
            result = self.prs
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
            result = {"total_count": len(self.checks), "check_runs": list(self.checks.values())}
        elif route == f"actions/workflows/ci.yml/runs?event=pull_request&head_sha={self.pins.head}&per_page=100":
            result = {"total_count": len(self.runs), "workflow_runs": self.runs}
        elif route in self.job_pages:
            jobs = self.job_pages[route]
            result = {"total_count": len(jobs), "jobs": jobs}
        elif route.startswith("check-runs/"):
            result = self.checks[route]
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
        self.enterContext(patch.object(smoke, "ROOT", self.repo))
        self.enterContext(contextlib.redirect_stderr(io.StringIO()))

    def git(self, *args):
        return smoke.git("-C", self.repo, *args)

    def commit(self, title, *options):
        self.git("add", ".")
        self.git("commit", "-qm", title, *options)
        return self.git("rev-parse", "HEAD")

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
        with (patch.object(smoke.time, "monotonic", side_effect=[0, 0, 601]),
              patch.object(smoke.time, "sleep", side_effect=[None, AssertionError("poll after expiry")])):
            with self.assertRaises(SystemExit):
                self.arm()
        self.assertEqual(self.api.command_reads, 1)

    def test_main_only_and_one_exact_topic_pr(self):
        for field, value in (("number", 804), ("draft", True), ("state", "closed"),
                             ("base", dict(self.api.pr["base"], ref="other")),
                             ("base", dict(self.api.pr["base"], sha=self.head)),
                             ("head", dict(self.api.pr["head"], ref="other")),
                             ("head", dict(self.api.pr["head"], sha=self.base)),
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

    def test_missing_local_object_stops_before_command(self):
        with self.assertRaises(smoke.GitError):
            smoke.replay(smoke.Pins(17, "c" * 40, self.base))
        self.assertEqual(self.api.command_reads, 0)

    def test_arm_uses_newest_of_two_exact_head_runs_in_either_order(self):
        older = self.api.add_older_suite("failure")
        for runs in ([older, self.api.run], [self.api.run, older]):
            with self.subTest(order=[r["run_number"] for r in runs]), patch.object(self.api, "runs", runs):
                evidence = self.arm()["required_check_observation"]
                self.assertEqual((evidence["state"], evidence["job"], evidence["run_attempt"]),
                                 ("success", self.api.job_url, 2))
                for status, conclusion in (("in_progress", None), ("completed", "failure")):
                    with patch.dict(self.api.run, status=status, conclusion=conclusion), self.assertRaises(SystemExit):
                        self.arm()
                with patch.dict(self.api.check, check_suite={"id": older["check_suite_id"]}), self.assertRaises(SystemExit):
                    self.arm()

    def test_newer_non_green_run_blocks_an_otherwise_matching_older_green_job(self):
        self.api.add_older_suite("success")
        for status, conclusion in (("queued", None), ("completed", "failure")):
            with (patch.dict(self.api.run, status=status, conclusion=conclusion),
                  patch.dict(self.api.job, status=status, conclusion=conclusion),
                  patch.dict(self.api.check, status=status, conclusion=conclusion), self.assertRaises(SystemExit)):
                self.arm()
        self.api.jobs.clear()
        with self.assertRaises(SystemExit):
            self.arm()
        self.assertNotIn("check-runs/47", self.api.calls)
        self.assertNotIn("actions/runs/48/attempts/5/jobs?per_page=100", self.api.calls)

    def test_gate_job_can_only_reference_a_check_in_this_repository(self):
        for url in ("https://api.github.com/repos/elsewhere/repo/check-runs/83",
                    self.api.job["check_run_url"] + "?other", self.api.job["check_run_url"] + "/next"):
            self.api.calls.clear()
            with patch.dict(self.api.job, check_run_url=url), self.assertRaises(smoke.Stop):
                smoke.gate(self.pins, self.head)
            self.assertFalse(any(route.startswith("check-runs/") for route in self.api.calls))

    def test_wrong_check_from_same_head_is_refused(self):
        self.api.add_older_suite("success")
        old_url = self.api.checks["check-runs/47"]["url"]
        with patch.dict(self.api.job, check_run_url=old_url), self.assertRaises(smoke.Stop):
            smoke.gate(self.pins, self.head)
        self.assertIn("check-runs/47", self.api.calls)
        self.assertNotIn("check-runs/83", self.api.calls)

    def test_conflicting_row_for_the_selected_job_id_stops_before_check(self):
        self.api.jobs.append(dict(self.api.job, name="other", conclusion="failure"))
        with self.assertRaises(smoke.Stop):
            smoke.gate(self.pins, self.head)
        self.assertNotIn("check-runs/83", self.api.calls)

    def test_gate_job_inventory_must_be_complete_and_bounded(self):
        for total, rows in ((2, [self.api.job]), (True, [self.api.job]),
                            (101, [self.api.job] + [{"name": "other"}] * 100)):
            def read(route):
                data, observed = self.api.read(route)
                return ({"total_count": total, "jobs": rows} if "/jobs?" in route else data), observed
            with patch.object(smoke, "read", read), self.assertRaises(smoke.Stop):
                smoke.gate(self.pins, self.head)
        self.assertNotIn("check-runs/83", self.api.calls)

    def test_run_selection_requires_complete_unambiguous_numbering(self):
        for inventory in ({"total_count": 2, "workflow_runs": [self.api.run]},
                          {"total_count": 0, "workflow_runs": []},
                          {"total_count": 1, "workflow_runs": [dict(self.api.run, run_number=True)]},
                          {"total_count": 2, "workflow_runs": [self.api.run, dict(self.api.run, id=55)]},
                          {"total_count": 2, "workflow_runs": [self.api.run, dict(self.api.run, run_number=8,
                           run_attempt=3, status="in_progress", conclusion=None)]}):
            def read(route):
                result, observed = self.api.read(route)
                return (inventory if "/ci.yml/runs?" in route else result), observed
            with self.subTest(inventory=inventory), patch.object(smoke, "read", read), self.assertRaises(smoke.Stop):
                smoke.gate(self.pins, self.head)

    def test_check_must_match_run_attempt_pr_base_and_candidate(self):
        for evidence, field, value in ((self.api.check, "id", 47), (self.api.check, "url", "other"),
                    (self.api.check, "name", "other"), (self.api.check, "status", "queued"),
                    (self.api.job, "html_url", "other"), (self.api.check, "head_sha", self.base), (self.api.check, "app", {"id": 1}),
                    (self.api.check, "check_suite", {"id": 900}), (self.api.run, "head_branch", "other"),
                    (self.api.run, "path", ".github/workflows/other.yml"), (self.api.run, "event", "push"),
                    (self.api.run["pull_requests"][0], "number", 41), (self.api.job, "run_id", 11),
                    (self.api.job, "head_sha", self.base), (self.api.job, "conclusion", "failure"),
                    (self.api.check, "details_url", "other"), (self.api.run, "pull_requests", []), (self.api.job, "run_attempt", 1),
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
        with patch.dict(self.api.run, status="in_progress"):
            self.assertEqual(smoke.gate(self.pins, self.head)["state"], "pending")
        self.api.checks.clear()
        with self.assertRaises(SystemExit):
            self.arm()

    def test_unreadable_edited_duplicate_future_or_misrouted_command(self):
        fence = datetime.now(timezone.utc)
        for changes in ({"id": False}, {"user": {}}, {"user": {"id": True}},
                        {"user": {"id": smoke.OWNER_ID, "login": "other", "type": "User"}},
                        {"user": {"id": smoke.OWNER_ID, "login": "kitimark", "type": "Bot"}}, {"performed_via_github_app": {}},
                        {"created_at": date(fence + timedelta(minutes=4))}, {"issue_url": "another PR"},
                        {"body": None}, {"updated_at": date(fence - timedelta(hours=1))}):
            self.api.rows = lambda fresh: [dict(self.api.comment(fresh, "/land"), **changes)]
            with self.subTest(changes=changes), self.assertRaises((smoke.Stop, KeyError)):
                smoke.commands(self.pins, fence)
        self.api.rows = lambda fresh: [self.api.comment(fresh, "/land", n) for n in (20, 21)]
        with self.assertRaises(smoke.Stop):
            smoke.commands(self.pins, fence)

    def test_incomplete_read_and_nonunique_evidence(self):
        for collection, invoke in ((self.api.prs, lambda: smoke.current(self.pins)),
                                   (self.api.rules, smoke.policy), (self.api.jobs, lambda: smoke.gate(self.pins, self.head))):
            collection.append(collection[0])
            with self.assertRaises(smoke.Stop):
                invoke()
            collection.pop()
        del self.api.detail["bypass_actors"]
        with self.assertRaisesRegex(smoke.Stop, "hidden"):
            smoke.policy()

    def test_future_and_duplicate_comment_ids(self):
        fence = datetime.now(timezone.utc)
        cases = [lambda fresh: [self.api.comment(fresh + timedelta(seconds=90), "/land")],
                 lambda fresh: [self.api.comment(fresh, "/land"), self.api.comment(fresh, "text")],
                 lambda fresh: [self.api.comment(fresh, "/land", 0)]]
        for rows in cases:
            with patch.object(self.api, "rows", rows), self.assertRaises(smoke.Stop):
                smoke.commands(self.pins, fence)

    def test_withdrawal_stops_even_if_land_visible(self):
        self.api.rows = lambda fresh: [self.api.comment(fresh, "/hold", 75), self.api.comment(fresh, "/land")]
        with self.assertRaises(SystemExit):
            self.arm()
        self.assertFalse(any("ci.yml/runs?" in path or "check-runs/" in path for path in self.api.calls))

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

    def test_two_commits_with_valid_final_tree(self):
        self.git("reset", "--hard", self.base)
        self.marker.write_text("intermediate\n")
        self.commit("first change")
        self.marker.write_text(smoke.PAYLOAD)
        head = self.commit("final allowed contents")
        with self.assertRaisesRegex(smoke.Stop, "one linear"), patch.object(smoke.LocalGit, "rebase", side_effect=AssertionError):
            smoke.replay(smoke.Pins(17, head, self.base))

    def test_marker_already_present_or_tool_drift(self):
        self.marker.write_text("existing\n")
        base = self.commit("existing marker")
        self.marker.write_text(smoke.PAYLOAD)
        head = self.commit("overwrite existing marker")
        with self.assertRaisesRegex(smoke.Stop, "already exists"):
            smoke.replay(smoke.Pins(17, head, base))
        (self.repo / "gate/land_local_git.py").write_text("different tool version\n")
        with self.assertRaisesRegex(smoke.Stop, "reviewed preflight"):
            smoke.replay(self.pins)

    def test_replayed_tree_is_revalidated_even_with_right_parent(self):
        (self.repo / "extra.txt").write_text("unapproved\n")
        wrong = self.commit("extra data", "--amend")
        with patch.object(smoke.LocalGit, "rebase", return_value=wrong), self.assertRaisesRegex(smoke.Stop, "unapproved"):
            smoke.replay(self.pins)

    def test_invalid_pins_and_unreadable_collections(self):
        for pins in (smoke.Pins(0, self.head, self.base), smoke.Pins(17, self.head, "short"),
                     smoke.Pins(17, "0" * 40, self.base)):
            with self.assertRaisesRegex(smoke.Stop, "invalid pins"):
                smoke.current(pins)
        self.assertEqual(self.api.calls, [])
        def malformed_source(path):
            return {} if path.startswith("rules/branches/land-smoke") else self.api.read(path)[0]
        with patch.object(smoke, "get", malformed_source), self.assertRaisesRegex(smoke.Stop, "source rules"):
            smoke.policy()
        with patch.object(self.api, "rows", return_value={}), self.assertRaisesRegex(smoke.Stop, "comment observation"):
            smoke.commands(self.pins, datetime.now(timezone.utc))

    def test_ambiguous_merge_base_stops_before_replay(self):
        real_git = smoke.git
        def ambiguous(*args, **kwargs):
            if "merge-base" in args:
                return self.base + "\n" + self.head
            return real_git(*args, **kwargs)
        with patch.object(smoke, "git", ambiguous), self.assertRaisesRegex(smoke.Stop, "ambiguous merge base"):
            smoke.replay(self.pins)

    def test_regressed_final_server_time_and_expiry_after_ci(self):
        def regressed(route):
            data, observed = self.api.read(route)
            if "/comments?" in route and self.api.command_reads == 2:
                observed -= timedelta(seconds=1)
            return data, observed
        with patch.object(smoke, "read", regressed), self.assertRaisesRegex(smoke.Stop, "regressed"):
            smoke.preflight(self.pins)
        with patch.object(smoke.time, "monotonic", side_effect=[0, 0, 601]), self.assertRaisesRegex(smoke.Stop, "expired"):
            smoke.preflight(self.pins)

    def test_skewed_clock_and_future_activation(self):
        def skew(route):
            data, observed = self.api.read(route)
            return data, observed - timedelta(seconds=60)
        with patch.object(smoke, "read", skew), self.assertRaisesRegex(smoke.Stop, "clocks"):
            smoke.preflight(self.pins)
        started = datetime.now(timezone.utc)
        report = self.arm()
        self.assertGreater(datetime.fromisoformat(report["after"]), started + timedelta(seconds=5))

    def test_rule_change_during_ci_stops_report(self):
        def change_rule(route):
            response = self.api.read(route)
            if "/jobs?" in route:
                self.api.rule["parameters"]["strict_required_status_checks_policy"] = False
            return response
        with patch.object(smoke, "read", change_rule), self.assertRaisesRegex(smoke.Stop, "strict"):
            smoke.preflight(self.pins)

    def test_rule_evidence_must_agree_with_arm(self):
        def source_rules(route):
            data, observed = self.api.read(route)
            if route.startswith("rules/branches/land-smoke") and self.api.command_reads:
                data = [{"type": "update"}]
            return data, observed
        with patch.object(smoke, "read", source_rules), self.assertRaisesRegex(smoke.Stop, "rules changed"):
            smoke.preflight(self.pins)

    def test_local_object_directory_must_be_one_absolute_path(self):
        real_git = smoke.git
        def ambiguous(*args, **kwargs):
            if "--git-path" in args:
                return str(self.repo) + "\n" + str(self.repo / ".git" / "objects")
            return real_git(*args, **kwargs)
        with patch.object(smoke, "git", ambiguous), self.assertRaisesRegex(smoke.Stop, "object path"):
            smoke.replay(self.pins)

    def test_rules_refuse_changed_required_gate_and_bypass(self):
        for obj, change in ((self.api.repo, {"allow_merge_commit": True}), (self.api.repo, {"id": 2}),
                            (self.api.detail, {"bypass_actors": [{}]}), (self.api.detail, {"enforcement": "evaluate"}),
                            (self.api.rule["parameters"], {"strict_required_status_checks_policy": False}),
                            (self.api.rule["parameters"], {"required_status_checks": [{"context": "gate"}]})):
            with self.subTest(change=change), patch.dict(obj, change), self.assertRaises(SystemExit):
                run_cli("policy")


class TransportTests(unittest.TestCase):
    def test_get_requires_a_complete_successful_read(self):
        for code, status, link in ((0, 200, ""), (0, 200, 'Link: <next>; rel="next"\n'), (1, 200, ""), (0, 403, "")):
            reply = subprocess.CompletedProcess([], code, stdout=f"HTTP/2.0 {status} OK\nDate: Sat, 05 Dec 2026 08:00:00 GMT\n{link}\n[]")
            with patch.object(subprocess, "run", return_value=reply) as call:
                if not code and status == 200 and not link:
                    self.assertEqual(smoke.read("rules/branches/main")[0], [])
                else:
                    with self.assertRaises(smoke.Stop):
                        smoke.read("rules/branches/main")
                args = call.call_args.args[0]
                self.assertEqual(args[:7], ["gh", "api", "--hostname", "github.com", "--method", "GET", "--include"])
                self.assertEqual(args[-1], "repos/kitimark/mitos/rules/branches/main")

if __name__ == "__main__":
    unittest.main()
