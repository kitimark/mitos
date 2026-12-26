import ast
import copy
import http.client
from contextlib import contextmanager, redirect_stdout
from email.message import Message
import io
import itertools
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from dataclasses import replace
from datetime import datetime, timedelta, timezone
from pathlib import Path
from urllib.parse import quote
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import land
real_get = land.get
import label
import moved
import report
sys.path.append(str(land.ROOT / "gate"))
import workflow_tree

NETWORK_GIT = land.network_git
SOURCE = "spec/topic#15"
UUID = "630b9d5e-3f2a-4f7e-8b0c-2d5f9a8c1e42"


class OwnerCommand(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.repo = self.root / "origin"
        land.git("init", "-q", "--template=", "-b", "main", self.repo)
        self.git("commit", "-qm", "initial", "--allow-empty")
        self.base = self.tip("main")
        self.git("checkout", "-qb", SOURCE)
        marker = self.repo / "src.py"
        marker.parent.mkdir(parents=True, exist_ok=True)
        marker.write_text("raise RuntimeError()\n")
        self.git("add", ".")
        self.git("commit", "-qm", "Implement feature")
        self.head = self.tip(SOURCE)
        self.git("checkout", "-q", "main")
        now = datetime.now(timezone.utc)
        self.after = (now - timedelta(minutes=2)).strftime("%Y-%m-%dT%H:%M:%SZ")
        created = (now - timedelta(minutes=1)).strftime("%Y-%m-%dT%H:%M:%SZ")
        self.user = {"id": land.OWNER_ID, "login": "kitimark", "type": "User"}
        self.comment = {"body": "/land", "id": 16, "user": self.user, "performed_via_github_app": None,
                        "issue_url": land.API + "/issues/29", "created_at": created, "updated_at": created}
        self.event = {"action": "created", "issue": {"state":"open", "number": 29, "pull_request": {"url": land.API + "/pulls/29"}},
                      "repository": {"id": land.REPO_ID, "owner": self.user, "full_name": land.REPO},
                      "sender": self.user, "comment": self.comment.copy()}
        self.rows = [self.comment]
        self.buckets = ["pass"]
        self.cli = self.root / "gh"
        self.cli.write_text("#!/bin/sh\ntest -z \"${LAND_PUSH_TOKEN+x}\" && test \"$GH_TOKEN\" = offline-placeholder || exit 91\n"
                            "if [ \"$1 $2\" = 'api graphql' ]; then case \"$*\" in *'closingIssuesReferences(first:100) {'*'pageInfo { hasNextPage }'*'nodes { number state repository { databaseId nameWithOwner } }'*' -F pr='[0-9]*) "
                            "echo read >> \"$ISSUE_LOG\"; cat \"$LINKED\" && test ! -e \"$LINKED.fail\";; *) cat \"$TRANSITIONS\";; esac; exit; fi\n"
                            "n=${8##*/}\nif [ \"$*\" = \"api --hostname github.com --method PATCH -H X-GitHub-Api-Version: 2026-03-10 repos/kitimark/mitos/issues/$n --input -\" ]; then "
                            "printf 'close %s %s\\n' \"$n\" \"$(cat)\" >> \"$ISSUE_LOG\"; cat \"$CLOSES/$n\" && test ! -e \"$CLOSES/$n.fail\"; exit; fi\n"
                            "case \"$3\" in ''|*[!0-9]*) exit 90;; esac\n"
                            "test \"$1 $2 $4 $5 $6 $7 $8\" = 'pr checks --repo kitimark/mitos --required --json name,bucket,state' || exit 90\n"
                            "f=\"$CHECKS.$3\"; test -e \"$f\" || f=\"$CHECKS\"; cat \"$f\"\n")
        self.cli.chmod(0o755)
        self.env = {"PATH": os.environ["PATH"], "GH_TOKEN": "offline-placeholder", "GITHUB_REPOSITORY": land.REPO,
                    "GITHUB_EVENT_NAME": "issue_comment", "GITHUB_REF": "refs/heads/main", "GITHUB_SHA": self.base,
                    "GITHUB_RUN_ID": "121", "GITHUB_RUN_ATTEMPT": "1", "GITHUB_ACTOR": "kitimark",
                    "GITHUB_ACTOR_ID": str(land.OWNER_ID), "GITHUB_EVENT_PATH": str(self.root / "event.json")}
        self.calls, self.pushes, self.requests = [], [], []
        self.before_push = None
        self.transform = lambda route, response: response
        self.enterContext(patch.dict(os.environ, self.env, clear=True))
        self.enterContext(patch.object(land, "get", self.get))
        self.enterContext(patch.object(land, "network_git", self.local_transport))
        self.wait = self.enterContext(patch.object(land, "sleep", side_effect=AssertionError("unexpected wait")))
        self.conn = Mock()
        def request(method, path, **kw):
            self.requests.append((method, path, json.loads(kw["body"])))
            with open(os.environ["ISSUE_LOG"], "a") as log:
                print("merge", file=log)
        self.conn.request.side_effect = request
        self.merged_sha = None
        self.results = []
        self.stacks = []
        self.auto = None
        self.active = set()
        self.twin = False
        self.jobs = {"total_count": 2, "jobs": [{"name": "prove", "conclusion": "success"}, {"name": "gate", "conclusion": "success"}]}
        def answer():
            return self.reply(202, json.dumps({"status": "pending", "details": {
                "message": "Merge request enqueued.", "uuid": UUID, "merge_method": "squash", "merge_action": "direct_merge",
                "expected_head_sha": self.requests[-1][2]["sha"], "bypass_rules": False}}).encode())
        self.conn.getresponse.side_effect = answer
        os.environ["PATH"] = str(self.root) + ":" + os.environ["PATH"]
        os.environ["CHECKS"] = str(self.root / "checks")
        os.environ["TRANSITIONS"] = str(self.root / "transitions")
        self.transitions, self.reviews = {"nodes":[]}, []
        self.write_history()
        os.environ["LINKED"] = str(self.root / "linked")
        os.environ["ISSUE_LOG"] = str(self.root / "issue-log")
        os.environ["CLOSES"] = str(self.root / "closes")
        self.linked = {"pageInfo": {"hasNextPage": False}, "nodes": []}
        self.issues, self.closes = {}, {}
        self.https = self.enterContext(patch.object(http.client, "HTTPSConnection", return_value=self.conn))

    def git(self, *args):
        return land.git("-C", self.repo, *args)

    def tip(self, name):
        return self.git("rev-parse", name)

    def write_history(self):
        Path(os.environ["TRANSITIONS"]).write_text(json.dumps({"data":{"repository":{"pullRequest":{
            "timelineItems":self.transitions, "reviews":{"nodes":self.reviews}}}}}))

    def invoke(self, app_token="offline-app-push", workflow=False):
        run = land.run if workflow else land.main
        self.merged_sha = None
        (self.root / "event.json").write_text(json.dumps(self.event))
        Path(os.environ["CHECKS"]).write_text(json.dumps([{"name":"gate", "bucket":"fail" if b == "approval" else b, "state":"ACTION_REQUIRED" if b == "approval" else "COMPLETED"} for b in self.buckets]))
        self.write_history()
        linked = Path(os.environ["LINKED"])
        linked.unlink(missing_ok=True)
        if self.linked is not None:
            text = self.linked if isinstance(self.linked, str) else json.dumps(
                {"data":{"repository":{"pullRequest":{"closingIssuesReferences":self.linked}}}})
            linked.write_text(text)
        Path(os.environ["ISSUE_LOG"]).write_text("")
        closes = Path(os.environ["CLOSES"])
        closes.mkdir(exist_ok=True)
        for old in closes.iterdir():
            old.unlink()
        for number, reply in self.closes.items():
            (closes / str(number)).write_text(reply if isinstance(reply, str) else json.dumps(reply))
        with tempfile.TemporaryDirectory(dir=self.root) as tmp:
            output = Path(tmp) / "step-output"
            with patch.dict(os.environ, RUNNER_TEMP=tmp, GITHUB_OUTPUT=str(output)):
                try:
                    mask = os.umask(0o022)
                    try:
                        run("prepare")
                    finally:
                        os.umask(mask)
                    self.assertEqual((Path(tmp) / "land-command").stat().st_mode & 0o777, 0o700)
                    if output.read_text() == "push=true\n":
                        with patch.dict(os.environ, LAND_PUSH_TOKEN=app_token):
                            run("publish")
                    else:
                        self.assertEqual(output.read_text(), "push=false\n")
                    run("merge")
                except SystemExit:
                    report.report()
                    raise

    @contextmanager
    def prepare_outputs(self):
        """What each candidate preparation writes as step outputs, whether it stops or not."""
        real, seen = land.prepare, []
        def prepare(*args):
            try:
                return real(*args)
            finally:
                path = Path(os.environ["GITHUB_OUTPUT"])
                seen.append(path.read_text() if path.exists() else "")
        with patch.object(land, "prepare", prepare):
            yield seen

    def advance_main(self):
        (self.repo / "independent.txt").write_text("base advanced\n")
        self.git("add", ".")
        self.git("commit", "-qm", "base advance")
        self.base = self.tip("main")

    def local_transport(self, local, token, *args):
        self.assertNotIn("LAND_PUSH_TOKEN", os.environ)
        self.assertEqual(token, "offline-app-push" if args[0] == "push" else os.environ["GH_TOKEN"])
        args = list(args)
        if args[0] == "fetch":
            self.git("update-ref", "refs/pull/29/head", self.tip(SOURCE))
        pos = args.index(land.WEB + ".git")
        args[pos] = str(self.repo)
        if args[0] == "push":
            self.pushes.append(tuple(args))
            if self.before_push:
                self.before_push(local, args[-1])
        return subprocess.run(["git", local.git_dir, "-c", "protocol.file.allow=always", *args],
                              check=True, capture_output=True, text=True).stdout

    def get(self, path, repository=land.REPO, *, pages=False):
        self.assertNotIn("LAND_PUSH_TOKEN", os.environ)
        self.calls.append((repository,path))
        head = self.tip(SOURCE)
        if path == "activity?ref=refs%2Fheads%2Fspec%2Ftopic%2315&direction=desc&per_page=1":
            response = [{"ref": "refs/heads/" + SOURCE, "after": head, "timestamp": self.after}]
        elif path.startswith("issues/29/comments?since=") and pages:
            response = self.rows
        elif path in ("git/ref/heads/main", "git/ref/heads/spec/topic%2315"):
            ref = "main" if path.endswith("/main") else SOURCE
            sha = self.merged_sha if ref == "main" and self.merged_sha else self.tip(ref)
            response = {"ref": "refs/heads/" + ref, "object": {"type":"commit", "sha":sha}}
        elif path == f"pulls/29/merge-async/{UUID}":
            response = self.results.pop(0) if self.results else {"status": "merged", "details": {"message": "Pull request was merged.", "sha": self.requests[-1][2]["sha"]}}
            if response["status"] == "merged":
                self.merged_sha = self.requests[-1][2]["sha"]
        elif path.startswith("actions/workflows/ci.yml/runs?event=pull_request&head_sha="):
            sha = path.split("head_sha=")[1].split("&")[0]
            rows = [{"id": 200, "head_sha": sha, "status": "completed"}] + [{"id": 100, "head_sha": sha, "status": "completed"}] * self.twin \
                + [{"id": 300, "head_sha": sha, "status": "in_progress"}] * (sha in self.active)
            response = {"total_count": len(rows), "workflow_runs": rows}
        elif path == "actions/runs/200/jobs?per_page=100":
            response = self.jobs
        elif path == "stacks?pull_request=29&per_page=100":
            response = self.stacks
        elif re.fullmatch(r"issues/[0-9]+", path):
            response = self.issues[int(path[7:])]
        elif path == "pulls/29":
            response = {"number":29, "state":"open", "merged":False, "merged_at":None, "merge_commit_sha":None, "draft":False, "base":{"ref":"main","repo":self.event["repository"],"sha":self.base},
                        "head":{"ref":SOURCE,"repo":self.event["repository"],"sha":head},
                        "labels":[], "title":"Implement feature", "body":"Closes #25", "stack": None, "auto_merge": self.auto, "node_id": "PR_id"}
            if self.merged_sha:
                response.update(state="closed", merged=True, merged_at=self.comment["created_at"], merge_commit_sha=self.merged_sha)
        else:
            raise AssertionError("unexpected GET " + path)
        return self.transform(path, copy.deepcopy(response))

    def fake_auto(self):
        self.buckets = ["pending"]
        self.changes = []
        def change(node, candidate=None):
            self.assertEqual(node, "PR_id")
            self.changes.append(candidate)
            self.auto = None if candidate is None else {
                "merge_method": "squash", "enabled_by": {"login": "github-actions[bot]", "id": 41898282}}
        self.enterContext(patch.object(land, "change_auto_merge", side_effect=change))
        return change

    def test_auto_merge_transport_uses_expected_head_and_never_includes_a_stack(self):
        pull = self.get("pulls/29")
        pull["body"] = "Closes #25\nhttps://claude.ai/code/session_private"
        for verb in ("enable", "disable"):
            action = verb + "PullRequestAutoMerge"
            response = {"data": {action: {"pullRequest": {"id": "PR_id"}}}}
            with patch.object(land.subprocess, "run", return_value=subprocess.CompletedProcess(
                    [], 0, json.dumps(response), "")) as run:
                land.change_auto_merge("PR_id", pull if verb == "enable" else None)
            self.assertEqual(run.call_args.args[0], ["gh", "api", "graphql", "--input", "-"])
            payload = json.loads(run.call_args.kwargs["input"])
            self.assertIn(action + "(input: $input)", payload["query"])
            expected = {"pullRequestId": "PR_id", "includeStack": False}
            if verb == "enable":
                expected.update(mergeMethod="SQUASH", expectedHeadOid=self.head,
                                commitHeadline="Implement feature (#29)", commitBody="Closes #25")
            self.assertEqual(payload["variables"]["input"], expected)
        for response in ({"errors": [{}]}, {"data": {action: {"pullRequest": {"id": "other"}}}}):
            with patch.object(land.subprocess, "run", return_value=subprocess.CompletedProcess(
                    [], 0, json.dumps(response), "")), self.assertRaises(land.Stop):
                land.change_auto_merge("PR_id")

    def test_auto_waits_for_merge_after_green_and_closes_linked_issue(self):
        self.fake_auto()
        self.linked["nodes"] = [self.node(25)]
        self.issues, self.closes = {25: self.issue(25)}, {25: self.issue(25, "closed")}
        def wait(seconds):
            self.assertEqual(seconds, 30)
            self.assertEqual(self.issue_log(), ["read"])
            self.assertEqual(self.requests, [])
            if self.wait.call_count == 1:
                Path(os.environ["CHECKS"]).write_text('[{"name":"gate","bucket":"pass","state":"SUCCESS"}]')
            else:
                self.merged_sha = self.head
        self.wait.side_effect = wait
        self.invoke()
        self.assertEqual(self.wait.call_count, 2)
        self.assertEqual(self.issue_log(), ["read", "close 25 " + self.CLOSE])
        self.assertEqual(len(self.changes), 1)

    def test_auto_cancels_on_hold_replacement_push_failure_retarget_stack_or_timeout(self):
        for reason in ("hold", "land", "push", "failure", "retarget", "stack", "timeout", "main"):
            with self.subTest(reason=reason):
                self.fake_auto()
                self.rows = [self.comment]
                self.stacks = []
                self.auto = None
                self.transform = lambda path, data: data
                def stop(seconds):
                    self.assertEqual(seconds, 30)
                    if reason in ("hold", "land"):
                        self.rows.append(dict(self.comment, id=17, body="/" + reason))
                    if reason == "push":
                        self.push_later()
                    if reason == "failure":
                        Path(os.environ["CHECKS"]).write_text('[{"name":"gate","bucket":"fail","state":"FAILURE"}]')
                    if reason == "retarget":
                        def change(path, data):
                            if path == "pulls/29":
                                data["base"]["ref"] = "elsewhere"
                            return data
                        self.transform = change
                    if reason == "stack":
                        self.stack((29, "open"), (30, "open"))
                    if reason == "main":
                        self.advance_main()
                self.wait.side_effect = stop
                with patch.object(land, "monotonic", side_effect=[0, 0, 0, 0, land.WAIT_MINUTES * 60]), self.assertRaises(land.Stop) as stop:
                    self.invoke()
                self.assertEqual(stop.exception.notice == "timeout", reason == "timeout")
                self.assertEqual(len(self.changes), 2)
                self.assertIsNone(self.changes[-1])
                self.assertIsNone(self.auto)
                self.assertEqual((self.requests, self.issue_log()), ([], ["read"]))

    def wait_for_checks(self, done, stacked):
        """Land on checks that pass `done` minutes in. Each wait stands for ten minutes."""
        self.fake_auto()
        self.auto = None
        self.requests.clear()
        self.stacks = []
        if stacked:
            self.stack((29, "open"))
        clock = [0]
        def wait(seconds):
            clock[0] += 10 * 60
            if clock[0] >= done * 60:
                Path(os.environ["CHECKS"]).write_text('[{"name":"gate","bucket":"pass","state":"SUCCESS"}]')
                if not stacked:
                    self.merged_sha = self.head
        self.wait.side_effect = wait
        return patch.object(land, "monotonic", lambda: clock[0])

    def test_checks_that_pass_within_the_limit_land(self):
        # Stack 1562 needed 69 minutes of CI, and PR 1544 just over 35.
        for stacked in (False, True):
            for done in (40, 70, 80):
                with self.subTest(stacked=stacked, done=done), self.wait_for_checks(done, stacked):
                    self.invoke()
                    self.assertEqual(len(self.requests), stacked)

    def test_timeout_comment_says_that_land_timed_out(self):
        for stacked, what in ((False, "timed out waiting for GitHub auto-merge"), (True, "timed out waiting for exact PR CI")):
            with self.subTest(stacked=stacked), self.wait_for_checks(100, stacked):
                (self.root / "land-command-notice-attempted").unlink(missing_ok=True)
                body, log = self.stopped()
                self.assertIn(f"Land merge stopped: {what}", log)
                self.assertIn("Land timed out: it waited 90 minutes", body)
                self.assertIsNone(self.auto)
                self.assertEqual(self.requests, [])

    def test_auto_never_adopts_or_disables_a_manual_request(self):
        self.fake_auto()
        manual = {"merge_method": "squash", "enabled_by": self.user}
        self.auto = manual
        body, _ = self.stopped()
        self.assertIn("Auto-merge is already on for this PR", body)
        self.assertEqual((self.changes, self.auto), ([], manual))
        (self.root / "land-command-notice-attempted").unlink(missing_ok=True)
        self.auto = None
        self.wait.side_effect = lambda _: setattr(self, "auto", manual)
        body, _ = self.stopped()
        self.assertIn("Auto-merge may still be enabled", body)
        self.assertEqual(len(self.changes), 1)
        self.assertEqual(self.auto, manual)

    BOT = {"login": "github-actions[bot]", "id": 41898282}
    LEFTOVER = {"merge_method": "squash", "enabled_by": BOT}

    def test_leftover_auto_merge_is_off_before_the_push_and_enabled_again_for_the_new_head(self):
        self.advance_main()
        self.fake_auto()
        self.auto = self.LEFTOVER
        self.before_push = lambda *_: self.assertEqual((self.changes, self.auto), ([None], None))
        self.wait.side_effect = lambda _: setattr(self, "merged_sha", self.tip(SOURCE))
        self.invoke()
        self.assertEqual(len(self.pushes), 1)
        self.assertEqual([pr and pr["head"]["sha"] for pr in self.changes], [None, self.tip(SOURCE)])

    def test_only_lands_own_request_is_a_leftover(self):
        self.fake_auto()
        for auto in ({"merge_method": "squash", "enabled_by": self.user}, dict(self.LEFTOVER, merge_method="merge"),
                     {"merge_method": "squash", "enabled_by": None},
                     {"merge_method": "squash", "enabled_by": dict(self.BOT, id=353694240)},
                     {"merge_method": "squash", "enabled_by": dict(self.BOT, login="claude[bot]")}):
            with self.subTest(auto=auto):
                self.auto = auto
                with self.assertRaisesRegex(land.Stop, "already enabled") as stop:
                    self.invoke()
                self.assertEqual(stop.exception.notice, "foreign")
                self.assertEqual((self.changes, self.auto, self.pushes, self.requests), ([], auto, [], []))

    def test_leftover_that_stays_on_stops_before_any_push(self):
        self.advance_main()
        self.fake_auto()
        def unreadable(path, data):
            if path == "pulls/29" and land.change_auto_merge.called:
                raise land.Stop("GitHub state could not be read")
            return data
        for effect, transform, said in ((land.Stop("refused"), None, "left on PR #29 is still on"),
                                        (None, None, "left on PR #29 is still on"),
                                        (TypeError(), None, "left on PR #29 is still on"),
                                        (land.Stop("refused"), unreadable, "left on PR #29 is off")):
            with self.subTest(effect=effect, said=said):
                (self.root / "land-command-notice-attempted").unlink(missing_ok=True)
                self.auto = self.LEFTOVER
                self.transform = transform or (lambda path, data: data)
                land.change_auto_merge.reset_mock()
                land.change_auto_merge.side_effect = effect
                body, log = self.stopped()
                self.assertIn(said, log)
                self.assertIn("Auto-merge may still be enabled", body)
                self.assertEqual((self.pushes, self.requests), ([], []))

    def test_leftover_whose_lost_response_reads_back_off_lands(self):
        change = self.fake_auto()
        self.buckets = ["pass"]
        self.auto = self.LEFTOVER
        def lost(node, candidate=None):
            change(node, candidate)
            raise subprocess.TimeoutExpired("gh", 30)
        land.change_auto_merge.side_effect = lost
        self.invoke()
        self.assertEqual((self.changes, len(self.requests)), ([None], 1))

    def test_leftover_that_merges_or_is_replaced_while_land_clears_it_stops(self):
        self.fake_auto()
        manual = {"merge_method": "squash", "enabled_by": self.user}
        for change, said in (({"merged_sha": self.head}, "GitHub merged a PR through the auto-merge"),
                             ({"auto": manual}, "Auto-merge is already on for this PR")):
            with self.subTest(said=said):
                (self.root / "land-command-notice-attempted").unlink(missing_ok=True)
                self.auto = self.LEFTOVER
                land.change_auto_merge.side_effect = lambda *_: [setattr(self, *item) for item in change.items()]
                body, _ = self.stopped()
                self.assertIn(said, body)
                self.assertEqual((self.pushes, self.requests), ([], []))
        self.assertEqual(self.auto, manual)

    def test_leftover_that_merges_beside_a_hold_is_still_reported(self):
        self.fake_auto()
        self.auto = self.LEFTOVER
        def merge(*_):
            self.merged_sha = self.head
            self.rows.append(dict(self.comment, id=17, body="/hold"))
        land.change_auto_merge.side_effect = merge
        body, _ = self.stopped()
        self.assertIn("GitHub merged a PR through the auto-merge", body)

    def test_a_late_view_of_lands_new_request_is_not_called_foreign(self):
        self.fake_auto()
        def lost(node, candidate=None):
            if candidate is None:
                self.auto = None
                return
            Path(os.environ["CHECKS"]).write_text('[{"name":"gate","bucket":"pass","state":"SUCCESS"}]')
            raise subprocess.TimeoutExpired("gh", 30)
        land.change_auto_merge.side_effect = lost
        real = land.green
        def then_visible(req):
            self.auto = self.LEFTOVER
            return real(req)
        with patch.object(land, "green", then_visible):
            body, _ = self.stopped()
        self.assertIn("Auto-merge may still be enabled", body)
        self.assertEqual((self.auto, self.requests), (None, []))

    def test_withdrawn_command_leaves_the_leftover_alone(self):
        self.fake_auto()
        self.auto = self.LEFTOVER
        self.rows.append(dict(self.comment, id=17, body="/hold"))
        with self.assertRaisesRegex(land.Stop, "withdrew"):
            self.invoke()
        self.assertEqual((self.changes, self.auto), ([], self.LEFTOVER))

    def test_auto_lost_enable_response_reads_back_without_resubmitting(self):
        change = self.fake_auto()
        def lost(node, candidate):
            change(node, candidate)
            raise subprocess.TimeoutExpired("gh", 30)
        land.change_auto_merge.side_effect = lost
        self.wait.side_effect = lambda _: setattr(self, "merged_sha", self.head)
        self.invoke()
        self.assertEqual((len(self.changes), self.requests), (1, []))

    def test_auto_refusal_only_falls_back_when_checks_have_passed(self):
        self.fake_auto()
        land.change_auto_merge.side_effect = land.Stop("refused")
        with self.assertRaisesRegex(land.Stop, "did not enable"):
            self.invoke()
        self.assertEqual(self.requests, [])
        def now_green(*args):
            Path(os.environ["CHECKS"]).write_text('[{"name":"gate","bucket":"pass","state":"SUCCESS"}]')
            raise land.Stop("ready")
        land.change_auto_merge.side_effect = now_green
        self.invoke()
        self.assertEqual([body["sha"] for _, _, body in self.requests], [self.head])

    def test_auto_failed_cancellation_on_hold_reports_possible_live_request(self):
        change = self.fake_auto()
        def fail(node, candidate=None):
            if candidate is None:
                raise land.Stop("refused")
            change(node, candidate)
        land.change_auto_merge.side_effect = fail
        self.wait.side_effect = lambda _: self.rows.append(dict(self.comment, id=17, body="/hold"))
        body, _ = self.stopped()
        self.assertIn("Auto-merge may still be enabled", body)
        self.assertEqual(self.requests, [])

    def test_auto_merge_can_win_the_race_with_cancellation(self):
        change = self.fake_auto()
        def race(node, candidate=None):
            if candidate is None:
                self.merged_sha = self.head
                raise land.Stop("already merged")
            change(node, candidate)
        land.change_auto_merge.side_effect = race
        self.wait.side_effect = lambda _: self.rows.append(dict(self.comment, id=17, body="/hold"))
        with redirect_stdout(io.StringIO()) as log:
            self.invoke()
        self.assertIn("GitHub confirms PR 29 merged", log.getvalue())
        self.assertEqual(self.requests, [])

    def test_auto_unconfirmed_merge_cannot_close_issues(self):
        self.fake_auto()
        self.linked["nodes"] = [self.node(25)]
        def unrelated(path, data):
            if self.merged_sha and path == "pulls/29":
                data["base"]["ref"] = "another"
            return data
        self.transform = unrelated
        self.wait.side_effect = lambda _: setattr(self, "merged_sha", self.head)
        with self.assertRaises(land.Stop):
            self.invoke()
        self.assertEqual(self.issue_log(), ["read"])

    def test_auto_external_disable_stops_without_reenabling(self):
        self.fake_auto()
        self.wait.side_effect = lambda _: setattr(self, "auto", None)
        with self.assertRaisesRegex(land.Stop, "disabled"):
            self.invoke()
        self.assertEqual((len(self.changes), self.requests), (1, []))

    def test_auto_rechecks_stack_before_enabling(self):
        self.fake_auto()
        def join(_):
            self.stack((29, "open"), (30, "open"))
            return []
        with patch.object(land, "closing_issues", join), self.assertRaises(land.Stop):
            self.invoke()
        self.assertEqual((self.changes, self.requests), ([], []))

    def test_stale_source_replays_with_exact_lease_and_enables_auto_on_new_head(self):
        self.advance_main()
        self.fake_auto()
        self.buckets = ["approval"]
        self.wait.side_effect = lambda _: setattr(self, "merged_sha", self.tip(SOURCE))
        self.invoke()
        candidate = self.tip(SOURCE)
        self.assertNotEqual(candidate, self.head)
        self.assertEqual(self.tip(candidate + "^"), self.base)
        self.assertEqual(self.git("diff", "--name-only", self.base, candidate), "src.py")
        self.assertEqual(len(self.pushes), 1)
        self.assertIn(f"--force-with-lease=refs/heads/{SOURCE}:{self.head}", self.pushes[0])
        self.assertEqual(self.pushes[0][-1], f"{candidate}:refs/heads/{SOURCE}")
        self.assertEqual(self.requests, [])
        self.assertEqual([pr["head"]["sha"] for pr in self.changes], [candidate])
        self.wait.assert_called_once_with(30)
        self.assertEqual(self.tip("main"), self.base)

    def test_behind_pr_reports_old_base_through_push_ci_and_submission(self):
        old_base = self.base
        self.advance_main()
        def stale_base(path, data):
            if path == "pulls/29" and not self.merged_sha:
                data["base"]["sha"] = old_base
            return data
        self.transform = stale_base
        self.invoke()
        candidate = self.tip(SOURCE)
        self.assertEqual(len(self.pushes), 1)
        self.assertNotEqual(candidate, self.head)
        self.assertEqual(self.tip(candidate + "^"), self.base)
        self.assertEqual(self.requests, [("PUT", "/repos/kitimark/mitos/pulls/29/merge-async",
                                         {"sha": candidate, "merge_method": "squash", "merge_action": "direct_merge", "bypass_rules": False,
                                           "commit_title": "Implement feature (#29)", "commit_message": "Closes #25"})])

    def test_concurrent_identical_publication_is_not_our_update(self):
        self.advance_main()
        def publish_first(local, refspec):
            subprocess.run(["git", local.git_dir, "push", "--force", str(self.repo), refspec], check=True, capture_output=True)
        self.before_push = publish_first
        with self.assertRaisesRegex(land.Stop, "forced update"):
            self.invoke()
        self.assertEqual(self.tip(SOURCE), self.pushes[0][-1].split(":")[0])
        self.assertEqual(self.requests, [])

    def test_owner_command_ref_and_candidate_boundaries(self):
        for field, value in (("body", "/LAND"), ("user", dict(self.user, id=10)), ("updated_at",self.after),
                             ("performed_via_github_app", {"id":7})):
            with patch.dict(self.event["comment"], {field:value}), self.assertRaises(land.Stop):
                self.invoke()
        with patch.dict(os.environ, GITHUB_RUN_ATTEMPT="2"), self.assertRaises(land.Stop):
            self.invoke()
        for field, value in (("ref","other"), ("after",self.base), ("timestamp",self.comment["created_at"])):
            self.transform = lambda path, data: [dict(data[0], **{field:value})] if path.startswith("activity?") else data
            with self.assertRaises(land.Stop):
                self.invoke()
        for side, field, value in (("head","ref","main"), ("base","ref","other"), ("base","repo",{"id":1})):
            def change(path, data):
                if path == "pulls/29":
                    data[side][field] = value
                return data
            self.transform = change
            with self.assertRaises(land.Stop):
                self.invoke()
        self.assertEqual((self.requests,self.pushes), ([],[]))

    def test_get_recovers_on_sixth_read_with_jitter(self):
        bad = subprocess.CompletedProcess([], 1, "", "gh: unavailable (HTTP 503)")
        good = subprocess.CompletedProcess([], 0, '[[1], [2]]', "")
        replies = [bad, subprocess.TimeoutExpired("gh", 60), bad, bad, bad, good]
        with patch.object(land, "sleep") as nap, redirect_stdout(io.StringIO()) as log, \
                patch.object(land, "uniform", side_effect=[0.8, 1.2, 1, 1, 1]) as jitter, \
                patch.object(land.subprocess, "run", side_effect=replies) as run:
            self.assertEqual(real_get("issues/1/comments?since=private", pages=True), [1, 2])
        self.assertEqual(run.call_count, 6)
        self.assertEqual([c.args for c in jitter.call_args_list], [(0.8, 1.2)] * 5)
        self.assertEqual([c.args[0] for c in nap.call_args_list], [1.6, 4.8, 8, 16, 32])
        lines = log.getvalue().splitlines()
        self.assertEqual(len(lines), 6)
        self.assertIn("attempt 1 failed (HTTP 503), retrying in 1.60s", lines[0])
        self.assertIn("attempt 2 failed (timed out after 60s)", lines[1])
        self.assertEqual(lines[-1], "GET issues/1/comments recovered on attempt 6")
        self.assertNotRegex(log.getvalue(), "private|unavailable")

    def test_get_stops_at_read_limit_without_an_extra_sleep(self):
        for status, limit in (("HTTP 502", 6), ("HTTP 408", 6), ("HTTP 429", 6), ("HTTP 403", 4), ("", 4)):
            bad = subprocess.CompletedProcess([], 1, "", f"gh: {status}: bad gateway")
            reason = status or "gh exit 1"
            with self.subTest(status=status), patch.object(land, "sleep") as nap, \
                    patch.object(land.subprocess, "run", return_value=bad) as run, redirect_stdout(io.StringIO()) as log:
                with self.assertRaisesRegex(land.Stop, f"{limit} attempts.*{reason}") as stopped:
                    real_get("pulls/1")
                self.assertEqual((run.call_count, nap.call_count), (limit, limit - 1))
                self.assertEqual(log.getvalue().splitlines()[-1], f"GET pulls/1 attempt {limit} failed ({reason})")
                self.assertNotIn("bad gateway", str(stopped.exception) + log.getvalue())

    def test_get_first_success_is_quiet(self):
        good = subprocess.CompletedProcess([], 0, '{"ok": true}', "")
        with patch.object(land.subprocess, "run", return_value=good), redirect_stdout(io.StringIO()) as log:
            self.assertEqual(real_get("pulls/1"), {"ok": True})
        self.assertEqual(log.getvalue(), "")

    def test_command_is_the_body_without_surrounding_whitespace(self):
        for body in ("/land\r\n", " \t/land\n"):
            self.requests.clear()
            self.comment["body"] = self.event["comment"]["body"] = body
            self.invoke()
            self.assertEqual([path for _, path, _ in self.requests], [f"/repos/{land.REPO}/pulls/29/merge-async"])
        self.requests.clear()
        for body in ("/land please", "please /land", "/LAND", "/land\n/hold", "\u00a0/land"):
            self.comment["body"] = self.event["comment"]["body"] = body
            with self.subTest(body=body), self.assertRaisesRegex(land.Stop, "fresh original owner /land"):
                self.invoke()
        self.assertEqual(self.requests, [])

    def test_later_hold_or_command_stops_final_submission(self):
        for body in ("/hold", "/land", "/hold\r\n", " /land\n"):
            with patch.object(land, "green", side_effect=lambda _: self.rows.append(dict(self.comment,id=17,body=body)) or True):
                with self.assertRaises(land.Stop):
                    self.invoke()
            self.rows.pop()
        self.assertEqual(self.requests, [])

    def test_failed_checks_and_base_movement_stop(self):
        self.buckets = ["fail"]
        with self.assertRaises(land.Stop):
            self.invoke()
        with patch.object(land, "green", side_effect=lambda _: self.advance_main() or True), self.assertRaises(land.Stop):
            self.invoke()
        self.assertEqual(self.requests, [])

    def test_current_fork_merges_and_behind_fork_never_receives_the_app_token(self):
        def fork(path, data):
            if path == "pulls/29":
                data["head"]["repo"] = {"id": 94, "full_name": "contributor/mitos"}
            return data
        self.transform = fork
        self.invoke()
        self.assertIn(("contributor/mitos", "git/ref/heads/spec/topic%2315"), self.calls)
        self.assertTrue(any(repo == "contributor/mitos" and p.startswith("activity?") for repo,p in self.calls))
        self.assertEqual(len(self.requests), 1)
        self.assertFalse(self.pushes)
        self.advance_main()
        with self.assertRaisesRegex(land.Stop, "cannot publish a rebase to a fork"):
            self.invoke()
        self.assertFalse(self.pushes)
        self.assertEqual(len(self.requests), 1)

    def test_publish_rechecks_the_prepared_request(self):
        req = land.Request(29, land.REPO, SOURCE, self.head, self.base, self.comment["created_at"], 16)
        for request, candidate in [(replace(req, repository="contributor/mitos"), self.base),
                                   (replace(req, source="main"), self.base), (req, self.head)]:
            with self.subTest(request=request, candidate=candidate), self.assertRaisesRegex(land.Stop, "rebased source"):
                land.publish(None, request, {29: candidate}, "offline-app-push")
        self.assertEqual((self.calls, self.pushes), ([], []))

        self.advance_main()
        prepare = land.prepare
        def retarget_after_prepare(*args):
            candidate = prepare(*args)
            def retarget(path, data):
                if path == "pulls/29":
                    data["base"]["ref"] = "release"
                return data
            self.transform = retarget
            return candidate
        with patch.object(land, "prepare", retarget_after_prepare), self.assertRaisesRegex(land.Stop, "targeting"):
            self.invoke()
        self.assertEqual((self.pushes, self.requests), ([], []))

    def test_publish_verifies_the_source_after_the_push(self):
        self.advance_main()
        def stale_readback(path, data):
            if self.pushes:
                self.assertEqual(path, "git/ref/heads/spec/topic%2315")
                data["object"]["sha"] = self.head
            return data
        self.transform = stale_readback
        self.wait.side_effect = None
        with self.assertRaisesRegex(land.Stop, "not Land's push"):
            self.invoke()
        self.assertEqual(len(self.pushes), 1)
        self.assertEqual(self.requests, [])

    def test_push_readback_lag_reads_the_branch_again(self):
        self.advance_main()
        lag = []
        def stale(path, data):
            if path == "git/ref/heads/spec/topic%2315" and self.pushes and len(lag) < 2:
                lag.append(path)
                data["object"]["sha"] = self.head
            return data
        self.transform = stale
        self.wait.side_effect = None
        self.invoke()
        self.assertEqual(len(lag), 2)
        self.assertEqual(self.wait.call_args_list[:2], [((2,),), ((4,),)])
        self.assertEqual(self.requests[0][2]["sha"], self.tip(SOURCE))

    def test_push_readback_that_stays_old_or_shows_another_commit_stops(self):
        for name, sha in (("old", lambda: self.head), ("other", lambda: self.base)):
            with self.subTest(name=name):
                self.setUp()
                self.advance_main()
                def stale(path, data):
                    if path == "git/ref/heads/spec/topic%2315" and self.pushes:
                        data["object"]["sha"] = sha()
                    return data
                self.transform = stale
                self.wait.side_effect = None
                with self.assertRaisesRegex(land.Stop, "not Land's push"):
                    self.invoke()
                self.assertEqual(self.wait.call_count, 3 if name == "old" else 0)
                self.assertEqual(self.requests, [])

    def test_refused_push_logs_gits_own_error_without_a_token_or_a_workflow_command(self):
        self.advance_main()
        refusal = ("To https://github.com/kitimark/mitos.git\n"
                   " ! [remote rejected] candidate -> refs/heads/spec/topic#15 (refusing to allow a GitHub App to "
                   "create or update workflow `.github/workflows/nightly.yml` without `workflows` permission)\n"
                   "error: failed to push some refs\n::add-mask::offline-app-push ghs_abcDEF123 \x1b[31m\n")
        def refuse(local, refspec):
            raise subprocess.CalledProcessError(1, "git", stderr=refusal)
        self.before_push = refuse
        log = self.root / "summary"
        out = io.StringIO()
        with patch.dict(os.environ, GITHUB_STEP_SUMMARY=str(log)), patch.object(report, "post"), \
                redirect_stdout(out), self.assertRaises(SystemExit):
            self.invoke(workflow=True)
        for text in (out.getvalue(), log.read_text()):
            self.assertIn("Mitos App push failed (Git exit 1: To https://github.com/kitimark/mitos.git | ! [remote rejected]", text)
            self.assertIn("without `workflows` permission) | error: failed to push some refs | ::add-mask::*** ***", text)
            for fragment in ("offline-app-push", "ghs_abc", "\x1b"):
                self.assertNotIn(fragment, text)
            self.assertFalse([line for line in text.splitlines() if line.startswith("::")], text)
        self.assertEqual(len(self.pushes), 1)
        self.assertEqual(self.requests, [])

    def test_git_error_is_one_bounded_redacted_line(self):
        self.assertEqual(land.git_error(None, "t0k"), "")
        self.assertEqual(land.git_error("\n  \n", "t0k"), "")
        self.assertEqual(land.git_error("a t0k b\r\n\tc github_pat_X1_y\n", "t0k"), "a *** b | c ***")
        self.assertEqual(land.git_error("gho_A ghu_B ghr_C ghp_D", ""), "*** *** *** ***")
        long = land.git_error("x" * 2000, "t0k")
        self.assertEqual(len(long), land.GIT_ERROR_LIMIT + 3)
        self.assertNotIn("\n", land.git_error("a\nb\u2028c", "t0k"))

    def test_token_required_only_for_behind_source(self):
        self.invoke(app_token="")
        self.advance_main()
        with self.assertRaisesRegex(land.Stop, "push token is missing"):
            self.invoke(app_token="")
        self.assertEqual(len(self.requests), 1)
        self.assertEqual(self.pushes, [])

    def review(self, body="/land", **change):
        at = self.comment["created_at"]
        return {"databaseId": 900, "state": "COMMENTED", "body": body, "submittedAt": at, "lastEditedAt": None,
                "author": {"__typename": "User", "login": "kitimark", "databaseId": land.OWNER_ID}, **change}

    def by_review(self, body="/land", **change):
        """The same command as a review, and the end of the land-review.yml run it started."""
        os.environ["GITHUB_EVENT_NAME"] = "workflow_run"
        self.rows, self.reviews = [], [self.review(body, **change)]
        self.event = {"action": "completed", "repository": self.event["repository"], "workflow_run": {
            "event": "pull_request_review", "run_attempt": 1, "actor": self.user, "triggering_actor": self.user,
            "display_title": "Land PR 29 review 900 /land", "created_at": self.comment["created_at"],
            "updated_at": self.comment["created_at"], "path": ".github/workflows/land-review.yml",
            "head_branch": SOURCE, "head_repository": {"full_name": land.REPO}}}

    def later(self, seconds):
        return (land.timestamp(self.comment["created_at"]) + timedelta(seconds=seconds)).strftime("%Y-%m-%dT%H:%M:%SZ")

    def test_review_lands_like_a_comment(self):
        # A draft review can be edited before it is submitted.
        for change in ({}, {"state": "APPROVED"}, {"lastEditedAt": self.later(-5)}, {"body": " /land\r\n"}):
            with self.subTest(change=change):
                self.requests = []
                self.by_review(**change)
                self.invoke()
                self.assertEqual([r[2]["sha"] for r in self.requests], [self.head])

    def test_review_that_is_not_the_owners_fresh_original_command_starts_nothing(self):
        run = lambda **change: lambda: self.event["workflow_run"].update(change)
        review = lambda **change: lambda: self.reviews[0].update(change)
        other = {"id": 1, "type": "User", "login": "kitimark"}
        for change in (
                review(lastEditedAt=self.later(1)), review(state="DISMISSED"), review(body="/land now"), review(body="/hold"),
                review(author={"__typename": "User", "login": "kitimark", "databaseId": 1}),
                review(author={"__typename": "Bot", "login": "kitimark"}), review(submittedAt=self.later(-601)),
                review(submittedAt=None),
                run(updated_at=self.later(601)), run(path=".github/workflows/copy.yml"),
                run(event="pull_request"), run(run_attempt=2), run(actor=other), run(triggering_actor=other),
                run(head_branch="other"), run(head_repository={"full_name": "fork/mitos"}),
                run(display_title="Land PR 29"), run(display_title="Land PR 29 review 900 /land\nx"),
                run(display_title="Land PR 29 review 901 /land"),
                lambda: self.event.update(action="requested"), lambda: self.event["repository"].update(id=1),
                lambda: os.environ.update(GITHUB_RUN_ATTEMPT="2"), lambda: os.environ.update(GITHUB_REF="refs/heads/x")):
            repository, env = dict(self.event["repository"]), dict(os.environ)
            self.by_review()
            change()
            with patch.object(land, "sleep"), patch.object(report, "post") as notify, self.assertRaises(SystemExit):
                self.invoke(workflow=True)
            notify.assert_not_called()
            self.assertEqual((self.requests, self.pushes), ([], []))
            self.event["repository"] = repository
            os.environ.update(env)

    def test_a_review_that_github_lists_late_is_read_again(self):
        self.by_review()
        self.reviews, listed = [], self.reviews
        def wait(_):
            self.reviews = listed
            self.write_history()
        self.wait.side_effect = wait
        self.invoke()
        self.assertEqual((self.wait.call_count, len(self.requests)), (1, 1))

    def test_comments_and_reviews_withdraw_each_other_by_time(self):
        comment = lambda word, at: dict(self.comment, id=1, body=word, created_at=self.later(at), updated_at=self.later(at))
        review = lambda word, at, edited=None: self.review(word, databaseId=1, submittedAt=self.later(at), lastEditedAt=edited)
        for by_review, word, at in itertools.product((False, True), ("/land", "/hold", "a note"), (-1, 0, 1)):
            for other in ("comment", "review", "edited review"):
                if other == "comment" and not by_review:
                    continue  # Two comments: the ID decides, as the tests above pin.
                with self.subTest(by_review=by_review, word=word, at=at, other=other):
                    self.requests = []
                    if by_review:
                        self.by_review()
                    else:
                        self.rows, self.reviews = [self.comment], []
                    if other == "comment":
                        self.rows.append(comment(word, at))
                    else:
                        self.reviews.append(review(word, at, self.later(30) if other == "edited review" else None))
                    if word == "a note" or at < 0:
                        self.invoke()
                    else:
                        with self.assertRaises(land.Stop) as stop:
                            self.invoke()
                        self.assertEqual(stop.exception.notice, "withdrawn")
                    self.assertEqual(len(self.requests), int(word == "a note" or at < 0))
            os.environ["GITHUB_EVENT_NAME"] = "issue_comment"
            self.event = {"action": "created", "issue": {"state":"open", "number": 29, "pull_request": {"url": land.API + "/pulls/29"}},
                          "repository": self.event["repository"], "sender": self.user, "comment": self.comment.copy()}

    def test_push_at_or_after_the_review_reports_moved(self):
        self.by_review()
        self.after = self.comment["created_at"]
        with patch.object(report, "post") as notify, self.assertRaises(SystemExit):
            self.invoke(workflow=True)
        self.assertTrue(notify.call_args.args[1].startswith("Land stopped. " + report.ADVICE["moved"]))
        self.assertEqual(self.requests, [])

    def test_editing_the_review_stops_a_landing_that_waits(self):
        self.fake_auto()
        self.by_review()
        def edit(_):
            self.reviews[0].update(lastEditedAt=self.later(30))
            self.write_history()
        self.wait.side_effect = edit
        with self.assertRaisesRegex(land.Stop, "missing or edited"):
            self.invoke()
        self.assertEqual((self.changes[-1], self.auto, self.requests), (None, None, []))

    def test_event_and_visible_command(self):
        for env in ({"GITHUB_ACTOR_ID":"99"}, {"GITHUB_REPOSITORY":"elsewhere/mitos"}):
            with patch.dict(os.environ, env), self.assertRaises(land.Stop):
                self.invoke()
        with patch.dict(self.event["repository"], id=45), self.assertRaises(land.Stop):
            self.invoke()
        with patch.dict(self.event["issue"], state="closed"), self.assertRaises(land.Stop):
            self.invoke()
        with patch.object(self, "rows", []), self.assertRaises(land.Stop):
            self.invoke()
        self.transitions["nodes"] = [{"__typename":"BaseRefChangedEvent"}]
        with self.assertRaisesRegex(land.Stop, "target or open state"):
            self.invoke()
        self.assertEqual((self.pushes,self.requests), ([],[]))

    def test_source_identity_and_readback_at_submission(self):
        for change in ("repo", "ref"):
            def switched(_):
                def alter(path, data):
                    if change == "repo" and path == "pulls/29":
                        data["head"]["repo"]["full_name"] = "different/mitos"
                    if change == "ref" and path.startswith("git/ref/heads/spec/"):
                        data["object"]["sha"] = self.base
                    return data
                self.transform = alter
                return True
            self.transform = lambda path, data: data
            with patch.object(land, "green", switched), self.assertRaises(land.Stop):
                self.invoke()
        self.assertFalse(self.requests)

    def test_absent_checks_keep_waiting(self):
        self.fake_auto()
        self.buckets = []
        with self.assertRaisesRegex(AssertionError, "unexpected wait"):
            self.invoke()
        self.assertFalse(self.requests)

    def test_hold_after_replay_prevents_push(self):
        self.advance_main()
        original = land.git
        def git(*args, **kwargs):
            out = original(*args, **kwargs)
            if "commit-tree" in args:
                self.rows.append(dict(self.comment, id=30, body="/hold"))
            return out
        with patch.object(land, "git", git), self.assertRaisesRegex(land.Stop, "withdrew"):
            self.invoke()
        self.assertEqual((self.pushes,self.requests), ([],[]))

    def test_merge_commit_in_the_pr_history_is_squashed_onto_main(self):
        self.git("checkout", "-q", SOURCE)
        self.git("checkout", "-q", "-b", "side", self.base)
        (self.repo / "side.txt").write_text("side\n")
        self.git("add", ".")
        self.git("commit", "-qm", "side work")
        self.git("checkout", "-q", SOURCE)
        self.git("merge", "-q", "--no-ff", "-m", "Merge main", "side")
        self.git("update-ref", f"refs/heads/{SOURCE}", self.tip("HEAD"))
        self.head = self.tip(SOURCE)
        self.git("checkout", "-q", "main")
        self.advance_main()
        self.invoke()
        candidate = self.tip(SOURCE)
        self.assertEqual(self.git("rev-list", "--parents", "-n1", candidate).split()[1:], [self.base])
        self.assertEqual(sorted(self.git("diff", "--name-only", self.base, candidate).split()), ["side.txt", "src.py"])
        self.assertEqual(self.git("log", "-1", "--format=%B", candidate).split("\n")[0], "Implement feature (#29)")

    def test_squash_text_drops_session_and_project_links(self):
        title, body = land.squash_text({"number": 7, "title": "A  B", "body": "<!-- claude-projects-attribution: {} -->\n_Requested by [t](https://claude.ai/code/project/x)_\nKeep\nClaude-Session: https://claude.ai/code/session_1\n"})
        self.assertEqual((title, body), ("A B (#7)", "Keep"))

    def test_conflict_keeps_source_unchanged(self):
        (self.repo / "src.py").write_text("another change\n")
        self.advance_main()
        with self.assertRaises(RuntimeError), self.prepare_outputs() as outputs:
            self.invoke()
        self.assertEqual(self.tip(SOURCE), self.head)
        self.assertEqual((self.pushes,self.requests), ([],[]))
        self.assertEqual(outputs, [f"conflict=29:{self.head}\n"])

    def test_push_credentials_confined_to_https(self):
        with patch.object(subprocess, "run") as call:
            NETWORK_GIT(Mock(git_dir="--git-dir=/tmp/example.git"), "offline-app-push", "push")
        self.assertEqual(call.call_args.kwargs["env"]["GH_TOKEN"], "offline-app-push")
        self.assertNotIn("offline-app-push", call.call_args.args[0])
        self.assertIn("http.followRedirects=false", call.call_args.args[0])
        self.assertEqual(call.call_args.kwargs["env"]["GIT_ALLOW_PROTOCOL"], "https")

    def reply(self, status, body, request_id="ABCD:123:4:56:78"):
        reply = Mock(status=status, length=len(body))
        reply.headers = Message()
        reply.headers["Content-Length"] = str(len(body))
        reply.getheader.return_value = request_id
        def read(bound):
            self.assertLessEqual(bound, 4096)
            return body[:bound]
        reply.read.side_effect = read
        return reply

    def test_unreadable_or_contradictory_readback_stops(self):
        self.wait.side_effect = None
        for field, value in (("merged", None), ("merged_at", self.after), ("number", 99), ("state", "closed")):
            self.requests.clear()
            self.wait.reset_mock()
            self.conn.getresponse.side_effect = [self.reply(503, b"{}")]
            self.transform = lambda path, data: dict(data, **{field:value}) if self.requests and path == "pulls/29" else data
            with patch.object(report, "post") as notify, self.assertRaises(SystemExit):
                self.invoke(workflow=True)
            self.assertEqual(len(self.requests), 1)
            self.assertIn("outcome could not be confirmed", notify.call_args.args[1])
            self.wait.assert_called_once_with(2)

    def test_recovered_merge_identity_and_ancestry(self):
        req = land.Request(29, land.REPO, SOURCE, self.head, self.base, self.comment["created_at"], 16)
        pr = dict(self.get("pulls/29"), state="closed", merged=True, merged_at=req.created, merge_commit_sha="c"*40)
        main = {"ref":"refs/heads/main", "object":{"type":"commit","sha":"d"*40}}
        comparison = {"status":"ahead", "merge_base_commit":{"sha":"c"*40}}
        for field, value in (("state","open"), ("merged",False), ("merged_at",self.after), ("merge_commit_sha",self.base),
                             ("merge_commit_sha","invalid"), ("base",dict(pr["base"], sha=self.head)),
                             ("base",dict(pr["base"], ref="release")), ("head",dict(pr["head"], sha=self.base)),
                             ("head",dict(pr["head"], ref="other")), ("head",dict(pr["head"], repo={"full_name":"fork/mitos"}))):
            with self.subTest(field=field), patch.object(land, "get", return_value=dict(pr, **{field:value})), self.assertRaises(land.Stop):
                land.confirm_merged(req, {29: self.head})
        for outcome in (dict(comparison, status="diverged"), dict(comparison, merge_base_commit={"sha":self.base})):
            with patch.object(land, "get", side_effect=[pr, main, outcome]), self.assertRaises(land.Stop):
                land.confirm_merged(req, {29: self.head})
        with patch.object(land, "get", side_effect=[pr, main, comparison]) as api:
            self.assertTrue(land.confirm_merged(req, {29: self.head}))
            self.assertEqual(api.call_args.args, ("compare/" + "c"*40 + "..." + "d"*40 + "?per_page=1",))

    def test_response_reconciled_again_after_backoff(self):
        self.conn.getresponse.side_effect = [self.reply(503, b"{}")]
        def finish_merge(_):
            def landed(path, data):
                if path == "pulls/29":
                    data.update(state="closed", merged=True, merged_at=self.comment["created_at"], merge_commit_sha=self.head)
                elif path == "git/ref/heads/main":
                    data["object"]["sha"] = self.head
                return data
            self.transform = landed
        self.wait.side_effect = finish_merge
        with patch.object(report, "post") as notify:
            self.invoke(workflow=True)
        self.assertEqual(len(self.requests), 1)
        notify.assert_not_called()

    def test_early_actionable_failure_and_failed_notification_preserve_summary(self):
        (self.repo / "src.py").write_text("conflict\n")
        self.advance_main()
        log = self.root / "summary"
        with patch.dict(os.environ, GITHUB_STEP_SUMMARY=str(log)), patch.object(report, "post", side_effect=TimeoutError) as notify:
            with self.assertRaises(SystemExit):
                self.invoke(workflow=True)
        notify.assert_called_once()
        self.assertIn("local Git merge of the PR into main conflicts", log.read_text())
        self.assertIn("Resolve the conflicts", log.read_text())
        self.assertIn("notification could not be confirmed", log.read_text())
        self.assertEqual(self.requests, [])

    def test_refused_notification_names_only_its_http_status(self):
        (self.repo / "src.py").write_text("conflict\n")
        self.advance_main()
        log = self.root / "summary"
        refused = subprocess.CalledProcessError(1, "gh", stderr="gh: Resource not accessible by integration (HTTP 403)\nghs_secret ::error::")
        with patch.dict(os.environ, GITHUB_STEP_SUMMARY=str(log)), patch.object(report, "post", side_effect=refused):
            with self.assertRaises(SystemExit):
                self.invoke(workflow=True)
        self.assertIn("PR notification could not be confirmed (HTTP 403).", log.read_text())
        for fragment in ("ghs_", "::error", "Resource not accessible"):
            self.assertNotIn(fragment, log.read_text())

    def test_reporter_suppresses_hold_untrusted_event_and_duplicate(self):
        event_file = Path(self.env["GITHUB_EVENT_PATH"])
        with patch.dict(os.environ, RUNNER_TEMP=str(self.root), MINT_OUTCOME="failure"), patch.object(report, "post") as notify:
            event_file.write_text(json.dumps(self.event))
            self.rows.append(dict(self.comment, id=17, body="/hold"))
            report.report()
            self.rows.pop()
            bot = {"id":41898282, "type":"Bot", "login":"github-actions[bot]"}
            marker = "<!-- mitos-land-failure-121 -->"
            self.rows.append(dict(self.comment, id=17, body=marker, user=bot))
            report.report()
            self.rows.pop()
            self.event["sender"] = bot
            event_file.write_text(json.dumps(self.event))
            report.report()
            notify.assert_not_called()
            self.event["sender"] = self.user
            event_file.write_text(json.dumps(self.event))
            self.rows.append(dict(self.comment, id=17, body=marker))
            report.report()
            report.report()
            notify.assert_called_once()
            self.assertIn("mint", notify.call_args.args[1])

    def test_notice_requires_original_owner_event_and_trusted_marker(self):
        Path(self.env["GITHUB_EVENT_PATH"]).write_text(json.dumps(self.event))
        with patch.dict(os.environ, RUNNER_TEMP=str(self.root)), patch.object(report, "post") as notify:
            with patch.dict(os.environ, GITHUB_RUN_ID="123/elsewhere"), self.assertRaisesRegex(land.Stop, "invalid run ID"):
                report.report()
            failure = self.root / "land-command-failure"
            failure.write_text("withdrawn")
            with patch.object(land, "summary") as summary:
                report.report()
                summary.assert_not_called()
            (self.root / "land-command").mkdir()
            (self.root / "land-command" / "submitted").touch()
            self.rows = []
            report.report()
            notify.assert_not_called()
            impostor = {"id":42, "type":"Bot", "login":"github-actions[bot]"}
            self.rows = [self.comment, dict(self.comment, id=17, user=impostor, body="<!-- mitos-land-failure-121 -->")]
            report.report()
            notify.assert_called_once()

    def test_public_notice_transport_is_fixed_to_the_issue(self):
        with patch.object(subprocess, "run") as call:
            report.post(29, "Land stopped.")
        self.assertEqual(call.call_args.args[0], ["gh", "api", "--hostname", "github.com", "--method", "POST",
                         "--silent", "repos/kitimark/mitos/issues/29/comments", "--input", "-"])
        self.assertEqual(json.loads(call.call_args.kwargs["input"]), {"body":"Land stopped."})
        self.assertTrue(call.call_args.kwargs["check"])

    CLOSE = '{"state": "closed", "state_reason": "completed"}'

    def node(self, number, state="OPEN", repository=(land.REPO_ID, land.REPO)):
        return {"number": number, "state": state, "repository": {"databaseId": repository[0], "nameWithOwner": repository[1]}}

    def issue(self, number, state="open", **fields):
        return {"number": number, "state": state, "state_reason": "completed" if state == "closed" else None,
                "repository_url": land.API, **fields}

    def issue_log(self):
        return Path(os.environ["ISSUE_LOG"]).read_text().splitlines()

    def test_confirmed_merge_closes_each_open_linked_issue_of_this_repository(self):
        self.linked["nodes"] = [self.node(25), self.node(26, "CLOSED"), self.node(27, repository=(94, "contributor/mitos")),
                                self.node(28, repository=(94, land.REPO)), self.node(30, repository=(land.REPO_ID, "kitimark/other")),
                                self.node(31)]
        self.issues = {25: self.issue(25), 31: self.issue(31, "closed", state_reason="not_planned")}
        self.closes = {25: self.issue(25, "closed"), 31: self.issue(31, "closed")}
        def merged(path, data):
            if self.requests and path == "pulls/29":
                data.update(state="closed", merged=True, merged_at=self.comment["created_at"], merge_commit_sha=self.head)
            if self.requests and path == "git/ref/heads/main":
                data["object"]["sha"] = self.head
            return data
        self.transform = merged
        self.wait.side_effect = None
        pending = self.conn.getresponse.side_effect
        for name, replies in (("pending then merged", pending), ("no answer, merged on readback", [http.client.RemoteDisconnected()])):
            with self.subTest(outcome=name):
                self.requests.clear()
                self.calls.clear()
                self.conn.getresponse.side_effect = replies
                self.invoke()
                self.assertEqual(self.issue_log(), ["read", "merge", "close 25 " + self.CLOSE])
                self.assertEqual([path for _, path in self.calls if re.fullmatch(r"issues/[0-9]+", path)], ["issues/25", "issues/31"])

    def test_no_linked_issue_closes_without_a_confirmed_merge(self):
        self.linked["nodes"] = [self.node(25)]
        self.issues, self.closes = {25: self.issue(25)}, {25: self.issue(25, "closed")}
        self.wait.side_effect = None
        def unconfirmed(path, data):
            if self.requests and path == "pulls/29":
                data.update(state="closed", merged=False)
            return data
        for name, replies, buckets in (
                ("refused", [self.reply(403, b'{"message":"Resource not accessible by integration"}')], ["pass"]),
                ("unknown", [http.client.RemoteDisconnected() for _ in range(3)], ["pass"]),
                ("failed", [self.reply(202, json.dumps(self.pending(self.head)).encode()) for _ in range(2)], ["pass"]),
                ("three 5xx", [self.reply(503, b"{}") for _ in range(3)], ["pass"]),
                ("unconfirmed", [self.reply(503, b"{}")], ["pass"]),
                ("checks", [], ["fail"])):
            with self.subTest(outcome=name):
                self.requests.clear()
                self.calls.clear()
                self.conn.getresponse.side_effect = replies
                self.results = [{"status": "failed", "details": {"message": "Merge failed."}}] * 2 if name == "failed" else []
                self.buckets = buckets
                self.transform = unconfirmed if name == "unconfirmed" else lambda path, data: data
                with self.assertRaises(land.Stop):
                    self.invoke()
                self.assertEqual(len(self.requests), len(replies))
                self.assertEqual([line for line in self.issue_log() if line.startswith("close")], [])
                self.assertFalse([path for _, path in self.calls if re.fullmatch(r"issues/[0-9]+", path)])

    def test_a_failed_close_leaves_a_warning_and_the_land_succeeds(self):
        other = "https://api.github.com/repos/kitimark/other"
        cases = {
            40: (None, self.issue(40, "closed")),
            41: (dict(self.issue(41), number=99), self.issue(41, "closed")),
            42: (self.issue(42, repository_url=other), self.issue(42, "closed")),
            43: (self.issue(43, pull_request={"url": land.API + "/pulls/43"}), self.issue(43, "closed")),
            44: (self.issue(44), None),
            45: (self.issue(45), "not json"),
            46: (self.issue(46), dict(self.issue(46, "closed"), number=99)),
            47: (self.issue(47), self.issue(47, "closed", repository_url=other)),
            48: (self.issue(48), self.issue(48, "closed", pull_request={"url": land.API + "/pulls/48"})),
            49: (self.issue(49), self.issue(49)),
            50: (self.issue(50), self.issue(50, "closed", state_reason="not_planned")),
            51: (self.issue(51), self.issue(51, state_reason="completed")),
            52: (self.issue(52), self.issue(52, "closed")),
            53: (self.issue(53), self.issue(53, "closed")),
        }
        self.linked["nodes"] = [self.node(number) for number in cases]
        self.issues = {number: issue for number, (issue, _) in cases.items() if issue}
        self.closes = {number: reply for number, (_, reply) in cases.items() if reply}
        self.closes["52.fail"] = ""
        log = self.root / "summary"
        out = io.StringIO()
        with patch.dict(os.environ, GITHUB_STEP_SUMMARY=str(log)), patch.object(report, "post") as notify, redirect_stdout(out):
            self.invoke(workflow=True)
        notify.assert_not_called()
        self.assertEqual(len(self.requests), 1)
        self.assertEqual(self.issue_log(), ["read", "merge", *(f"close {n} {self.CLOSE}" for n in range(44, 54))])
        warnings = [f"Land merged PR 29 but could not close issue #{n}. Close it by hand." for n in range(40, 53)]
        self.assertEqual(log.read_text(), "".join(line + "\n\n" for line in warnings))
        self.assertEqual([line for line in out.getvalue().splitlines() if line.startswith("::")],
                         ["::warning::" + line for line in warnings])

    def test_an_unreadable_link_list_leaves_a_warning_and_the_land_succeeds(self):
        self.issues, self.closes = {25: self.issue(25)}, {25: self.issue(25, "closed")}
        page = {"pageInfo": {"hasNextPage": False}, "nodes": [self.node(25)]}
        log = self.root / "summary"
        failed = Path(os.environ["LINKED"] + ".fail")
        for linked, fails in ((None, False), ("not json", False), ('{"data": null}', False), (page, True),
                              (dict(page, pageInfo={"hasNextPage": True}), False),
                              (dict(page, nodes=[dict(self.node(25), number="25")]), False),
                              (dict(page, nodes=[dict(self.node(25), number=0)]), False),
                              (dict(page, nodes=[dict(self.node(25), state="MERGED")]), False), (dict(page, nodes=[None]), False)):
            with self.subTest(linked=linked, fails=fails):
                self.requests.clear()
                self.linked = linked
                if fails:
                    failed.touch()
                else:
                    failed.unlink(missing_ok=True)
                log.write_text("")
                with patch.dict(os.environ, GITHUB_STEP_SUMMARY=str(log)), patch.object(report, "post") as notify:
                    self.invoke(workflow=True)
                notify.assert_not_called()
                self.assertEqual(len(self.requests), 1)
                self.assertEqual(self.issue_log(), ["read", "merge"])
                self.assertEqual(log.read_text(), "Land merged PR 29 but could not read the issues it closes. Close them by hand.\n\n")

    def pending(self, sha, **changes):
        return {"status": "pending", "details": {"message": "Merge request enqueued.", "uuid": UUID, "merge_method": "squash",
                                                 "merge_action": "direct_merge", "expected_head_sha": sha, "bypass_rules": False, **changes}}

    def stopped(self):
        log = self.root / "summary"
        with patch.dict(os.environ, GITHUB_STEP_SUMMARY=str(log)), patch.object(report, "post") as notify, self.assertRaises(SystemExit):
            self.invoke(workflow=True)
        notify.assert_called_once()
        return notify.call_args.args[1], log.read_text()

    def stack(self, *rows):
        self.stacks = [{"number": 969, "pull_requests": [{"number": n, "state": s} for n, s in rows]}]

    def test_merge_request_is_one_exact_pinned_put(self):
        self.invoke()
        self.assertEqual(self.requests, [("PUT", f"/repos/{land.REPO}/pulls/29/merge-async",
                                          {"sha": self.head, "merge_method": "squash", "merge_action": "direct_merge", "bypass_rules": False,
                                           "commit_title": "Implement feature (#29)", "commit_message": "Closes #25"})])
        self.assertEqual(self.conn.request.call_args.kwargs["headers"]["X-GitHub-Api-Version"], "2026-03-10")
        self.assertEqual([p for _, p in self.calls if "merge-async" in p], [f"pulls/29/merge-async/{UUID}"])

    def test_pending_request_is_polled_until_merged(self):
        self.wait.side_effect = None
        self.results = [self.pending(self.head), self.pending(self.head)]
        self.invoke()
        self.assertEqual(len(self.requests), 1)
        self.assertEqual([c.args[0] for c in self.wait.call_args_list], [5, 5])

    def test_pending_request_of_other_options_is_not_adopted(self):
        for change in ({"expected_head_sha": "f" * 40}, {"merge_method": "rebase"}, {"merge_action": "merge_queue"},
                       {"bypass_rules": True}, {"uuid": "../x"}, {"uuid": UUID + "/../../issues/1"}):
            with self.subTest(change=change):
                self.requests.clear()
                self.calls.clear()
                self.conn.getresponse.side_effect = [self.reply(409, json.dumps(self.pending(self.head, **change)).encode())]
                with self.assertRaisesRegex(land.Stop, "other options"):
                    self.invoke()
                self.assertFalse([p for _, p in self.calls if "merge-async" in p])

    def test_a_ci_run_still_going_on_the_head_keeps_land_waiting(self):
        self.active = {self.head}
        def finish(_):
            self.assertEqual(self.requests, [])
            self.active.clear()
        self.wait.side_effect = finish
        self.invoke()
        self.assertEqual(len(self.requests), 1)
        self.wait.assert_called_once_with(20)

    def red_gate(self, code=1):
        """gh pr checks lists a red gate and exits as gh does for a failed check."""
        self.buckets = ["fail"]
        self.cli.write_text(self.cli.read_text() + f"exit {code}\n")

    def test_a_red_gate_of_an_older_run_waits_for_the_newer_run(self):
        self.red_gate()
        self.active = {self.head}
        def finish(_):
            self.assertEqual(self.requests, [])
            self.active.clear()
            Path(os.environ["CHECKS"]).write_text('[{"name":"gate","bucket":"pass","state":"SUCCESS"}]')
            self.cli.write_text(self.cli.read_text().removesuffix("exit 1\n"))
        self.wait.side_effect = finish
        with patch.object(land, "auto_merge", side_effect=AssertionError("standalone")):
            self.stacks = [{"number": 7, "pull_requests": [{"number": 29, "state": "open"}]}]
            self.invoke()
        self.assertEqual(len(self.requests), 1)

    def test_a_late_red_gate_of_an_older_run_does_not_overrule_the_newest_run(self):
        self.red_gate()
        self.twin = True
        self.invoke()
        self.assertEqual(len(self.requests), 1)

    def test_a_red_gate_stops_unless_the_newest_of_two_runs_passed(self):
        self.red_gate()
        gate = lambda *ends: {"total_count": len(ends), "jobs": [{"name": "gate", "conclusion": end} for end in ends]}
        for twin, jobs, reason in ((False, self.jobs, "did not pass"), (True, gate("failure"), "did not pass"),
                                   (True, gate("cancelled"), "did not pass"), (True, gate("skipped"), "did not pass"),
                                   (True, gate(), "did not pass"), (True, gate("success", "failure"), "did not pass"),
                                   (True, dict(gate("success"), total_count=2), "unreadable ci jobs"),
                                   (True, {"message": "x"}, "unreadable ci jobs")):
            with self.subTest(twin=twin, jobs=jobs):
                self.twin, self.jobs = twin, jobs
                with self.assertRaisesRegex(land.Stop, reason):
                    self.invoke()
                self.assertEqual(self.requests, [])

    def test_another_red_required_check_stops_beside_a_green_newest_run(self):
        self.twin = True
        def checks(*_, **__):
            Path(os.environ["CHECKS"]).write_text('[{"name":"other","bucket":"fail","state":"FAILURE"}]')
        with patch.object(land, "command", side_effect=checks), self.assertRaisesRegex(land.Stop, "did not pass"):
            self.invoke()
        self.assertEqual(self.requests, [])

    def test_unreadable_ci_runs_stop(self):
        for runs in ({"total_count": 2, "workflow_runs": [{"head_sha": "x", "status": "completed"}]},
                     {"total_count": 1, "workflow_runs": [{"head_sha": "f" * 40, "status": "completed"}]},
                     {"total_count": 1, "workflow_runs": [{"status": "unknown"}]}, {"message": "x"}):
            with self.subTest(runs=runs):
                self.requests.clear()
                self.transform = lambda path, data, runs=runs: runs if path.startswith("actions/workflows/ci.yml/runs?") else data
                with self.assertRaisesRegex(land.Stop, "unreadable ci runs"):
                    self.invoke()
                self.assertEqual(self.requests, [])

    def test_failed_request_with_nothing_changed_is_asked_once_more(self):
        self.wait.side_effect = None
        self.results = [{"status": "failed", "details": {"message": "Required status check \"gate\" is expected."}}]
        self.invoke()
        self.assertEqual(len(self.requests), 2)
        self.assertEqual(self.requests[0], self.requests[1])

    def test_retry_waits_for_a_ci_run_to_settle_and_rechecks_everything(self):
        self.results = [{"status": "failed", "details": {"message": "m"}}]
        def run_goes_on(path, data):
            if path == f"pulls/29/merge-async/{UUID}" and data["status"] == "failed":
                self.active = {self.head}
            return data
        self.transform = run_goes_on
        waits = []
        def wait(seconds):
            waits.append(seconds)
            if seconds == 20:
                self.active.clear()
        self.wait.side_effect = wait
        self.invoke()
        self.assertEqual(len(self.requests), 2)
        self.assertIn(20, waits)
        for name, change in (("hold", lambda: self.rows.append(dict(self.comment, id=17, body="/hold"))),
                             ("main", self.advance_main),
                             ("ci", lambda: Path(os.environ["CHECKS"]).write_text('[{"name":"gate","bucket":"fail","state":"COMPLETED"}]'))):
            with self.subTest(change=name):
                self.setUp()
                self.results = [{"status": "failed", "details": {"message": "m"}}]
                self.active = set()
                def changed(path, data, change=change):
                    if path == f"pulls/29/merge-async/{UUID}" and data["status"] == "failed":
                        change()
                    return data
                self.transform = changed
                self.wait.side_effect = None
                with self.assertRaises(land.Stop):
                    self.invoke()
                self.assertEqual(len(self.requests), 1)

    def test_checks_that_never_settle_after_a_refusal_stop(self):
        self.results = [{"status": "failed", "details": {"message": "m"}}]
        def run_goes_on(path, data):
            if path == f"pulls/29/merge-async/{UUID}":
                self.active = {self.head}
            return data
        self.transform = run_goes_on
        self.wait.side_effect = None
        clock = iter(range(0, 100000, 100))
        with patch.object(land, "monotonic", lambda: next(clock)):
            with self.assertRaisesRegex(land.Stop, "did not settle within ten minutes"):
                self.invoke()
        self.assertEqual(len(self.requests), 1)

    def test_already_merged_answer_still_needs_the_readback(self):
        self.wait.side_effect = None
        self.conn.getresponse.side_effect = [self.reply(200, json.dumps({"status": "merged", "details": {"message": "m", "sha": self.head}}).encode())]
        with self.assertRaisesRegex(land.Stop, "still reads open"):
            self.invoke()
        self.assertEqual(len(self.requests), 1)
        self.assertEqual([c.args[0] for c in self.wait.call_args_list], [5, 5])

    def test_refused_answer_stops_without_a_second_put(self):
        for status in (400, 403, 404, 422):
            with self.subTest(status=status):
                self.requests.clear()
                self.conn.getresponse.side_effect = [self.reply(status, b'{"status":"failed","details":{"message":"x"}}')]
                with self.assertRaisesRegex(land.Stop, f"HTTP {status}"):
                    self.invoke()
                self.assertEqual(len(self.requests), 1)

    def test_transient_answer_repeats_the_same_put_after_fresh_checks(self):
        self.wait.side_effect = None
        self.conn.getresponse.side_effect = [self.reply(502, b"{}"), self.reply(409, json.dumps(self.pending(self.head)).encode())]
        self.invoke()
        self.assertEqual(len(self.requests), 2)
        self.assertEqual(self.requests[0], self.requests[1])
        self.assertEqual([c.args[0] for c in self.wait.call_args_list], [2])
        for name, change in (("hold", lambda: self.rows.append(dict(self.comment, id=17, body="/hold"))),
                             ("head", lambda: self.git("update-ref", f"refs/heads/{SOURCE}", self.base)),
                             ("main", self.advance_main),
                             ("below", lambda: self.stack((27, "open"), (29, "open"))),
                             ("ci", lambda: Path(os.environ["CHECKS"]).write_text('[{"name":"gate","bucket":"fail","state":"COMPLETED"}]'))):
            with self.subTest(change=name):
                self.setUp()
                self.wait.side_effect = lambda _, change=change: change()
                self.conn.getresponse.side_effect = [self.reply(502, b"{}")]
                with self.assertRaises(land.Stop):
                    self.invoke()
                self.assertEqual(len(self.requests), 1)

    def test_three_transient_answers_stop_unknown_once(self):
        self.wait.side_effect = None
        self.conn.getresponse.side_effect = [self.reply(503, b"{invalid"), self.reply(504, b'{"status":"::error::x"}'),
                                             http.client.RemoteDisconnected()]
        out = io.StringIO()
        with redirect_stdout(out):
            body, log = self.stopped()
        self.assertEqual(len(self.requests), 3)
        self.assertEqual([c.args[0] for c in self.wait.call_args_list], [2, 4])
        self.assertIn("outcome could not be confirmed", body)
        for fragment in ("::error", "{invalid"):
            self.assertNotIn(fragment, log + body + out.getvalue())

    def test_failed_request_reports_refused(self):
        self.results = [{"status": "failed", "details": {"message": "::error::x ghs_y https://example.test"}}] * 2
        body, log = self.stopped()
        self.assertEqual(len(self.requests), 2)
        self.assertIn("GitHub did not merge the PR", body)
        for fragment in ("::error", "ghs_", "example.test"):
            self.assertNotIn(fragment, body + log)

    def test_failed_request_after_a_push_reports_moved(self):
        self.results = [{"status": "failed", "details": {"message": "head moved"}}]
        def pushed(path, data):
            if self.requests and path == "pulls/29":
                data["head"]["sha"] = self.base
            return data
        self.transform = pushed
        body, _ = self.stopped()
        self.assertIn("branch changed after /land", body)

    def test_request_pending_past_five_minutes_stops_unknown(self):
        self.wait.side_effect = None
        self.results = [self.pending(self.head)] * 3
        clock = iter(range(0, 10000, 100))
        with patch.object(land, "monotonic", lambda: next(clock)):
            body, log = self.stopped()
        self.assertIn("still pending after five minutes", log)
        self.assertIn("outcome could not be confirmed", body)

    def test_unexpected_request_result_stops_unknown(self):
        self.results = [{"status": "enqueued", "details": {"message": "m"}}]
        body, log = self.stopped()
        self.assertIn("unexpected merge request result", log)
        self.assertIn("outcome could not be confirmed", body)

    def test_readback_lag_is_read_again(self):
        self.wait.side_effect = None
        reads = []
        def lag(path, data):
            if path == "pulls/29" and self.merged_sha and not reads:
                reads.append(path)
                data.update(state="open", merged=False, merged_at=None, merge_commit_sha=None)
            return data
        self.transform = lag
        self.invoke()
        self.assertEqual([c.args[0] for c in self.wait.call_args_list], [5])

    def test_last_open_pr_of_a_stack_is_replayed_and_merged(self):
        self.advance_main()
        self.stack((27, "closed"), (29, "open"), (30, "closed"))
        self.buckets = ["approval"]
        self.wait.side_effect = lambda _: Path(os.environ["CHECKS"]).write_text('[{"name":"gate","bucket":"pass","state":"SUCCESS"}]')
        self.invoke()
        self.assertEqual(len(self.pushes), 1)
        self.assertEqual(self.requests[0][2]["sha"], self.tip(SOURCE))

    def test_unreadable_stack_stops(self):
        for stacks in ([{"number": 1, "pull_requests": [{"number": 28, "state": "open"}]}],
                       [{"number": 1, "pull_requests": [{"number": 29, "state": "merged"}]}],
                       [{"number": 1, "pull_requests": [{"number": 29, "state": "open"}]}, {"number": 2, "pull_requests": [{"number": 29, "state": "open"}]}],
                       {"message": "x"}):
            with self.subTest(stacks=stacks):
                self.requests.clear()
                self.stacks = stacks
                with self.assertRaisesRegex(land.Stop, "unreadable PR stack"):
                    self.invoke()
                self.assertEqual(self.requests, [])

    def test_rebase_pushed_during_land_wins_the_lease_and_reports_moved(self):
        self.advance_main()
        self.before_push = lambda *_: self.git("update-ref", f"refs/heads/{SOURCE}", self.base, self.head)
        body, log = self.stopped()
        self.assertIn("branch changed after /land", body)
        self.assertIn("lease kept it", log)
        self.assertEqual(self.requests, [])
        self.assertEqual(self.tip(SOURCE), self.base)

    def test_push_at_or_after_land_reports_moved(self):
        self.after = self.comment["created_at"]
        body, _ = self.stopped()
        self.assertIn("branch changed after /land", body)
        self.assertEqual((self.pushes, self.requests), ([], []))

    def push_later(self):
        later = self.git("commit-tree", self.tip(self.head + "^{tree}"), "-p", self.head, "-m", "later head")
        self.git("update-ref", f"refs/heads/{SOURCE}", later)
        return later

    def test_push_during_auto_merge_disables_it_and_reports_moved(self):
        self.fake_auto()
        def push_once(_):
            self.assertEqual(self.wait.call_count, 1)
            self.push_later()
        self.wait.side_effect = push_once
        body, _ = self.stopped()
        self.assertIn("branch changed after /land", body)
        self.assertEqual((len(self.changes), self.changes[-1], self.auto, self.requests), (2, None, None, []))

    def test_lagging_pr_head_during_auto_merge_is_no_push(self):
        self.fake_auto()
        def lag(path, data):
            if path == "pulls/29" and self.wait.call_count == 1 and not self.merged_sha:
                data["head"]["sha"] = "d" * 40
            return data
        self.transform = lag
        self.wait.side_effect = lambda _: self.wait.call_count == 2 and setattr(self, "merged_sha", self.head)
        self.invoke()
        self.assertEqual((self.wait.call_count, len(self.changes)), (2, 1))

    def test_merge_of_a_later_head_before_the_next_poll_is_reported_as_merged(self):
        self.fake_auto()
        def push_and_merge(_):
            self.merged_sha = self.push_later()
        self.wait.side_effect = push_and_merge
        self.invoke()
        self.assertNotEqual(self.merged_sha, self.head)
        self.assertEqual([pr["head"]["sha"] for pr in self.changes], [self.head])
        self.assertEqual(self.requests, [])

    def test_move_before_auto_enable_still_stops(self):
        self.fake_auto()
        def move(_):
            self.git("update-ref", f"refs/heads/{SOURCE}", self.base)
            return []
        with patch.object(land, "closing_issues", move), self.assertRaises(land.Stop):
            self.invoke()
        self.assertEqual((self.changes, self.requests), ([], []))

    def test_every_stop_notice_has_advice(self):
        tree = ast.parse(Path(land.__file__).read_text())
        notices = {call.args[1].value for call in ast.walk(tree) if isinstance(call, ast.Call)
                   and getattr(call.func, "id", None) == "Stop" and len(call.args) == 2 and isinstance(call.args[1], ast.Constant)}
        self.assertEqual(notices - set(report.ADVICE), {"withdrawn"})
        self.assertLessEqual({"prepare", "mint", "publish", "merge", "unknown", "moved", "stack", "refused"}, set(report.ADVICE))

    def test_only_diagnosed_notices_survive_a_submission(self):
        for notice, expected in (("moved", "moved"), ("refused", "refused"), ("stack", "unknown"), ("checks", "unknown"),
                                 ("merge", "unknown"), ("withdrawn", "unknown")):
            with self.subTest(notice=notice):
                with self.root.joinpath("event.json").open("w") as out:
                    json.dump(self.event, out)
                tmp = self.root / f"t-{notice}"
                (tmp / "land-command").mkdir(parents=True)
                (tmp / "land-command" / "submitted").touch()
                (tmp / "land-command-failure").write_text(notice)
                self.rows = [self.comment] + ([dict(self.comment, id=17, body="/hold")] if notice == "withdrawn" else [])
                with patch.dict(os.environ, RUNNER_TEMP=str(tmp)), patch.object(report, "post") as notify:
                    report.report()
                self.assertTrue(notify.call_args.args[1].startswith("Land stopped. " + report.ADVICE[expected]))

    def test_workflow(self):
        wf = workflow_tree.load(land.ROOT / ".github/workflows/land-command.yml")
        self.assertEqual(wf["on"], {"issue_comment":{"types":["created"]},
                                    "workflow_run":{"workflows":["Land review"], "types":["completed"]}})
        # GitHub runs a PR's own copy of this one, so main's copy must not hold anything worth taking.
        self.assertEqual(workflow_tree.load(land.ROOT / ".github/workflows/land-review.yml"), {
            "name": "Land review", "run-name": "Land PR ${{ github.event.pull_request.number }} review ${{ github.event.review.id "
                "}}${{ contains(github.event.review.body, '/land') && ' /land' || '' "
                "}}${{ contains(github.event.review.body, '/hold') && ' /hold' || '' }}",
            "on": {"pull_request_review": {"types": ["submitted"]}}, "permissions": {},
            "jobs": {"wake": {"if": "github.event_name != 'pull_request_review'", "runs-on": "ubuntu-24.04",
                              "timeout-minutes": "1", "steps": [{"run": "true"}]}}})
        self.assertEqual(wf["permissions"], {})
        self.assertEqual(set(wf["jobs"]), {"land", "mark", "unmark", "hold"})
        job = wf["jobs"]["land"]
        self.assertEqual(job["concurrency"], {"group":"land-owner-commands", "queue":"max"})
        # After the wait a merge may poll for 5 minutes, let the checks settle for 10 and poll again. A job
        # that GitHub kills could leave auto-merge enabled and posts no comment.
        self.assertGreaterEqual(int(job["timeout-minutes"]), land.WAIT_MINUTES + 5 + 10 + 5)
        for guard in ("github.actor_id == '31288625'", "github.run_attempt == 1", "github.ref == 'refs/heads/main'"):
            self.assertIn(guard, job["if"])
        self.assertEqual(job["permissions"], {"contents":"write","pull-requests":"write","issues":"write","actions":"read","checks":"read"})
        self.assertEqual(job["environment"], "trusted")
        self.assertEqual(job["steps"][0]["with"], {"ref":"${{ github.sha }}", "persist-credentials":"false"})
        self.assertEqual(job["steps"][1], {
            "name": "Show that the turn started", "continue-on-error": "true", "timeout-minutes": "1",
            "env": {"GH_TOKEN": "${{ github.token }}"}, "run": "python3 -IB .github/scripts/land-command/label.py now"})
        self.assertEqual(job["steps"][2]["run"], "python3 -IB .github/scripts/land-command/land.py prepare")
        app = next(step["with"] for step in job["steps"] if step.get("id") == "app")
        self.assertEqual({key: value for key, value in app.items() if key.startswith("permission-")},
                         {"permission-contents": "write", "permission-workflows": "write"})
        for name in ("mark", "unmark", "hold"):
            job = wf["jobs"][name]
            self.assertEqual(job["permissions"], {"contents": "read", "pull-requests": "write", "actions": "read"})
            self.assertFalse({"environment", "concurrency"} & set(job))
            self.assertNotIn("secrets.", json.dumps(job))
            self.assertEqual(job["steps"][-1]["run"], f"python3 -IB .github/scripts/land-command/label.py {name}")
        self.assertEqual(wf["jobs"]["unmark"]["needs"], ["mark", "land"])
        self.assertEqual(workflow_tree.load(land.ROOT / ".github/workflows/land-conflict.yml"), {
            "name": "Land conflict", "on": {"pull_request_target": {"types": ["synchronize"]}}, "permissions": {},
            "jobs": {"pushed": {
                "if": "github.repository == 'kitimark/mitos' && github.repository_id == '1448527965' && "
                      "contains(github.event.pull_request.labels.*.name, 'conflict')",
                "runs-on": "ubuntu-24.04", "timeout-minutes": "10",
                "permissions": {"contents": "read", "pull-requests": "write"},
                "steps": [
                    {"uses": "actions/checkout@11d5960a326750d5838078e36cf38b85af677262",
                     "with": {"ref": "refs/heads/main", "persist-credentials": "false"}},
                    {"name": "Remove the label if the PR merges cleanly", "env": {"GH_TOKEN": "${{ github.token }}"},
                     "run": "python3 -IB .github/scripts/land-command/label.py pushed"}]}}})
        self.assertEqual(workflow_tree.load(land.ROOT / ".github/workflows/land-moved.yml"), {
            "name": "Land moved", "on": {"pull_request_target": {"types": ["synchronize"]}}, "permissions": {},
            "jobs": {"cancel": {
                "if": "github.repository == 'kitimark/mitos' && github.repository_id == '1448527965' && "
                      "(contains(github.event.pull_request.labels.*.name, 'landing:queue') || "
                      "contains(github.event.pull_request.labels.*.name, 'landing:now'))",
                "concurrency": {"group": "land-moved", "queue": "max"},
                "runs-on": "ubuntu-24.04", "timeout-minutes": "10",
                "permissions": {"contents": "read", "pull-requests": "write", "actions": "write"},
                "steps": [
                    {"uses": "actions/checkout@11d5960a326750d5838078e36cf38b85af677262",
                     "with": {"ref": "refs/heads/main", "persist-credentials": "false"}},
                    {"name": "Cancel the waiting Land run", "env": {"GH_TOKEN": "${{ github.token }}"},
                     "run": "python3 -IB .github/scripts/land-command/moved.py"}]}}})


class StackCommand(OwnerCommand):
    """/land on PR 29 of stack 969, whose open PRs are 27 (spec/low, on main), 29 (SOURCE, on 27)
    and 30 (spec/high, on 29), all of this repository."""

    BRANCHES = {27: "spec/low", 29: SOURCE, 30: "spec/high"}

    def setUp(self):
        super().setUp()
        for number, below, name in ((27, self.base, "low.txt"), (29, "spec/low", "src.py"), (30, SOURCE, "high.txt")):
            self.git("checkout", "-qB", self.BRANCHES[number], below)
            (self.repo / name).write_text(f"PR {number}\n")
            self.git("add", ".")
            self.git("commit", "-qm", f"Work of PR {number}")
        self.git("checkout", "-q", "main")
        self.head = self.tip(SOURCE)
        self.order = [27, 29, 30]
        self.stack(*((n, "open") for n in self.order))
        self.bodies = {27: "Closes #21", 29: "Closes #25", 30: ""}
        self.other_rows = {}
        self.merged = {}
        self.merge_only = None
        self.autos = {}

    def heads(self):
        return {n: self.tip(branch) for n, branch in self.BRANCHES.items()}

    def local_transport(self, local, token, *args):
        if args[0] == "fetch":
            for number, branch in self.BRANCHES.items():
                self.git("update-ref", f"refs/pull/{number}/head", self.tip(branch))
        return super().local_transport(local, token, *args)

    def github_merges(self):
        scope = self.order[:self.order.index(29) + 1]
        for number in scope[:self.merge_only or len(scope)]:
            tree = self.tip(self.BRANCHES[number] + "^{tree}")
            sha = self.git("commit-tree", tree, "-p", self.tip("main"), "-m", f"PR {number} (#{number})")
            self.git("update-ref", "refs/heads/main", sha)
            self.merged[number] = sha

    def get(self, path, repository=land.REPO, *, pages=False):
        branch_of = {quote(branch, safe="/"): branch for branch in self.BRANCHES.values()}
        if (m := re.fullmatch(r"pulls/([0-9]+)", path)) and int(m[1]) in self.BRANCHES:
            self.calls.append((repository, path))
            number = int(m[1])
            at = self.order.index(number) if number in self.order else 0
            data = {"number": number, "state": "open", "merged": False, "merged_at": None, "merge_commit_sha": None,
                    "draft": False, "title": "Implement feature" if number == 29 else f"PR {number}", "body": self.bodies[number],
                    "base": {"ref": "main" if at == 0 else self.BRANCHES[self.order[at - 1]], "repo": self.event["repository"], "sha": self.base},
                    "head": {"ref": self.BRANCHES[number], "repo": self.event["repository"], "sha": self.tip(self.BRANCHES[number])},
                    "labels": [], "stack": {"number": 969}, "auto_merge": self.autos.get(number), "node_id": f"PR_{number}"}
            if number in self.merged:
                data.update(state="closed", merged=True, merged_at=self.comment["created_at"], merge_commit_sha=self.merged[number])
            return self.transform(path, data)
        if (m := re.fullmatch(r"activity\?ref=refs%2Fheads%2F(.+)&direction=desc&per_page=1", path)) and m[1] != "spec%2Ftopic%2315":
            self.calls.append((repository, path))
            branch = m[1].replace("%2F", "/")
            return self.transform(path, [{"ref": "refs/heads/" + branch, "after": self.tip(branch), "timestamp": self.after}])
        if (m := re.fullmatch(r"git/ref/heads/(.+)", path)) and m[1] in branch_of and branch_of[m[1]] != SOURCE:
            self.calls.append((repository, path))
            return self.transform(path, {"ref": "refs/heads/" + branch_of[m[1]], "object": {"type": "commit", "sha": self.tip(branch_of[m[1]])}})
        if (m := re.fullmatch(r"issues/([0-9]+)/comments\?since=.*", path)) and int(m[1]) != 29:
            self.calls.append((repository, path))
            return self.transform(path, self.other_rows.get(int(m[1]), []))
        if path == f"pulls/29/merge-async/{UUID}":
            self.calls.append((repository, path))
            response = self.results.pop(0) if self.results else {"status": "merged", "details": {"message": "m", "sha": self.requests[-1][2]["sha"]}}
            if response["status"] == "merged":
                self.github_merges()
            return self.transform(path, response)
        if m := re.fullmatch(r"compare/([0-9a-f]{40})\.\.\.([0-9a-f]{40})\?per_page=1", path):
            self.calls.append((repository, path))
            older, newer = m[1], m[2]
            ahead = subprocess.run(["git", "-C", self.repo, "merge-base", "--is-ancestor", older, newer]).returncode == 0
            return {"status": "ahead" if ahead and older != newer else "diverged",
                    "merge_base_commit": {"sha": self.git("merge-base", older, newer)}}
        return super().get(path, repository, pages=pages)

    def test_top_of_an_up_to_date_stack_merges_its_downstack_with_one_request(self):
        self.order = [27, 29]
        self.stack((27, "open"), (29, "open"))
        heads = self.heads()
        self.invoke()
        self.assertEqual(self.pushes, [])
        self.assertEqual(self.requests, [("PUT", f"/repos/{land.REPO}/pulls/29/merge-async",
                                          {"sha": heads[29], "merge_method": "squash", "merge_action": "direct_merge", "bypass_rules": False,
                                           "commit_title": "Implement feature (#29)", "commit_message": "Closes #25"})])
        self.assertEqual(list(self.merged), [27, 29])
        self.assertTrue(any(path.startswith("issues/27/comments") for _, path in self.calls))

    def test_middle_of_a_stack_merges_the_prs_below_it_and_leaves_the_one_above(self):
        heads = self.heads()
        self.invoke()
        self.assertEqual(self.pushes, [])
        self.assertEqual([r[2]["sha"] for r in self.requests], [heads[29]])
        self.assertEqual(list(self.merged), [27, 29])
        self.assertEqual(self.tip("spec/high"), heads[30])

    def test_bottom_of_a_stack_merges_alone(self):
        self.order = [29, 30]
        self.stack((29, "open"), (30, "open"))
        self.git("update-ref", f"refs/heads/{SOURCE}", self.git("commit-tree", self.tip(SOURCE + "^{tree}"), "-p", self.base, "-m", "PR 29"))
        self.git("update-ref", "refs/heads/spec/high", self.git("commit-tree", self.tip("spec/high^{tree}"), "-p", self.tip(SOURCE), "-m", "PR 30"))
        self.invoke()
        self.assertEqual((len(self.requests), self.pushes), (1, []))
        self.assertEqual(list(self.merged), [29])

    def test_behind_stack_is_replayed_whole_with_one_atomic_leased_push(self):
        old = self.heads()
        self.advance_main()
        self.invoke()
        new = self.heads()
        self.assertEqual(len(self.pushes), 1)
        push = self.pushes[0]
        self.assertIn("--atomic", push)
        for number, branch in self.BRANCHES.items():
            self.assertIn(f"--force-with-lease=refs/heads/{branch}:{old[number]}", push)
            self.assertIn(f"{new[number]}:refs/heads/{branch}", push)
        self.assertEqual(self.tip(new[27] + "^"), self.base)
        self.assertEqual(self.tip(new[29] + "^"), new[27])
        self.assertEqual(self.tip(new[30] + "^"), new[29])
        for number, below, name in ((27, self.base, "low.txt"), (29, new[27], "src.py"), (30, new[29], "high.txt")):
            self.assertEqual(self.git("diff", "--name-only", below, new[number]), name)
        self.assertEqual(self.git("log", "-1", "--format=%s", new[27]), "PR 27 (#27)")
        self.assertEqual([r[2]["sha"] for r in self.requests], [new[29]])
        self.assertEqual(list(self.merged), [27, 29])

    def test_stack_whose_pr_below_moved_replays_only_from_there(self):
        old = self.heads()
        self.git("checkout", "-q", "spec/low")
        (self.repo / "low.txt").write_text("PR 27, fixed\n")
        self.git("commit", "-qam", "Fix PR 27")
        self.git("checkout", "-q", "main")
        moved = self.tip("spec/low")
        self.invoke()
        new = self.heads()
        self.assertEqual(new[27], moved)
        self.assertEqual(self.tip(new[29] + "^"), moved)
        self.assertEqual(self.tip(new[30] + "^"), new[29])
        self.assertEqual(self.git("show", f"{new[30]}:low.txt"), "PR 27, fixed")
        self.assertNotIn(f"--force-with-lease=refs/heads/spec/low:{old[27]}", self.pushes[0])

    def test_leftover_auto_merge_goes_off_on_every_open_pr_of_the_stack_and_a_persons_stays(self):
        manual = {"merge_method": "squash", "enabled_by": self.user}
        self.autos = {27: manual, 29: self.LEFTOVER, 30: self.LEFTOVER}
        self.advance_main()
        self.before_push = lambda *_: self.assertEqual(self.autos, {27: manual})
        with patch.object(land, "change_auto_merge", side_effect=lambda node: self.autos.pop(int(node[3:]))) as change:
            self.invoke()
        self.assertEqual([call.args for call in change.call_args_list], [("PR_29",), ("PR_30",)])
        self.assertEqual((len(self.pushes), list(self.merged)), (1, [27, 29]))

    def test_leftover_that_stays_on_above_the_scope_stops(self):
        self.autos = {30: self.LEFTOVER}
        with patch.object(land, "change_auto_merge", side_effect=land.Stop("refused")):
            with self.assertRaisesRegex(land.Stop, "PR #30 is still on"):
                self.invoke()
        self.assertEqual((self.pushes, self.requests), ([], []))

    def test_conflict_in_the_middle_pushes_nothing(self):
        old = self.heads()
        (self.repo / "src.py").write_text("main's own\n")
        self.advance_main()
        with self.prepare_outputs() as outputs:
            body, log = self.stopped()
        self.assertEqual(outputs, [f"conflict=29:{old[29]}\n"])
        self.assertIn("PR #29 onto its new base conflicts", log)
        self.assertIn("Rebase stack", body)
        self.assertEqual((self.pushes, self.requests, self.heads()), ([], [], old))

    def test_push_to_one_branch_keeps_every_branch(self):
        old = self.heads()
        self.advance_main()
        def race(*_):
            self.git("update-ref", "refs/heads/spec/high", self.base)
        self.before_push = race
        body, log = self.stopped()
        self.assertIn("PR #30 moved", log)
        self.assertIn("branch changed after /land", body)
        self.assertEqual({n: self.tip(b) for n, b in self.BRANCHES.items() if n != 30}, {n: old[n] for n in (27, 29)})
        self.assertEqual(self.requests, [])

    def test_hold_on_a_pr_below_stops_the_merge(self):
        hold = dict(self.comment, id=17, body="/hold", issue_url=land.API + "/issues/27")
        with patch.object(land, "green", side_effect=lambda _: self.other_rows.update({27: [hold]}) or True):
            with self.assertRaisesRegex(land.Stop, "withdrew"):
                self.invoke()
        self.assertEqual(self.requests, [])

    def test_earlier_owner_comment_on_a_pr_below_does_not_stop(self):
        self.other_rows = {27: [dict(self.comment, id=15, body="/hold", issue_url=land.API + "/issues/27")]}
        self.invoke()
        self.assertEqual(len(self.requests), 1)

    def test_failed_check_on_a_pr_below_stops(self):
        Path(str(self.root / "checks") + ".27").write_text('[{"name":"gate","bucket":"fail","state":"COMPLETED"}]')
        with self.assertRaisesRegex(land.Stop, "PR #27 did not pass"):
            self.invoke()
        self.assertEqual(self.requests, [])

    def test_session_link_below_stops_before_any_write(self):
        self.bodies[27] = "Work\nhttps://claude.ai/code/session_01x\n"
        body, log = self.stopped()
        self.assertIn("PR #27 has a session or project link", log)
        self.assertIn("session or project link", body)
        self.assertEqual((self.pushes, self.requests), ([], []))

    def test_partial_stack_merge_names_what_merged(self):
        self.wait.side_effect = None
        self.merge_only = 1
        body, log = self.stopped()
        self.assertIn("GitHub merged #27 but not #29", log)
        self.assertIn("merged only the lower PRs", body)
        self.assertEqual(len(self.requests), 1)

    def test_broken_chain_or_fork_stops(self):
        def retarget(path, data):
            if path == "pulls/29":
                data["base"]["ref"] = "main"
            return data
        def fork(path, data):
            if path == "pulls/30":
                data["head"]["repo"] = {"id": 94, "full_name": "contributor/mitos"}
            return data
        for change, said in ((retarget, "PR #29 targets main, not spec/low"), (fork, "another repository")):
            with self.subTest(said=said):
                self.transform = change
                with self.assertRaisesRegex(land.Stop, said):
                    self.invoke()
        self.assertEqual((self.pushes, self.requests), ([], []))

    def test_push_to_a_pr_below_at_or_after_land_reports_moved(self):
        def late(path, data):
            if path.startswith("activity?ref=refs%2Fheads%2Fspec%2Flow&"):
                data[0]["timestamp"] = self.comment["created_at"]
            return data
        self.transform = late
        body, _ = self.stopped()
        self.assertIn("branch changed after /land", body)
        self.assertEqual((self.pushes, self.requests), ([], []))

    def test_pr_below_retargeted_during_the_wait_stops(self):
        self.buckets = ["pending"]
        def retarget(_):
            def change(path, data):
                if path == "pulls/27":
                    data["base"]["ref"] = "release"
                return data
            self.transform = change
        self.wait.side_effect = retarget
        with self.assertRaisesRegex(land.Stop, "PR #27 now targets release, not main"):
            self.invoke()
        self.assertEqual(self.requests, [])

    def test_merge_commits_off_main_are_not_confirmed(self):
        self.wait.side_effect = None
        merges = self.github_merges
        def off_main():
            before = self.tip("main")
            merges()
            self.git("update-ref", "refs/heads/main", before)
        self.github_merges = off_main
        with self.assertRaisesRegex(land.Stop, "not confirmed on main"):
            self.invoke()

    def test_a_second_ci_run_on_the_top_pr_keeps_land_waiting(self):
        """Stack 1296: Land's push moved #1295's branch and the branch it targets, so #1295's head
        had a second ci run. Its gate did not exist yet when the first run's gate passed."""
        self.order = [27, 29]
        self.stack((27, "open"), (29, "open"))
        self.active = {self.tip(SOURCE)}
        def finish(_):
            self.assertEqual(self.requests, [])
            self.active.clear()
        self.wait.side_effect = finish
        self.invoke()
        self.assertEqual(len(self.requests), 1)
        self.assertEqual(list(self.merged), [27, 29])

    def test_merged_prefix_is_the_bottom_run_or_stops(self):
        for size in range(7):
            for bits in range(2 ** size):
                flags = [bool(bits >> i & 1) for i in range(size)]
                count = flags.index(False) if False in flags else size
                if any(flags[count:]):
                    with self.assertRaises(land.Stop):
                        land.merged_prefix(flags)
                else:
                    self.assertEqual(land.merged_prefix(flags), count)
                    self.assertTrue(all(flags[:count]))


for _name in [n for n in vars(OwnerCommand) if n.startswith("test") and n not in vars(StackCommand)]:
    setattr(StackCommand, _name, None)


class LandingLabel(unittest.TestCase):
    """The landing labels on stack 969 (27, 29, 30, bottom-up) and on the standalone PR 40."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.user = {"id": land.OWNER_ID, "login": "kitimark", "type": "User"}
        self.start = datetime.now(timezone.utc) - timedelta(minutes=30)
        self.order, self.closed = [27, 29, 30], set()
        self.rows, self.runs, self.events = {n: [] for n in (27, 29, 30, 40)}, [], {}
        self.reviewing = False
        self.enterContext(patch.object(land, "pull_history", lambda pr, _: ([], copy.deepcopy(
            [row for row in self.rows[pr] if row.get("review")]))))
        self.queue, self.now, self.failing, self.on_write = set(), set(), set(), None
        self.conflicts, self.heads, self.clean = set(), {n: "a" * 40 for n in self.rows}, set()
        self.enterContext(patch.object(label, "merges_cleanly", lambda pr: pr in self.clean))
        self.enterContext(patch.object(land, "get", self.get))
        self.enterContext(patch.object(label, "write", self.write))

    @property
    def labels(self):
        return self.queue | self.now

    def say(self, pr, body, **change):
        """A new comment and the workflow run it starts. Returns the run number."""
        number = len(self.runs) + 1
        at = (self.start + timedelta(seconds=10 * number)).strftime("%Y-%m-%dT%H:%M:%SZ")
        comment = {"id": 100 + number, "body": body, "user": self.user, "performed_via_github_app": None,
                   "issue_url": f"{land.API}/issues/{pr}", "created_at": at, "updated_at": at, **change}
        self.rows[pr].append(comment)
        self.runs.append({"id": 5000 + number, "run_number": number, "display_title": f"Land PR {pr}", "created_at": at,
                          "status": "pending", "land": "pending", "event": "issue_comment"})
        if self.reviewing:
            # Review IDs have no order against comment IDs.
            comment.update(id=9000 - number, review=True)
            title = f"Land PR {pr} review {9000 - number} {body}"
            self.runs[-1].update(display_title=title, event="workflow_run")
            self.events[number] = {"action": "completed", "repository": {"id": land.REPO_ID, "owner": self.user, "full_name": land.REPO},
                                   "workflow_run": {"event": "pull_request_review", "run_attempt": 1, "actor": self.user,
                                                    "triggering_actor": self.user, "display_title": title, "created_at": at,
                                                    "updated_at": at, "path": ".github/workflows/land-review.yml",
                                                    "head_branch": f"pr-{pr}", "head_repository": {"full_name": land.REPO}}}
            return number
        self.events[number] = {"action": "created", "comment": comment, "sender": self.user,
                               "issue": {"state": "open", "number": pr, "pull_request": {"url": f"{land.API}/pulls/{pr}"}},
                               "repository": {"id": land.REPO_ID, "owner": self.user, "full_name": land.REPO}}
        return number

    def job(self, phase, number, marked="", conflict=""):
        event, output = self.root / "event.json", self.root / "output"
        event.write_text(json.dumps(self.events[number]))
        output.write_text("")
        with patch.dict(os.environ, {
                "GITHUB_REPOSITORY": land.REPO, "GITHUB_REF": "refs/heads/main",
                "GITHUB_EVENT_NAME": "workflow_run" if "workflow_run" in self.events[number] else "issue_comment",
                "GITHUB_RUN_ATTEMPT": "1", "GITHUB_ACTOR": "kitimark", "GITHUB_ACTOR_ID": str(land.OWNER_ID),
                "GITHUB_EVENT_PATH": str(event), "GITHUB_OUTPUT": str(output), "GITHUB_RUN_ID": str(5000 + number),
                "MARKED": marked, "CONFLICT": conflict}), redirect_stdout(io.StringIO()) as log:
            label.run(phase)
        self.log = log.getvalue()
        return output.read_text().strip().removeprefix("prs=")

    def command(self, pr):
        number = self.say(pr, "/land")
        return number, self.job("mark", number)

    def turn(self, number):
        self.runs[number - 1]["land"] = "in_progress"
        self.job("now", number)

    def end(self, number, marked, merged=(), conflict=""):
        self.closed |= set(merged)
        self.runs[number - 1]["land"] = "completed"
        self.job("unmark", number, marked, conflict)
        self.runs[number - 1]["status"] = "completed"

    def hold(self, pr):
        number = self.say(pr, "/hold")
        self.job("hold", number)
        self.runs[number - 1]["status"] = "completed"

    def get(self, path, repository=land.REPO, *, pages=False):
        if path in (label.RUNS.format("issue_comment"), label.RUNS.format("workflow_run")):
            return copy.deepcopy({"workflow_runs": [run for run in self.runs[::-1] if f"event={run['event']}&" in path]})
        if m := re.fullmatch(r"actions/runs/([0-9]+)/jobs\?per_page=100", path):
            run = next(run for run in self.runs if run["id"] == int(m[1]))
            return {"jobs": [{"name": "mark", "status": "completed"}, {"name": "land", "status": run["land"]}]}
        if m := re.fullmatch(r"stacks\?pull_request=([0-9]+)&per_page=100", path):
            if int(m[1]) not in self.order:
                return []
            return [{"number": 969, "pull_requests": [
                {"number": n, "state": "closed" if n in self.closed else "open"} for n in self.order]}]
        if m := re.fullmatch(r"pulls/([0-9]+)", path):
            return {"state": "closed" if int(m[1]) in self.closed else "open", "head": {"sha": self.heads[int(m[1])], "ref": f"pr-{m[1]}", "repo": {"full_name": land.REPO}}}
        if (m := re.fullmatch(r"issues/([0-9]+)/comments\?since=.*", path)) and pages:
            return copy.deepcopy([row for row in self.rows[int(m[1])] if not row.get("review")])
        raise AssertionError("unexpected GET " + path)

    def write(self, method, path, body=None):
        pr = int(path.split("/")[1])
        name = body["labels"][0] if method == "POST" else path.split("/")[-1]
        if (method, pr, name) in self.failing:
            raise land.Stop("refused")
        labels = {"landing:queue": self.queue, "landing:now": self.now, "conflict": self.conflicts}[name]
        if method == "POST":
            self.assertEqual((path, body), (f"issues/{pr}/labels", {"labels": [name]}))
            labels.add(pr)
        else:
            self.assertEqual((method, path, body), ("DELETE", f"issues/{pr}/labels/{name}", None))
            labels.discard(pr)
        if self.on_write:
            hook, self.on_write = self.on_write, None
            hook()

    def test_standalone_label_lasts_from_the_command_to_the_end(self):
        for merged in ([], [40]):
            number, marked = self.command(40)
            self.assertEqual((marked, self.labels), ("40", {40}))
            self.end(number, marked, merged)
            self.assertEqual(self.labels, set())

    def test_turn_swaps_queue_for_now_on_every_covered_pr(self):
        for pr, covers in ((40, {40}), (29, {27, 29})):
            number, marked = self.command(pr)
            self.assertEqual((self.queue, self.now), (covers, set()))
            self.turn(number)
            self.assertEqual((self.queue, self.now), (set(), covers))
            self.end(number, marked)
            self.assertEqual(self.labels, set())

    def test_only_the_running_land_shows_now(self):
        low, high = self.command(27), self.command(40)
        self.turn(low[0])
        self.assertEqual((self.queue, self.now), ({40}, {27}))
        self.end(*low, merged=[27])
        self.turn(high[0])
        self.assertEqual((self.queue, self.now), (set(), {40}))

    def test_a_queued_land_above_waits_while_the_one_below_runs(self):
        low = self.command(27)
        self.turn(low[0])
        high = self.command(29)
        self.assertEqual((self.queue, self.now), ({29}, {27}))
        self.end(*low)
        self.assertEqual((self.queue, self.now), ({27, 29}, set()))
        self.turn(high[0])
        self.assertEqual((self.queue, self.now), (set(), {27, 29}))

    def test_a_repeated_land_goes_back_to_the_queue(self):
        first = self.command(40)
        self.turn(first[0])
        second = self.command(40)
        self.assertEqual((self.queue, self.now), ({40}, set()))
        self.turn(second[0])
        self.end(*first)
        self.assertEqual((self.queue, self.now), (set(), {40}))
        self.end(*second)
        self.assertEqual(self.labels, set())

    def test_a_turn_that_starts_before_or_while_marking_shows_now(self):
        number = self.say(40, "/land")
        self.turn(number)
        self.job("mark", number)
        self.assertEqual((self.queue, self.now), (set(), {40}))
        self.end(number, "40")
        number = self.say(40, "/land")
        self.on_write = lambda: self.turn(number)
        self.job("mark", number)
        self.assertEqual((self.queue, self.now), (set(), {40}))

    def test_a_turn_that_starts_while_unmarking_shows_now(self):
        first, second = self.command(27), self.command(29)
        self.on_write = lambda: self.turn(second[0])
        self.end(*first)
        self.assertEqual((self.queue, self.now), (set(), {27, 29}))

    def test_a_held_land_shows_nothing_when_its_turn_starts(self):
        number, _ = self.command(29)
        self.hold(27)
        self.turn(number)
        self.assertEqual(self.labels, set())

    def test_hold_clears_a_running_land_and_a_hold_during_the_swap_wins(self):
        number, marked = self.command(40)
        self.turn(number)
        self.hold(40)
        self.assertEqual(self.labels, set())
        self.end(number, marked)
        number, _ = self.command(40)
        self.on_write = lambda: self.hold(40)
        self.turn(number)
        self.assertEqual(self.labels, set())

    def test_the_step_shows_now_even_if_github_still_lists_its_job_as_waiting(self):
        number, _ = self.command(40)
        self.job("now", number)
        self.assertEqual((self.queue, self.now), (set(), {40}))

    def test_a_job_that_waits_for_a_runner_is_queued(self):
        for status in ("queued", "waiting", "pending"):
            number = self.say(40, "/land")
            self.runs[number - 1]["land"] = status
            self.job("mark", number)
            self.assertEqual((self.queue, self.now), ({40}, set()))

    def test_unmark_without_a_list_clears_the_prs_below_too(self):
        number = self.say(29, "/land")
        self.turn(number)
        self.end(number, "")
        self.assertEqual(self.labels, set())

    def test_stack_labels_the_commanded_pr_and_every_open_pr_below(self):
        for pr, covers in ((27, {27}), (29, {27, 29}), (30, {27, 29, 30})):
            number, marked = self.command(pr)
            self.assertEqual(self.labels, covers)
            self.end(number, marked)
            self.assertEqual(self.labels, set())
        self.closed = {27}
        self.assertEqual(self.command(29)[1], "29")

    def test_partial_stack_merge_clears_merged_and_open_prs(self):
        number, marked = self.command(30)
        self.end(number, marked, [27])
        self.assertEqual(self.labels, set())

    def test_repeated_land_keeps_the_label_until_the_newer_run_ends(self):
        first, second = self.command(40), self.command(40)
        self.end(*first)
        self.assertEqual(self.labels, {40})
        self.end(*second)
        self.assertEqual(self.labels, set())

    def test_two_runs_that_end_together_leave_no_label(self):
        first, second = self.command(40), self.command(40)
        for number, _ in (first, second):
            self.runs[number - 1]["land"] = "completed"
        self.job("unmark", *second)
        self.job("unmark", *first)
        self.job("unmark", *second)
        self.assertEqual(self.labels, set())

    def test_overlapping_stack_landings_that_end_together_leave_no_label(self):
        low, high = self.command(27), self.command(29)
        self.runs[low[0] - 1]["land"] = "completed"
        self.job("unmark", *low)
        self.assertEqual(self.labels, {27, 29})
        self.runs[high[0] - 1]["land"] = "completed"
        self.job("unmark", *high)
        self.assertEqual(self.labels, set())

    def test_only_an_unfinished_run_of_the_latest_command_keeps_the_label(self):
        low, high = self.command(27), self.command(30)
        self.runs[high[0] - 1]["status"] = "completed"
        # This comment starts a run on the same PR, but it is not the run of the ended /land.
        self.say(30, "a later note on /land")
        self.job("unmark", *low)
        self.assertEqual(self.labels, {29, 30})

    def test_an_edited_later_command_does_not_keep_the_label(self):
        number, marked = self.command(40)
        self.say(40, "/land", updated_at="2030-01-01T00:00:00Z")
        self.end(number, marked)
        self.assertEqual(self.labels, set())

    def test_failed_lower_land_leaves_the_label_of_a_queued_land_above(self):
        low, high = self.command(27), self.command(29)
        self.end(*low)
        self.assertEqual(self.labels, {27, 29})
        self.end(*high, merged=[27, 29])
        self.assertEqual(self.labels, set())

    def test_merged_pr_loses_the_label_while_the_land_above_waits(self):
        low, _ = self.command(27), self.command(29)
        self.end(*low, merged=[27])
        self.assertEqual(self.labels, {29})

    def test_hold_anywhere_clears_the_whole_landing(self):
        for held in (27, 29, 30):
            number, marked = self.command(30)
            self.hold(held)
            self.assertEqual(self.labels, set(), held)
            self.end(number, marked)

    def test_hold_above_keeps_a_land_below(self):
        low, high = self.command(27), self.command(30)
        self.hold(29)
        self.assertEqual(self.labels, {27})
        self.end(*low)
        self.end(*high)
        self.assertEqual(self.labels, set())

    def test_hold_while_marking_clears_the_label_again(self):
        at = (self.start + timedelta(seconds=11)).strftime("%Y-%m-%dT%H:%M:%SZ")
        self.on_write = lambda: self.rows[27].append(dict(self.rows[29][-1], id=900, body="/hold", created_at=at, updated_at=at))
        self.command(29)
        self.assertEqual(self.labels, set())

    def test_an_ended_land_does_not_keep_the_label(self):
        self.end(*self.command(30))
        number, marked = self.command(29)
        self.end(number, marked)
        self.assertEqual(self.labels, set())

    def test_only_an_exact_owner_command_changes_labels(self):
        stranger = {"id": 5, "login": "someone", "type": "User"}
        for body, change in (("please /land", {}), ("/hold", {}), ("/land", {"user": stranger}),
                             ("/land", {"updated_at": "2026-12-23T00:00:00Z"})):
            self.job("mark", self.say(40, body, **change))
            self.assertEqual(self.labels, set())
        self.queue = {40}
        self.job("hold", self.say(40, "do not /hold"))
        self.job("now", self.say(40, "please /land"))
        self.job("unmark", self.say(40, "please /land"))
        self.assertEqual(self.labels, {40})

    def test_failed_calls_warn_and_the_other_prs_still_change(self):
        self.failing = {("POST", 27, "landing:queue")}
        number, marked = self.command(29)
        self.assertEqual((marked, self.labels), ("27,29", {29}))
        self.assertIn("::warning::Could not update the landing label on PR #27", self.log)
        self.queue, self.failing = {27, 29}, {("DELETE", 27, "landing:queue")}
        self.job("unmark", number, marked)
        self.assertEqual(self.labels, {27})
        self.assertIn("::warning::Could not update the landing label on PR #27", self.log)

    def push(self, pr, head):
        """A push, and land-conflict.yml if the PR has the label when the push happens."""
        self.heads[pr] = head * 40
        if pr in self.conflicts:
            self.pushed({"action": "synchronize", "number": pr, "repository": {"id": land.REPO_ID}})

    def pushed(self, event):
        path = self.root / "event.json"
        path.write_text(json.dumps(event))
        with patch.dict(os.environ, GITHUB_EVENT_PATH=str(path)), redirect_stdout(io.StringIO()) as log:
            label.run("pushed")
        self.log = log.getvalue()

    def test_conflict_replaces_landing_until_a_push_fixes_it(self):
        self.end(*self.command(40), conflict="40:" + "a" * 40)
        self.assertEqual((self.labels, self.conflicts), (set(), {40}))
        self.push(40, "b")
        self.assertEqual(self.conflicts, {40})
        self.clean = {40}
        self.push(40, "c")
        self.assertEqual(self.conflicts, set())

    def test_stop_without_a_conflict_adds_no_conflict_label(self):
        self.end(*self.command(40))
        self.assertEqual((self.labels, self.conflicts), (set(), set()))

    def test_only_the_conflicting_pr_of_a_stack_is_marked_until_the_next_land(self):
        for conflict in (27, 29, 30):
            self.end(*self.command(29), conflict=f"{conflict}:" + "a" * 40)
            self.assertEqual((self.labels, self.conflicts), (set(), {conflict}))
        self.command(29)
        self.assertEqual((self.labels, self.conflicts), ({27, 29}, set()))

    def test_push_before_the_conflict_label_is_checked_when_the_label_goes_on(self):
        for clean, left in ((set(), {40}), ({40}, set())):
            self.heads[40], self.clean = "a" * 40, clean
            number, marked = self.command(40)
            self.push(40, "b")
            self.end(number, marked, conflict="40:" + "a" * 40)
            self.assertEqual(self.conflicts, left)

    def test_an_unmoved_head_keeps_the_conflict_label(self):
        # A conflict in a stack can be with the replayed PR below, which a merge into main does not show.
        self.clean = {29}
        self.end(*self.command(29), conflict="29:" + "a" * 40)
        self.assertEqual(self.conflicts, {29})

    def test_newer_land_or_closed_pr_gets_no_conflict_label(self):
        first, second = self.command(40), self.command(40)
        self.end(*first, conflict="40:" + "a" * 40)
        self.assertEqual((self.labels, self.conflicts), ({40}, set()))
        self.end(*second, merged=[40], conflict="40:" + "a" * 40)
        self.assertEqual((self.labels, self.conflicts), (set(), set()))

    def test_failed_conflict_label_calls_warn_and_landing_still_changes(self):
        self.failing = {("POST", 40, "conflict")}
        self.end(*self.command(40), conflict="40:" + "a" * 40)
        self.assertEqual((self.labels, self.conflicts), (set(), set()))
        self.assertIn("::warning::Could not add the conflict label on PR #40", self.log)
        self.conflicts, self.clean, self.failing = {40}, {40}, {("DELETE", 40, "conflict")}
        self.push(40, "b")
        self.assertIn("::warning::Could not check the conflict label on PR #40", self.log)
        self.command(40)
        self.assertEqual((self.labels, self.conflicts), ({40}, {40}))
        self.assertIn("::warning::Could not remove the conflict label on PR #40", self.log)
        self.job("unmark", len(self.runs), "40", "40:main")
        self.assertIn("(invalid conflict)", self.log)

    def test_push_event_of_another_repository_or_action_changes_nothing(self):
        self.conflicts, self.clean = {40}, {40}
        good = {"action": "synchronize", "number": 40, "repository": {"id": land.REPO_ID}}
        for change in ({"action": "opened"}, {"repository": {"id": 1}}, {"number": "40"}):
            self.pushed({**good, **change})
            self.assertIn("The conflict label was not updated (unexpected workflow invocation)", self.log)
            self.assertEqual(self.conflicts, {40})

    def test_unmark_without_a_list_clears_the_commanded_pr(self):
        number, _ = self.command(40)
        self.end(number, "")
        self.assertEqual(self.labels, set())
        self.job("unmark", number, "40;27")
        self.assertIn("::warning::The landing label was not updated (invalid PR list)", self.log)

    def test_covered_matches_its_statement_on_every_small_stack(self):
        order = [1, 2, 3]
        for ids in itertools.permutations((11, 12, 13)):
            for said in itertools.product((None, "/land", "/hold"), repeat=3):
                last = {pr: (at, word) for pr, at, word in zip(order, ids, said) if word}
                for running in itertools.chain.from_iterable(itertools.combinations(ids, k) for k in range(4)):
                    result = label.covered(order, last, set(running))
                    for pr in order:
                        live = [c for c in order if c >= pr and c in last and last[c][1] == "/land" and last[c][0] in running
                                and max(last[q][0] for q in order if q <= c and q in last) == last[c][0]]
                        self.assertEqual(pr in result, bool(live))
                    if result:
                        self.assertEqual(result, set(range(1, max(result) + 1)))

    def test_wanted_is_now_where_a_running_land_covers_and_queue_where_only_a_waiting_one_does(self):
        order, ids = [1, 2, 3], (11, 12, 13)
        for said in itertools.product((None, "/land", "/hold"), repeat=3):
            last = {pr: (at, word) for pr, at, word in zip(order, ids, said) if word}
            for states in itertools.product(("waiting", "running", None), repeat=3):
                waiting, running = ({at for at, state in zip(ids, states) if state == name} for name in ("waiting", "running"))
                now, any_live = label.covered(order, last, running), label.covered(order, last, waiting | running)
                self.assertEqual(label.wanted(order, last, waiting, running),
                                 {**{pr: "landing:queue" for pr in any_live}, **{pr: "landing:now" for pr in now}})
                self.assertLessEqual(now, any_live)


    def test_a_review_edited_during_its_landing_still_clears_the_labels(self):
        self.reviewing = True
        number, marked = self.command(29)
        self.assertEqual(self.labels, {27, 29})
        self.rows[29][-1]["updated_at"] = "2099-01-01T00:00:00Z"
        self.end(number, marked)
        self.assertEqual(self.labels, set())

    def test_a_hold_in_either_form_clears_a_landing_in_the_other(self):
        for self.reviewing in (True, False):
            number, marked = self.command(29)
            self.turn(number)
            self.assertEqual(self.now, {27, 29})
            self.reviewing = not self.reviewing
            self.hold(27)
            self.assertEqual(self.labels, set())
            self.end(number, marked)

    def test_other_reviews_of_the_pr_are_not_taken_for_the_commands_run(self):
        self.reviewing = True
        self.say(29, "a note")
        number, _ = self.command(29)
        self.say(29, "another note")
        self.assertEqual(label.run_of(29, self.rows[29][1])["run_number"], number)


class ReviewLabel(LandingLabel):
    """The same labels when every command is a review."""

    def setUp(self):
        super().setUp()
        self.reviewing = True


class MovedLand(LandingLabel):
    """A push to stack 969 or PR 40 while a /land waits or runs, and land-moved.yml after it."""

    def setUp(self):
        super().setUp()
        self.after = {n: ["b" * 40] for n in self.rows}
        self.pushed_at, self.posts, self.cancelled, self.refuse = None, [], [], False
        self.enterContext(patch.object(report, "post", lambda pr, body: self.posts.append((pr, body))))
        self.sleep = self.enterContext(patch.object(land, "sleep"))

    def get(self, path, repository=land.REPO, *, pages=False):
        if m := re.fullmatch(r"activity\?ref=refs%2Fheads%2Fpr-([0-9]+)&direction=desc&per_page=1", path):
            after = self.after[int(m[1])]
            return [{"ref": f"refs/heads/pr-{m[1]}", "after": after.pop(0) if len(after) > 1 else after[0],
                     "timestamp": self.pushed_at}]
        data = super().get(path, repository, pages=pages)
        if m := re.fullmatch(r"pulls/([0-9]+)", path):
            data["head"].update(ref=f"pr-{m[1]}", repo={"full_name": land.REPO})
        return data

    def write(self, method, path, body=None):
        if m := re.fullmatch(r"actions/runs/([0-9]+)/cancel", path):
            self.assertEqual((method, body), ("POST", None))
            self.cancelled.append(int(m[1]) - 5000)
            if self.refuse:
                raise land.Stop("GitHub did not confirm POST")
            self.runs[int(m[1]) - 5001].update(land="completed", status="completed")
            return
        super().write(method, path, body)

    def change(self, pr, seconds=5, sender=land.OWNER_ID):
        """A push `seconds` after the latest command, and the workflow it starts."""
        self.pushed_at = (self.start + timedelta(seconds=10 * len(self.runs) + seconds)).strftime("%Y-%m-%dT%H:%M:%SZ")
        path = self.root / "event.json"
        path.write_text(json.dumps({"action": "synchronize", "number": pr, "after": "b" * 40, "repository": {"id": land.REPO_ID},
                                    "sender": {"id": sender}}))
        with patch.dict(os.environ, GITHUB_EVENT_PATH=str(path)), redirect_stdout(io.StringIO()) as log:
            moved.main()
        self.log = log.getvalue()

    def test_push_cancels_a_waiting_land_and_comments_once(self):
        number, _ = self.command(40)
        self.change(40)
        self.assertEqual((self.cancelled, self.labels), ([number], set()))
        self.assertEqual(self.posts, [(40, "Land stopped. " + report.ADVICE["moved"] + f" [Actions run]({land.WEB}/actions/runs/"
                                           f"{5000 + number}/attempts/1)\n\n<!-- mitos-land-failure-{5000 + number} -->")])
        self.change(40)
        self.assertEqual((len(self.cancelled), len(self.posts)), (1, 1))

    def test_push_at_the_second_of_the_command_cancels_and_an_earlier_one_does_not(self):
        number, _ = self.command(40)
        self.change(40, seconds=-1)
        self.assertEqual((self.cancelled, self.labels, self.posts), ([], {40}, []))
        self.change(40, seconds=0)
        self.assertEqual(self.cancelled, [number])

    def test_push_leaves_a_running_land_to_stop_itself(self):
        number, _ = self.command(40)
        self.turn(number)
        self.change(40)
        self.assertEqual((self.cancelled, self.now, self.posts), ([], {40}, []))

    def test_push_in_a_stack_cancels_only_the_landings_that_cover_it(self):
        for pushed, left in ((27, set()), (29, {27}), (30, {27, 29})):
            low, high = self.command(27), self.command(29)
            self.cancelled.clear()
            self.posts.clear()
            self.change(pushed)
            self.assertEqual(self.cancelled, [run for run, pr in ((low[0], 27), (high[0], 29)) if pr >= pushed])
            self.assertEqual([pr for pr, _ in self.posts], [pr for pr in (27, 29) if pr >= pushed])
            self.assertEqual(self.labels, left)
            for number, marked in (low, high):
                self.end(number, marked)

    def test_lands_own_push_cancels_nothing_while_github_still_reports_its_job_as_waiting(self):
        """Run 51774203393: Land had rebased and pushed #1617 and #1618 when this job cancelled it."""
        self.command(29)
        for pr in self.order:
            self.change(pr, sender=moved.LAND_PUSHER)
            self.assertIn(f"Land itself pushed PR {pr}", self.log)
        self.assertEqual((self.cancelled, self.posts, self.queue), ([], [], {27, 29}))

    def test_lands_own_push_leaves_a_waiting_land_above_to_its_turn(self):
        low = self.command(27)
        self.turn(low[0])
        self.command(29)
        for pr in self.order:
            self.change(pr, sender=moved.LAND_PUSHER)
        self.assertEqual((self.cancelled, self.posts), ([], []))

    def test_any_other_push_still_cancels_beside_a_running_land_below(self):
        for sender in (land.OWNER_ID, 41898282, 1):  # The owner, github-actions[bot] and anyone else.
            with self.subTest(sender=sender):
                self.cancelled.clear()
                low = self.command(27)
                self.turn(low[0])
                high = self.command(29)
                self.change(29, sender=sender)
                self.assertEqual(self.cancelled, [high[0]])
                self.end(*low)

    def test_held_and_ended_lands_are_left_alone(self):
        self.command(40)
        self.hold(40)
        self.change(40)
        self.end(*self.command(40))
        self.change(40)
        self.command(29)
        self.closed = {27}
        self.change(27)
        self.assertEqual((self.cancelled, self.posts), ([], []))

    def test_a_land_posted_during_the_cancel_keeps_its_label_and_gets_no_comment(self):
        self.command(40)
        real = moved.cancel
        def cancel(run):
            real(run)
            self.command(40)
        with patch.object(moved, "cancel", cancel):
            self.change(40)
        self.assertEqual((self.queue, self.posts), ({40}, []))

    def test_an_existing_notice_is_not_repeated(self):
        number, _ = self.command(40)
        self.rows[40].append({"id": 900, "user": {"id": 41898282, "login": "github-actions[bot]", "type": "Bot"},
                              "body": "Land stopped.\n\n" + report.marker(5000 + number)})
        self.rows[40][-1].update(created_at=self.rows[40][0]["created_at"], updated_at=self.rows[40][0]["created_at"])
        self.change(40)
        self.assertEqual((self.cancelled, self.posts), ([number], []))

    def test_unconfirmed_cancel_warns_and_keeps_label_and_silence(self):
        self.command(40)
        self.refuse = True
        self.change(40)
        self.assertEqual((self.queue, self.posts), ({40}, []))
        self.assertIn("::warning::The waiting /land on PR #40 was not fully cancelled (GitHub did not confirm that run", self.log)

    def test_late_activity_is_read_again(self):
        number, _ = self.command(40)
        self.after[40] = ["a" * 40, "b" * 40]
        self.change(40)
        self.assertEqual((self.cancelled, self.sleep.call_args_list[0].args), ([number], (2,)))
        self.command(40)
        self.after[40] = ["c" * 40]
        self.change(40)
        self.assertEqual(len(self.cancelled), 2)

    def test_another_event_changes_nothing(self):
        self.command(40)
        good = {"action": "synchronize", "number": 40, "after": "b" * 40, "repository": {"id": land.REPO_ID},
                "sender": {"id": land.OWNER_ID}}
        for change in ({"action": "opened"}, {"repository": {"id": 1}}, {"number": "40"}, {"after": "main"}):
            path = self.root / "event.json"
            path.write_text(json.dumps({**good, **change}))
            with patch.dict(os.environ, GITHUB_EVENT_PATH=str(path)), self.assertRaisesRegex(land.Stop, "unexpected"):
                moved.main()
        self.assertEqual((self.cancelled, self.queue), ([], {40}))

    def test_stale_is_exactly_what_land_rejects_at_its_turn(self):
        order = [1, 2, 3]
        for times in itertools.product((None, 4, 5, 6), repeat=3):
            for said in itertools.product(("/land", "/hold"), repeat=3):
                commands = {pr: (at, word) for pr, at, word in zip(order, times, said) if at}
                for pushed in order:
                    self.assertEqual(moved.stale(order, pushed, 5, commands), [
                        pr for pr in commands if commands[pr][1] == "/land" and pushed in label.scope(order, pr)
                        and not 5 < commands[pr][0]])


for _name in [n for n in vars(LandingLabel) if n.startswith("test") and n not in vars(MovedLand)]:
    setattr(MovedLand, _name, None)


class MovedReview(MovedLand):
    """The same pushes when every command is a review."""

    def setUp(self):
        super().setUp()
        self.reviewing = True


class MergesCleanly(unittest.TestCase):
    """The merge check of the conflict label, on real Git with a local origin."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.origin = Path(tmp.name) / "origin"
        land.git("init", "-q", "--template=", "-b", "main", self.origin)
        self.commit("a.txt", "one")
        self.git("checkout", "-qb", "topic")
        self.commit("a.txt", "topic")
        self.git("checkout", "-q", "main")
        self.lag = 0
        self.wait = self.enterContext(patch.object(land, "sleep"))
        self.enterContext(patch.object(land, "network_git", self.transport))
        self.enterContext(patch.object(land, "get", lambda path: {"head": {"sha": self.git("rev-parse", "topic")}}))
        self.enterContext(patch.dict(os.environ, GH_TOKEN="offline-placeholder"))

    def git(self, *args):
        return land.git("-C", self.origin, *args)

    def commit(self, name, text):
        (self.origin / name).write_text(text + "\n")
        self.git("add", ".")
        self.git("commit", "-qm", text)

    def transport(self, local, token, *args):
        self.assertEqual((token, args[0]), ("offline-placeholder", "fetch"))
        self.git("update-ref", "refs/pull/40/head", "topic~1" if self.lag else "topic")
        self.lag -= bool(self.lag)
        args = [str(self.origin) if arg == land.WEB + ".git" else arg for arg in args]
        return subprocess.run(["git", local.git_dir, "-c", "protocol.file.allow=always", *args],
                              check=True, capture_output=True, text=True).stdout

    def test_conflict_and_fix(self):
        self.assertTrue(label.merges_cleanly(40))
        self.commit("b.txt", "other file")
        self.assertTrue(label.merges_cleanly(40))
        self.commit("a.txt", "main")
        self.assertFalse(label.merges_cleanly(40))
        self.git("checkout", "-q", "-B", "topic")
        self.commit("a.txt", "resolved")
        self.assertTrue(label.merges_cleanly(40))
        self.wait.assert_not_called()

    def test_lagging_pull_ref_is_fetched_again(self):
        self.commit("a.txt", "main")
        self.lag = 1
        self.assertFalse(label.merges_cleanly(40))
        self.assertEqual([call.args for call in self.wait.call_args_list], [(2,)])
        self.lag = 3
        with self.assertRaisesRegex(land.Stop, "did not settle"):
            label.merges_cleanly(40)


class LabelWrite(unittest.TestCase):
    def run_with(self, *results):
        with patch.object(subprocess, "run", side_effect=results) as run, patch.object(land, "sleep") as wait:
            try:
                label.write("DELETE", "issues/40/labels/landing")
            finally:
                self.calls, self.waits = run.call_args_list, wait.call_args_list

    def test_write_retries_and_accepts_an_absent_label(self):
        done = lambda code, stderr="": subprocess.CompletedProcess([], code, "", stderr)
        self.run_with(done(0))
        self.assertEqual(self.calls[0].args[0], ["gh", "api", "--hostname", "github.com", "--method", "DELETE", "--silent",
                                                 f"repos/{land.REPO}/issues/40/labels/landing"])
        self.run_with(done(1, "gh: Label does not exist (HTTP 404)"))
        self.assertEqual(len(self.calls), 1)
        self.run_with(done(1, "gh: (HTTP 503)"), subprocess.TimeoutExpired("gh", 30), done(0))
        self.assertEqual([c.args for c in self.waits], [(2,), (4,)])
        with self.assertRaisesRegex(land.Stop, "did not confirm DELETE"):
            self.run_with(*[done(1, "gh: (HTTP 403)")] * 3)


class LocalGitGuards(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.work = self.root / "work"
        land.git("init", "-q", "--template=", "-b", "main", self.work)
        subprocess.run(["git", "-C", str(self.work), "-c", "user.name=t", "-c", "user.email=t@t",
                        "commit", "-qm", "initial", "--allow-empty"], check=True)
        self.bare = self.root / "bare.git"
        subprocess.run(["git", "clone", "-q", "--bare", str(self.work), str(self.bare)], check=True)

    def symref(self, name, target):
        subprocess.run(["git", f"--git-dir={self.bare}", "symbolic-ref", f"refs/heads/{name}",
                        f"refs/heads/{target}"], check=True)

    def test_rejects_a_non_bare_repository(self):
        with self.assertRaises(land.GitError):
            land.LocalGit(self.work / ".git")

    def test_tip_reads_a_direct_branch(self):
        self.assertTrue(land.valid_commit_id(land.LocalGit(self.bare).tip("main")))

    def test_tip_rejects_a_symref_branch(self):
        self.symref("alias", "main")
        with self.assertRaises(land.GitError):
            land.LocalGit(self.bare).tip("alias")

    def test_tip_rejects_a_symref_main(self):
        subprocess.run(["git", f"--git-dir={self.bare}", "branch", "upstream", "main"], check=True)
        self.symref("main", "upstream")
        with self.assertRaises(land.GitError):
            land.LocalGit(self.bare).tip("main")


if __name__ == "__main__":
    unittest.main()
