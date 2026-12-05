import copy
import http.client
import json
import os
import subprocess
import sys
import tempfile
import unittest
from datetime import datetime, timedelta, timezone
from pathlib import Path
from unittest.mock import Mock, patch

import yaml

sys.path.insert(0, str(Path(__file__).resolve().parent))
import land

LIVE_GET = land.get
NETWORK_GIT = land.network_git


class OneShot(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.repo = self.root / "origin"
        land.git("init", "-q", "--template=", "-b", "main", self.repo)
        self.git("commit", "-qm", "initial", "--allow-empty")
        self.base = self.tip("main")
        self.git("checkout", "-qb", land.SOURCE)
        marker = self.repo / land.MARKER
        marker.parent.mkdir(parents=True)
        marker.write_text(land.PAYLOAD)
        self.git("add", ".")
        self.git("commit", "-qm", "Land native smoke")
        self.head = self.tip(land.SOURCE)
        self.git("checkout", "-q", "main")
        now = datetime.now(timezone.utc)
        self.after = (now - timedelta(minutes=2)).strftime("%Y-%m-%dT%H:%M:%SZ")
        created = (now - timedelta(minutes=1)).strftime("%Y-%m-%dT%H:%M:%SZ")
        self.user = {"id": land.OWNER_ID, "login": "kitimark", "type": "User"}
        self.comment = {"body": "/land", "id": 16, "user": self.user, "performed_via_github_app": None,
                        "issue_url": land.API + "/issues/29", "created_at": created, "updated_at": created}
        self.event = {"action": "created", "issue": {"number": 29, "pull_request": {"url": land.API + "/pulls/29"}},
                      "repository": {"id": land.REPO_ID, "owner": self.user, "full_name": land.REPO},
                      "sender": self.user, "comment": self.comment.copy()}
        self.rows = [self.comment]
        self.claims = [{"id": 121, "display_title": "Land one-shot PR 29 /land", "run_attempt": 1}]
        self.env = {"PATH": os.environ["PATH"], "GH_TOKEN": "offline-placeholder", "GITHUB_REPOSITORY": land.REPO,
                    "GITHUB_EVENT_NAME": "issue_comment", "GITHUB_REF": "refs/heads/main", "GITHUB_SHA": self.base,
                    "GITHUB_RUN_ID": "121", "GITHUB_RUN_ATTEMPT": "1", "GITHUB_ACTOR": "kitimark",
                    "GITHUB_ACTOR_ID": str(land.OWNER_ID), "GITHUB_EVENT_PATH": str(self.root / "event.json")}
        self.calls, self.pushes, self.requests = [], [], []
        self.merges = {}
        self.before_push = None
        self.transform = lambda route, response: response
        self.enterContext(patch.dict(os.environ, self.env, clear=True))
        self.enterContext(patch.object(land, "get", self.get))
        self.enterContext(patch.object(land, "network_git", self.local_transport))
        self.wait = self.enterContext(patch.object(land.time, "sleep", side_effect=AssertionError("unexpected wait")))
        self.conn = Mock()
        self.conn.request.side_effect = lambda method, path, **kw: self.requests.append((method, path, json.loads(kw["body"])))
        self.conn.getresponse.return_value.status = 200
        self.conn.getresponse.return_value.read.return_value = json.dumps({"merged": True, "sha": "b"*40}).encode()
        self.https = self.enterContext(patch.object(http.client, "HTTPSConnection", return_value=self.conn))
        self.arm()

    def git(self, *args):
        return land.git("-C", self.repo, *args)

    def tip(self, name):
        return self.git("rev-parse", name)

    def arm(self):
        os.environ["GITHUB_SHA"] = self.base
        os.environ["LAND_ONE_SHOT"] = json.dumps({"pr": 29, "head": self.head, "base": self.base, "after": self.after})

    def invoke(self):
        (self.root / "event.json").write_text(json.dumps(self.event))
        return land.main()

    def advance_main(self):
        (self.repo / "independent.txt").write_text("base advanced\n")
        self.git("add", ".")
        self.git("commit", "-qm", "base advance")
        self.base = self.tip("main")
        self.arm()

    def local_transport(self, local, *args):
        args = list(args)
        pos = args.index(land.WEB + ".git")
        args[pos] = str(self.repo)
        if args[0] == "push":
            self.pushes.append(tuple(args))
            if self.before_push:
                self.before_push(local, args[-1])
        return subprocess.run(["git", local.git_dir, "-c", "protocol.file.allow=always", *args],
                              check=True, capture_output=True, text=True).stdout

    def get(self, path):
        self.calls.append(path)
        base, head = self.tip("main"), self.tip(land.SOURCE)
        sides = {"base": {"ref": "main", "repo": self.event["repository"], "sha": base},
                 "head": {"ref": land.SOURCE, "repo": self.event["repository"], "sha": head}}
        pr = {"number": 29, **sides}
        if path == f"actions/workflows/{land.WORKFLOW}/runs?event=issue_comment&head_sha={self.base}&created=%3E%3D{self.after}&per_page=100":
            response = {"total_count": len(self.claims), "workflow_runs": self.claims}
        elif path == f"issues/29/comments?since={self.after}&per_page=100":
            response = self.rows
        elif path in ("git/ref/heads/main", f"git/ref/heads/{land.SOURCE}"):
            ref = path.removeprefix("git/ref/")
            response = {"ref": "refs/" + ref, "object": {"type": "commit", "sha": self.tip("refs/" + ref)}}
        elif path == "pulls/29":
            tree = self.tip(head + "^{tree}")
            oid = self.git("commit-tree", tree, "-p", base, "-p", head, "-m", "test merge")
            self.merges[oid] = {"sha": oid, "parents": [{"sha": base}, {"sha": head}], "tree": {"sha": tree}}
            response = dict(pr, state="open", title="Land native smoke", body=None, draft=False, mergeable=True, merge_commit_sha=oid)
        elif path.startswith("git/commits/") and path.rsplit("/", 1)[1] in self.merges:
            response = self.merges[path.rsplit("/", 1)[1]]
        elif path == "rules/branches/main":
            response = [{"type": "required_status_checks", "parameters": {"strict_required_status_checks_policy": True,
                         "required_status_checks": [{"context": "gate", "integration_id": 15368}]}}]
        elif path == f"actions/workflows/ci.yml/runs?event=pull_request&head_sha={head}&per_page=100":
            run = {"id": 33, "run_number": 20, "run_attempt": 2, "check_suite_id": 44, "path": ".github/workflows/ci.yml",
                   "event": "pull_request", "repository": self.event["repository"], "head_repository": self.event["repository"],
                   "head_sha": head, "head_branch": land.SOURCE, "pull_requests": [pr], "status": "completed", "conclusion": "success"}
            response = {"total_count": 2, "workflow_runs": [dict(run, id=20, run_number=19, check_suite_id=21, conclusion="failure"), run]}
        elif path == "actions/runs/33/attempts/2/jobs?per_page=100":
            response = {"total_count": 2, "jobs": [{"id": 47, "name": "gate", "run_id": 33, "run_attempt": 2, "head_sha": head,
                        "html_url": land.WEB + "/actions/runs/33/job/47", "check_run_url": land.API + "/check-runs/55",
                        "status": "completed", "conclusion": "success"}]}
            response["jobs"].append(dict(response["jobs"][0], id=48, name="prove",
                                         html_url=land.WEB + "/actions/runs/33/job/48", check_run_url=land.API + "/check-runs/56"))
        elif path == "check-runs/55":
            response = {"id": 55, "url": land.API + "/check-runs/55", "name": "gate", "app": {"id": 15368},
                        "check_suite": {"id": 44}, "head_sha": head, "details_url": land.WEB + "/actions/runs/33/job/47",
                        "status": "completed", "conclusion": "success"}
        else:
            raise AssertionError("unexpected GET " + path)
        return self.transform(path, copy.deepcopy(response))

    def test_created_owner_comment_submits_one_exact_rebase_merge(self):
        self.claims.append(dict(self.claims[0], id=120, display_title="Land one-shot PR 29 /LAND"))
        self.invoke()
        self.assertEqual(self.requests, [("PUT", f"/repos/{land.REPO}/pulls/29/merge", {"sha": self.head, "merge_method": "rebase"})])
        self.assertEqual(self.pushes, [])
        self.https.assert_called_once_with("api.github.com", timeout=30)
        self.assertIn("check-runs/55", self.calls)
        self.assertEqual(self.tip("main"), self.base)

    def test_stale_source_replays_with_exact_lease_waits_for_new_ci_and_submits(self):
        self.advance_main()
        def pending(path, data):
            if "ci.yml/runs?" in path and not self.wait.called:
                data["workflow_runs"][1]["conclusion"] = "action_required"
            return data
        self.transform = pending
        self.wait.side_effect = lambda _: None
        self.invoke()
        candidate = self.tip(land.SOURCE)
        self.assertNotEqual(candidate, self.head)
        self.assertEqual(self.tip(candidate + "^"), self.base)
        self.assertEqual(self.git("diff", "--name-only", self.base, candidate), land.MARKER)
        self.assertEqual(len(self.pushes), 1)
        self.assertIn(f"--force-with-lease=refs/heads/{land.SOURCE}:{self.head}", self.pushes[0])
        self.assertEqual(self.pushes[0][-1], f"{candidate}:refs/heads/{land.SOURCE}")
        self.assertEqual(self.requests[0][2], {"sha": candidate, "merge_method": "rebase"})
        self.wait.assert_called_once()
        self.assertEqual(self.tip("main"), self.base)

    def test_foreign_push_wins_the_real_git_lease(self):
        self.advance_main()
        self.before_push = lambda *_: self.git("update-ref", f"refs/heads/{land.SOURCE}", self.base, self.head)
        with self.assertRaises(subprocess.CalledProcessError):
            self.invoke()
        self.assertEqual(self.requests, [])
        self.assertEqual(self.tip(land.SOURCE), self.base)

    def test_concurrent_identical_publication_is_not_our_update(self):
        self.advance_main()
        def publish_first(local, refspec):
            subprocess.run(["git", local.git_dir, "push", "--force", str(self.repo), refspec], check=True, capture_output=True)
        self.before_push = publish_first
        with self.assertRaisesRegex(land.Stop, "forced update"):
            self.invoke()
        self.assertEqual(self.tip(land.SOURCE), self.pushes[0][-1].split(":")[0])
        self.assertEqual(self.requests, [])

    def test_source_receipt_and_readback(self):
        arm = land.authorization(os.environ, self.event)
        refspec = f"{self.head}:refs/heads/{land.SOURCE}"
        row = f"+\t{refspec}\told...new (forced update)"
        for receipt in ("", row + "\n" + row, row.replace("+", "="), row.replace(land.SOURCE, "other"),
                        row.replace(self.head, self.base)):
            with patch.object(land, "network_git", return_value=receipt), self.assertRaisesRegex(land.Stop, "forced update"):
                land.publish(None, arm, self.head)
        with patch.object(land, "network_git", return_value=row.replace(self.head, self.base)), self.assertRaisesRegex(land.Stop, "branch moved"):
            land.publish(None, arm, self.base)

    def test_successful_gate_with_skipped_missing_or_unrelated_prove_stops(self):
        for change in (None, {"conclusion": "skipped"}, {"run_id": 20}, {"run_attempt": 1}, {"head_sha": self.base},
                       {"status": "in_progress"}, {"html_url": "https://example.invalid"}):
            def change_prove(path, data):
                if "/jobs?" in path:
                    if change is None:
                        data["jobs"].pop()
                        data["total_count"] -= 1
                    else:
                        data["jobs"][1].update(change)
                return data
            self.transform = change_prove
            with self.subTest(change=change), self.assertRaisesRegex(land.Stop, "prove"):
                self.invoke()
        self.assertEqual(self.requests, [])

    def test_scope_changes_before_submission(self):
        for kind in ("retarget", "base", "head", "hold", "check", "body"):
            seen = False
            def change(path, data):
                nonlocal seen
                if path == "check-runs/55":
                    seen = True
                    if kind == "check":
                        data["check_suite"]["id"] = 21
                if seen and path == "pulls/29":
                    if kind == "retarget":
                        data["base"]["ref"] = "other"
                    if kind == "body":
                        data["body"] = "Closes a different issue"
                if seen and path.startswith("git/ref/heads/") and ((kind == "base" and path.endswith("/main"))
                                                                 or (kind == "head" and path.endswith(land.SOURCE))):
                    data["object"]["sha"] = "c"*40
                if seen and "comments?" in path and kind == "hold":
                    data.append(dict(self.comment, body="/hold", id=17))
                return data
            self.transform = change
            with self.subTest(kind=kind), self.assertRaises(land.Stop):
                self.invoke()
        self.assertEqual(self.requests, [])

    def test_fresh_original_native_owner_and_first_run_only(self):
        for field, value in (("body", "/LAND"), ("body", " /land"), ("id", 0), ("created_at", self.after),
                             ("performed_via_github_app", {"id": 1}), ("user", dict(self.user, id=5))):
            with patch.dict(self.event["comment"], {field: value}), self.assertRaises(land.Stop):
                self.invoke()
        for field, value in (("action","edited"), ("sender", dict(self.user, login="other"))):
            with patch.dict(self.event, {field: value}), self.assertRaises(land.Stop):
                self.invoke()
        for field, value in (("GITHUB_RUN_ATTEMPT","2"), ("GITHUB_REF","refs/heads/other"), ("GITHUB_SHA","d"*40)):
            with patch.dict(os.environ, {field: value}), self.assertRaises(land.Stop):
                self.invoke()
        for row in (dict(self.comment, body="/hold", id=17), dict(self.comment, id=18)):
            with patch.object(self, "rows", [self.comment, row]), self.assertRaises(land.Stop):
                self.invoke()
        with patch.dict(self.comment, performed_via_github_app={"id": 3}), self.assertRaises(land.Stop):
            self.invoke()
        self.claims.append(dict(self.claims[0], id=122))
        with self.assertRaises(land.Stop):
            self.invoke()
        self.assertEqual((self.requests, self.pushes), ([], []))

    def test_missing_ci_waits_failed_or_foreign_ci_refuses(self):
        for scenario in ("missing", "failed", "pr", "base", "head", "attempt", "app", "identity", "incomplete"):
            def change(path, data):
                if "ci.yml/runs?" in path:
                    latest = data["workflow_runs"][1]
                    if scenario == "missing":
                        return {"total_count": 0, "workflow_runs": []}
                    if scenario == "failed":
                        latest["conclusion"] = "failure"
                    if scenario == "pr":
                        latest["pull_requests"][0]["number"] = 19
                    if scenario in ("base", "head"):
                        latest["pull_requests"][0][scenario]["sha"] = "f"*40
                if "/jobs?" in path and scenario == "attempt":
                    data["jobs"][0]["run_attempt"] = 1
                if "/jobs?" in path and scenario == "incomplete":
                    data["total_count"] += 1
                if path == "check-runs/55":
                    if scenario == "app":
                        data["app"]["id"] = 1
                    if scenario == "identity":
                        data["id"] = 54
                return data
            self.transform = change
            self.wait.side_effect = TimeoutError("waiting for CI")
            with self.subTest(scenario=scenario), self.assertRaises(TimeoutError if scenario == "missing" else land.Stop):
                self.invoke()
        self.assertEqual(self.requests, [])

    def test_an_extra_change_or_wrong_mode_never_reaches_a_write(self):
        for mode in ("extra file", "executable", "bytes"):
            self.git("checkout", "-q", land.SOURCE)
            self.git("reset", "--hard", self.head)
            marker = self.repo / land.MARKER
            if mode == "extra file":
                (self.repo / "execute.py").write_text("unexpected\n")
            elif mode == "executable":
                marker.chmod(0o755)
            else:
                marker.write_text("wrong\n")
            self.git("add", ".")
            self.git("commit", "-q", "--amend", "--no-edit")
            with patch.object(self, "head", self.tip(land.SOURCE)):
                self.git("checkout", "-q", "main")
                self.arm()
                with self.subTest(mode=mode), self.assertRaises(land.Stop):
                    self.invoke()
        self.assertEqual((self.requests, self.pushes), ([], []))

    def test_ambiguous_or_refused_submission_is_never_retried(self):
        self.conn.getresponse.side_effect = http.client.RemoteDisconnected()
        with self.assertRaisesRegex(land.Stop, "outcome unknown"):
            self.invoke()
        self.assertEqual(len(self.requests), 1)
        self.conn.getresponse.side_effect = None
        self.conn.getresponse.return_value.status = 403
        with self.assertRaisesRegex(land.Stop, "HTTP 403"):
            self.invoke()
        self.assertEqual(len(self.requests), 2)

    def test_valid_arm_expiry_and_event_fence(self):
        for changes in ({"pr": True}, {"head": "short"}, {"head": self.base}):
            pins = dict(json.loads(os.environ["LAND_ONE_SHOT"]), **changes)
            with patch.dict(os.environ, LAND_ONE_SHOT=json.dumps(pins)), self.assertRaisesRegex(land.Stop, "arm pins"):
                self.invoke()
        with patch.dict(os.environ, GITHUB_RUN_ID="0"), self.assertRaisesRegex(land.Stop, "run ID"):
            self.invoke()
        with patch.dict(self.event["comment"], created_at=self.after, updated_at=self.after), self.assertRaises(land.Stop):
            self.invoke()
        pins = dict(json.loads(os.environ["LAND_ONE_SHOT"]), after="2020-01-01T00:00:00Z")
        with patch.dict(os.environ, LAND_ONE_SHOT=json.dumps(pins)), self.assertRaisesRegex(land.Stop, "expired"):
            self.invoke()

    def test_visible_original_command_identity(self):
        arm = land.authorization(os.environ, self.event)
        ordinary = dict(self.comment, body="hello", id=96)
        for changes in ({"user": {"id": None}}, {"user": dict(self.user, login="other")},
                        {"issue_url": land.API + "/issues/804"}, {"performed_via_github_app": {"id": False}},
                        {"updated_at": self.after}, {"body": None}):
            with patch.object(self, "rows", [self.comment, dict(ordinary, **changes)]), self.assertRaises(land.Stop):
                land.command(arm)
        for rows in ({}, [self.comment] + [ordinary] * 100):
            with patch.object(self, "rows", rows), self.assertRaises(land.Stop):
                land.command(arm)
        self.rows.extend([dict(ordinary, body="/hold", user={"id": 13}),
                          dict(ordinary, body="/hold", created_at=self.after),
                          dict(ordinary, body=" /land")])
        land.command(arm)

    def test_wrong_pr_or_source_and_conflicting_inventory(self):
        arm = land.authorization(os.environ, self.event)
        for changes in ({"number": 804}, {"draft": True}, {"head": {"ref": "unrelated", "repo": self.event["repository"], "sha": self.head}},
                        {"head": {"ref": land.SOURCE, "repo": self.event["repository"], "sha": self.base}}):
            self.transform = lambda path, data: dict(data, **changes) if path == "pulls/29" else data
            with self.assertRaises(land.Stop):
                land.current(arm, self.head)
        for rows in ([{"id": 8}, {"id": 8}], [{"id": True}]):
            with self.assertRaises(land.Stop):
                land.inventory({"jobs": rows, "total_count": len(rows)}, "jobs")

    def test_before_push_hold_or_ref_movement_prevents_publication(self):
        self.advance_main()
        for move in ("hold", "source"):
            def during_replay(local, head, base):
                candidate = rebase(local, head, base)
                if move == "hold":
                    self.rows.append(dict(self.comment, body="/hold", id=20))
                else:
                    self.git("update-ref", f"refs/heads/{land.SOURCE}", self.base, self.head)
                return candidate
            rebase = land.LocalGit.rebase
            with patch.object(land.LocalGit, "rebase", during_replay), self.assertRaises(land.Stop):
                self.invoke()
            self.rows[:] = [self.comment]
        self.assertEqual((self.requests, self.pushes), ([], []))

    def test_fetched_tips_ancestry_and_replayed_fixture_must_match(self):
        with patch.object(land.LocalGit, "tip", return_value=self.base), self.assertRaisesRegex(land.Stop, "fetched tips"):
            self.invoke()
        original = land.git
        def ambiguous(*args, **kw):
            return self.head + "\n" + self.base if "merge-base" in args else original(*args, **kw)
        with patch.object(land, "git", ambiguous), self.assertRaisesRegex(land.Stop, "ambiguous fixture ancestry"):
            self.invoke()
        self.advance_main()
        with patch.object(land.LocalGit, "rebase", return_value=self.head), self.assertRaises(land.Stop):
            self.invoke()
        self.assertEqual((self.requests, self.pushes), ([], []))

    def test_source_commit_count_and_message_checked_before_replay(self):
        self.git("checkout", "-q", land.SOURCE)
        for kind in ("commit message", "one linear"):
            if kind == "commit message":
                self.git("commit", "--amend", "-qm", "Closes an unrelated issue")
            else:
                self.git("commit", "--allow-empty", "-qm", "Land native smoke")
            self.head = self.tip(land.SOURCE)
            self.arm()
            with patch.object(land.LocalGit, "rebase", side_effect=AssertionError("bad input replayed")), self.assertRaisesRegex(land.Stop, kind):
                self.invoke()

    def test_final_gate_and_protection_refresh(self):
        for kind in ("rules", "CI"):
            reads = 0
            def change(path, data):
                nonlocal reads
                if path == "rules/branches/main" and kind == "rules":
                    reads += 1
                    if reads == 2:
                        data[0]["parameters"]["strict_required_status_checks_policy"] = False
                if "ci.yml/runs?" in path and kind == "CI":
                    reads += 1
                    if reads == 2:
                        data["workflow_runs"][1]["conclusion"] = "action_required"
                return data
            self.transform = change
            with self.assertRaises(land.Stop):
                self.invoke()
        self.assertEqual(self.requests, [])

    def test_test_merge_parents_tree_and_mergeability(self):
        arm = land.authorization(os.environ, self.event)
        pr = self.get("pulls/29")
        tree = self.tip(self.head + "^{tree}")
        self.assertTrue(land.tested_tree(pr, arm, self.head, tree))
        with self.assertRaises(land.Stop):
            land.tested_tree(dict(pr, mergeable=False), arm, self.head, tree)
        for field, change in (("parents", [{"sha": self.head}, {"sha": self.base}]), ("tree", {"sha":"d"*40})):
            self.transform = lambda path, data: dict(data, **{field: change}) if path.startswith("git/commits/") else data
            self.assertFalse(land.tested_tree(pr, arm, self.head, tree))
            self.wait.side_effect = TimeoutError("await matching proposed tree")
            with self.assertRaises(TimeoutError):
                self.invoke()
        self.assertEqual(self.requests, [])

    def test_a_replaced_proposed_tree_blocks_final_submission(self):
        reads = 0
        def change(path, data):
            nonlocal reads
            if path.startswith("git/commits/"):
                reads += 1
                if reads == 2:
                    data["tree"]["sha"] = "e"*40
            return data
        self.transform = change
        with self.assertRaisesRegex(land.Stop, "merge candidate changed"):
            self.invoke()
        self.assertEqual(self.requests, [])

    def test_ci_response_must_be_the_expected_workflow_and_attempt(self):
        arm = land.authorization(os.environ, self.event)
        for kind in ("order", "workflow", "check URL"):
            def change(path, data):
                if "ci.yml/runs?" in path:
                    if kind == "order":
                        data["workflow_runs"][0]["run_number"] = 20
                        data["workflow_runs"].reverse()
                    if kind == "workflow":
                        data["workflow_runs"][1]["path"] = "other.yml"
                if "/jobs?" in path and kind == "check URL":
                    data["jobs"][0]["check_run_url"] = "https://example.invalid/check-runs/55"
                return data
            self.transform = change
            with self.assertRaises(land.Stop):
                land.green(arm, self.head)

    def test_receipt_and_read_and_git_transports(self):
        arm = land.authorization(os.environ, self.event)
        for response in ({"merged": False, "sha":"a"*40}, {"merged": True, "sha":"?"}):
            self.conn.getresponse.return_value.read.return_value = json.dumps(response).encode()
            with self.assertRaisesRegex(land.Stop, "receipt"):
                land.submit(arm, self.head)
        for code, status, header in ((1, 200, ""), (0, 403, ""), (0, 200, 'Link: <more>; rel="next"\n')):
            reply = subprocess.CompletedProcess([], code, stdout=f"HTTP/2 {status} example\n{header}\n[]")
            with patch.object(subprocess, "run", return_value=reply) as call, self.assertRaises(land.Stop):
                LIVE_GET("issues/29/comments")
            self.assertIn("GET", call.call_args.args[0])
        with patch.object(subprocess, "run") as call:
            NETWORK_GIT(Mock(git_dir="--git-dir=/tmp/test.git"), "fetch", "--no-tags", land.WEB + ".git")
        env = call.call_args.kwargs["env"]
        self.assertEqual(env["GIT_ALLOW_PROTOCOL"], "https")
        self.assertEqual(env["GIT_CONFIG_GLOBAL"], os.devnull)
        self.assertIn("http.followRedirects=false", call.call_args.args[0])
        self.assertNotIn(env["GH_TOKEN"], call.call_args.args[0])

    def test_workflow_only_wakes_armed_created_comments_on_main(self):
        workflow = yaml.load((land.ROOT / ".github/workflows" / land.WORKFLOW).read_text(), Loader=yaml.BaseLoader)
        self.assertIn("github.event.comment.body)", workflow["run-name"])
        self.assertIn("!github.event.comment.performed_via_github_app", workflow["run-name"])
        self.assertEqual(workflow["permissions"], {})
        self.assertEqual(workflow["on"], {"issue_comment": {"types": ["created"]}})
        job = workflow["jobs"]["land"]
        for condition in ("github.repository_id == '1448527965'", "github.ref == 'refs/heads/main'", "github.run_attempt == 1",
                          "github.actor_id == '31288625'", "github.event.comment.body == '/land'",
                          "vars.LAND_ONE_SHOT != ''", "fromJSON(vars.LAND_ONE_SHOT).pr == github.event.issue.number",
                          "fromJSON(vars.LAND_ONE_SHOT).base == github.sha"):
            self.assertIn(condition, job["if"])
        self.assertEqual(job["environment"], "trusted")
        self.assertEqual(job["concurrency"], {"group":"land-native-one-shot", "cancel-in-progress":"false"})
        self.assertEqual(job["permissions"], {"contents":"write", "pull-requests":"read","issues":"read","actions":"read","checks":"read"})
        checkout, run = job["steps"]
        self.assertEqual(checkout["with"], {"ref":"${{ github.sha }}", "persist-credentials":"false"})
        self.assertEqual(run["env"], {"LAND_ONE_SHOT": "${{ vars.LAND_ONE_SHOT }}", "GH_TOKEN": "${{ github.token }}"})
        self.assertEqual(run["run"], "python3 -IB .github/scripts/land-once/land.py")


if __name__ == "__main__":
    unittest.main()
