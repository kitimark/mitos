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
        self.claims = [{"id": 121, "display_title": "Land one-shot PR 29", "run_attempt": 1}]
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
        self.enterContext(patch.object(http.client, "HTTPSConnection", return_value=self.conn))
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
                self.before_push()
        subprocess.run(["git", local.git_dir, "-c", "protocol.file.allow=always", *args], check=True, capture_output=True)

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
            response = {"total_count": 1, "jobs": [{"id": 47, "name": "gate", "run_id": 33, "run_attempt": 2, "head_sha": head,
                        "html_url": land.WEB + "/actions/runs/33/job/47", "check_run_url": land.API + "/check-runs/55",
                        "status": "completed", "conclusion": "success"}]}
        elif path == "check-runs/55":
            response = {"id": 55, "url": land.API + "/check-runs/55", "name": "gate", "app": {"id": 15368},
                        "check_suite": {"id": 44}, "head_sha": head, "details_url": land.WEB + "/actions/runs/33/job/47",
                        "status": "completed", "conclusion": "success"}
        else:
            raise AssertionError("unexpected GET " + path)
        return self.transform(path, copy.deepcopy(response))

    def test_created_owner_comment_submits_one_exact_rebase_merge(self):
        self.invoke()
        self.assertEqual(self.requests, [("PUT", f"/repos/{land.REPO}/pulls/29/merge", {"sha": self.head, "merge_method": "rebase"})])
        self.assertEqual(self.pushes, [])
        self.assertIn("check-runs/55", self.calls)
        self.assertEqual(self.tip("main"), self.base)

    def test_stale_source_replays_with_exact_lease_waits_for_new_ci_and_submits(self):
        self.advance_main()
        def pending(path, data):
            if "ci.yml/runs?" in path and not self.wait.called:
                data["workflow_runs"][1]["status"] = "queued"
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
        self.before_push = lambda: self.git("update-ref", f"refs/heads/{land.SOURCE}", self.base, self.head)
        with self.assertRaises(subprocess.CalledProcessError):
            self.invoke()
        self.assertEqual(self.requests, [])
        self.assertEqual(self.tip(land.SOURCE), self.base)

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
                    data["total_count"] = 2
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

    def test_workflow_only_wakes_armed_created_comments_on_main(self):
        workflow = yaml.load((land.ROOT / ".github/workflows" / land.WORKFLOW).read_text(), Loader=yaml.BaseLoader)
        self.assertEqual(workflow["on"], {"issue_comment": {"types": ["created"]}})
        job = workflow["jobs"]["land"]
        for condition in ("github.repository_id == '1448527965'", "github.ref == 'refs/heads/main'", "github.run_attempt == 1",
                          "github.actor_id == '31288625'", "fromJSON(vars.LAND_ONE_SHOT).pr == github.event.issue.number",
                          "fromJSON(vars.LAND_ONE_SHOT).base == github.sha"):
            self.assertIn(condition, job["if"])
        self.assertEqual(job["environment"], "trusted")
        self.assertEqual(job["concurrency"], {"group":"land-native-one-shot", "cancel-in-progress":"false"})
        self.assertEqual(job["permissions"], {"contents":"write", "pull-requests":"read","issues":"read","actions":"read","checks":"read"})
        checkout, run = job["steps"]
        self.assertEqual(checkout["with"], {"ref":"${{ github.sha }}", "persist-credentials":"false"})
        self.assertEqual(run["run"], "python3 -IB .github/scripts/land-once/land.py")


if __name__ == "__main__":
    unittest.main()
