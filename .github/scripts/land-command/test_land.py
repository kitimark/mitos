import copy
import http.client
from contextlib import redirect_stdout
from email.message import Message
import io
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
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import land
import report
sys.path.append(str(land.ROOT / "gate"))
import workflow_tree

NETWORK_GIT = land.network_git
SOURCE = "spec/topic#15"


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
                            "if [ \"$1 $2\" = 'api graphql' ]; then case \"$*\" in *'closingIssuesReferences(first:100) {'*'pageInfo { hasNextPage }'*'nodes { number state repository { databaseId nameWithOwner } }'*' -F pr=29') "
                            "echo read >> \"$ISSUE_LOG\"; cat \"$LINKED\" && test ! -e \"$LINKED.fail\";; *) cat \"$TRANSITIONS\";; esac; exit; fi\n"
                            "n=${8##*/}\nif [ \"$*\" = \"api --hostname github.com --method PATCH -H X-GitHub-Api-Version: 2026-03-10 repos/kitimark/mitos/issues/$n --input -\" ]; then "
                            "printf 'close %s %s\\n' \"$n\" \"$(cat)\" >> \"$ISSUE_LOG\"; cat \"$CLOSES/$n\" && test ! -e \"$CLOSES/$n.fail\"; exit; fi\n"
                            "test \"$*\" = 'pr checks 29 --repo kitimark/mitos --required --json name,bucket,state' || exit 90\ncat \"$CHECKS\"\n")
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
        self.conn.getresponse.return_value = self.reply(200, json.dumps({"merged": True, "sha": "b"*40}).encode())
        os.environ["PATH"] = str(self.root) + ":" + os.environ["PATH"]
        os.environ["CHECKS"] = str(self.root / "checks")
        os.environ["TRANSITIONS"] = str(self.root / "transitions")
        self.transitions = {"nodes":[]}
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

    def invoke(self, app_token="offline-app-push", workflow=False):
        run = land.run if workflow else land.main
        (self.root / "event.json").write_text(json.dumps(self.event))
        Path(os.environ["CHECKS"]).write_text(json.dumps([{"name":"gate", "bucket":"fail" if b == "approval" else b, "state":"ACTION_REQUIRED" if b == "approval" else "COMPLETED"} for b in self.buckets]))
        Path(os.environ["TRANSITIONS"]).write_text(json.dumps({"data":{"repository":{"pullRequest":{"timelineItems":self.transitions}}}}))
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
            response = {"ref": "refs/heads/" + ref, "object": {"type":"commit", "sha":self.tip(ref)}}
        elif re.fullmatch(r"issues/[0-9]+", path):
            response = self.issues[int(path[7:])]
        elif path == "pulls/29":
            response = {"number":29, "state":"open", "merged":False, "merged_at":None, "merge_commit_sha":None, "draft":False, "base":{"ref":"main","repo":self.event["repository"],"sha":self.base},
                        "head":{"ref":SOURCE,"repo":self.event["repository"],"sha":head},
                        "labels":[{"name":"spec-approved"}], "title":"Implement feature", "body":"Closes #25"}
        else:
            raise AssertionError("unexpected GET " + path)
        return self.transform(path, copy.deepcopy(response))

    def test_created_owner_comment_submits_one_exact_rebase_merge(self):
        self.rows.insert(0, dict(self.comment, id=3, body="/hold"))
        self.invoke()
        self.assertEqual(self.requests, [("PUT", f"/repos/{land.REPO}/pulls/29/merge", {"sha": self.head, "merge_method": "rebase"})])
        self.assertEqual(self.pushes, [])
        self.https.assert_called_once_with("api.github.com", timeout=30)

        self.assertEqual(self.tip("main"), self.base)

    def test_stale_source_replays_with_exact_lease_waits_for_new_ci_and_submits(self):
        self.advance_main()
        self.buckets = ["approval"]
        self.wait.side_effect = lambda _: Path(os.environ["CHECKS"]).write_text('[{"name":"gate","bucket":"pass","state":"SUCCESS"}]')
        self.invoke()
        candidate = self.tip(SOURCE)
        self.assertNotEqual(candidate, self.head)
        self.assertEqual(self.tip(candidate + "^"), self.base)
        self.assertEqual(self.git("diff", "--name-only", self.base, candidate), "src.py")
        self.assertEqual(len(self.pushes), 1)
        self.assertIn(f"--force-with-lease=refs/heads/{SOURCE}:{self.head}", self.pushes[0])
        self.assertEqual(self.pushes[0][-1], f"{candidate}:refs/heads/{SOURCE}")
        self.assertEqual(self.requests[0][2], {"sha": candidate, "merge_method": "rebase"})
        self.assertEqual(self.conn.request.call_args.kwargs["headers"]["Authorization"], "Bearer offline-placeholder")
        self.wait.assert_called_once()
        self.assertEqual(self.tip("main"), self.base)

    def test_behind_pr_reports_old_base_through_push_ci_and_submission(self):
        old_base = self.base
        self.advance_main()
        def stale_base(path, data):
            if path == "pulls/29":
                data["base"]["sha"] = old_base
            return data
        self.transform = stale_base
        self.invoke()
        candidate = self.tip(SOURCE)
        self.assertEqual(len(self.pushes), 1)
        self.assertNotEqual(candidate, self.head)
        self.assertEqual(self.tip(candidate + "^"), self.base)
        self.assertEqual(self.requests, [("PUT", "/repos/kitimark/mitos/pulls/29/merge",
                                         {"sha": candidate, "merge_method": "rebase"})])

    def test_foreign_push_wins_the_real_git_lease(self):
        self.advance_main()
        self.before_push = lambda *_: self.git("update-ref", f"refs/heads/{SOURCE}", self.base, self.head)
        with self.assertRaisesRegex(land.Stop, "Mitos App push failed"):
            self.invoke()
        self.assertEqual(self.requests, [])
        self.assertEqual(self.tip(SOURCE), self.base)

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

    def test_command_is_the_body_without_surrounding_whitespace(self):
        for body in ("/land\r\n", " \t/land\n"):
            self.requests.clear()
            self.comment["body"] = self.event["comment"]["body"] = body
            self.invoke()
            self.assertEqual([path for _, path, _ in self.requests], [f"/repos/{land.REPO}/pulls/29/merge"])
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
                land.publish(None, request, candidate, "offline-app-push")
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

    def test_publish_verifies_the_source_immediately_after_the_push(self):
        self.advance_main()
        def stale_readback(path, data):
            if self.pushes:
                self.assertEqual(path, "git/ref/heads/spec/topic%2315")
                data["object"]["sha"] = self.head
            return data
        self.transform = stale_readback
        with self.assertRaisesRegex(land.Stop, "branch moved"):
            self.invoke()
        self.assertEqual(len(self.pushes), 1)
        self.assertEqual(self.requests, [])

    def test_token_required_only_for_behind_source(self):
        self.invoke(app_token="")
        self.advance_main()
        with self.assertRaisesRegex(land.Stop, "push token is missing"):
            self.invoke(app_token="")
        self.assertEqual(len(self.requests), 1)
        self.assertEqual(self.pushes, [])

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

    def test_absent_checks_keep_waiting_and_bad_receipt_stops(self):
        self.buckets = []
        with self.assertRaisesRegex(AssertionError, "unexpected wait"):
            self.invoke()
        self.assertFalse(self.requests)
        self.buckets = ["pass"]
        self.conn.getresponse.return_value = self.reply(200, b'{"merged":true,"sha":"?"}')
        with self.assertRaisesRegex(land.Stop, "receipt"):
            self.invoke()
        self.assertEqual(len(self.requests), 1)

    def test_hold_after_replay_prevents_push(self):
        self.advance_main()
        original = land.git
        def git(*args, **kwargs):
            out = original(*args, **kwargs)
            if "rebase" in args:
                self.rows.append(dict(self.comment, id=30, body="/hold"))
            return out
        with patch.object(land, "git", git), self.assertRaisesRegex(land.Stop, "withdrew"):
            self.invoke()
        self.assertEqual((self.pushes,self.requests), ([],[]))

    def test_conflict_keeps_source_unchanged(self):
        (self.repo / "src.py").write_text("another change\n")
        self.advance_main()
        with self.assertRaises(RuntimeError):
            self.invoke()
        self.assertEqual(self.tip(SOURCE), self.head)
        self.assertEqual((self.pushes,self.requests), ([],[]))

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

    def test_transient_response_rechecks_then_submits_identical_put(self):
        self.conn.getresponse.side_effect = [
            self.reply(500, b'{"message":"Internal Server Error"}'),
            self.reply(200, json.dumps({"merged": True, "sha": self.head}).encode())]
        self.wait.side_effect = None
        log = self.root / "summary"
        with patch.dict(os.environ, GITHUB_STEP_SUMMARY=str(log)), patch.object(report, "post") as notify:
            self.invoke(workflow=True)
        self.assertEqual(self.requests, [self.requests[0]] * 2)
        self.wait.assert_called_once_with(2)
        self.assertIn("attempt 1/3: HTTP 500, request ID ABCD:123:4:56:78, Internal Server Error", log.read_text())
        notify.assert_not_called()

    def test_unknown_or_transient_after_merge_has_no_second_put_or_notice(self):
        for result in (http.client.RemoteDisconnected(), self.reply(500, b"{}"),
                       self.wire_reply(b"Content-Length: 5000\r\n", b"x" * 4097), self.wire_reply(b"", b"{}")):
            self.requests.clear()
            self.conn.getresponse.side_effect = [result]
            def merged(path, data):
                if self.requests and path == "pulls/29":
                    data.update(state="closed", merged=True, merged_at=self.comment["created_at"], merge_commit_sha=self.head)
                if self.requests and path == "git/ref/heads/main":
                    data["object"]["sha"] = self.head
                return data
            self.transform = merged
            with patch.object(report, "post") as notify:
                self.invoke(workflow=True)
            notify.assert_not_called()
            self.assertEqual(len(self.requests), 1)
        self.wait.assert_not_called()

    def test_unreadable_or_contradictory_readback_stops(self):
        self.conn.getresponse.return_value = self.reply(503, b"{}")
        for field, value in (("merged", None), ("merged_at", self.after), ("number", 99), ("state", "closed")):
            self.requests.clear()
            self.transform = lambda path, data: dict(data, **{field:value}) if self.requests and path == "pulls/29" else data
            with patch.object(report, "post") as notify, self.assertRaises(SystemExit):
                self.invoke(workflow=True)
            self.assertEqual(len(self.requests), 1)
            self.assertIn("outcome could not be confirmed", notify.call_args.args[1])
        self.wait.assert_not_called()

    def test_owner_refs_and_checks_are_fresh_after_backoff(self):
        for change in ("hold", "head", "main", "ci", "target"):
            self.requests.clear()
            self.rows = [self.comment]
            self.transform = lambda path, data: data
            def changed(_):
                if change == "hold":
                    self.rows.append(dict(self.comment, id=17, body="/hold"))
                elif change == "ci":
                    Path(os.environ["CHECKS"]).write_text('[{"name":"gate","bucket":"pending","state":"PENDING"}]')
                else:
                    def moved(path, data):
                        if path == "pulls/29" and change == "target":
                            data["base"]["ref"] = "elsewhere"
                        if path == "git/ref/heads/" + ("main" if change == "main" else "spec/topic%2315"):
                            data["object"]["sha"] = "1" * 40
                        return data
                    self.transform = moved
            self.wait.side_effect = changed
            self.conn.getresponse.return_value = self.reply(502, b"{}")
            with patch.object(report, "post") as notify, self.assertRaises(SystemExit):
                self.invoke(workflow=True)
            self.assertEqual(len(self.requests), 1, change)
            notify.assert_called_once()

    def test_incomplete_transient_response_stops_after_readback(self):
        reply = self.reply(503, b"")
        reply.read.side_effect = TimeoutError()
        self.conn.getresponse.return_value = reply
        log = self.root / "summary"
        with patch.dict(os.environ, GITHUB_STEP_SUMMARY=str(log)), self.assertRaisesRegex(land.Stop, "outcome unknown"):
            self.invoke()
        self.assertIn("HTTP 503, request ID ABCD:123:4:56:78", log.read_text())
        self.assertEqual(len(self.requests), 1)
        self.wait.assert_not_called()

    def test_false_success_receipt_cannot_confirm_an_open_pr(self):
        self.conn.getresponse.return_value = self.reply(200, json.dumps({"merged":False, "sha":self.head}).encode())
        with self.assertRaisesRegex(land.Stop, "invalid receipt"):
            self.invoke()
        self.assertEqual(len(self.requests), 1)
        self.wait.assert_not_called()

    def wire_reply(self, headers, body, *, end_headers=b"\r\n"):
        sock = Mock()
        sock.makefile.return_value = io.BytesIO(b"HTTP/1.1 503 Unavailable\r\n" + headers + end_headers + body)
        reply = http.client.HTTPResponse(sock)
        reply.begin()
        return reply

    def assert_wire_readback_only(self, headers, body, *, end_headers=b"\r\n"):
        self.requests.clear()
        self.conn.getresponse.return_value = self.wire_reply(headers, body, end_headers=end_headers)
        with patch.object(land, "merged_or_open", wraps=land.merged_or_open) as reconcile:
            with self.assertRaisesRegex(land.Stop, "outcome unknown"):
                self.invoke()
            reconcile.assert_called_once()
        self.assertEqual(len(self.requests), 1)
        self.wait.assert_not_called()

    def test_incomplete_or_oversized_wire_response_only_reconciles(self):
        cap = b"x" * 4097
        for headers, body in [(b"Content-Length: 50\r\n", b"{}"),
                              (b"Content-Length: 5000\r\n", cap),
                              (b"Content-Length: 5000\r\n", cap + b"y" * 903),
                              (b"", cap + b"y"), (b"Transfer-Encoding: chunked\r\n", b"1001\r\n" + cap + b"\r\n")]:
            with self.subTest(headers=headers, length=len(body)):
                self.assert_wire_readback_only(headers, body)

    def test_ambiguous_wire_framing_only_reconciles(self):
        chunk = b"2\r\n{}\r\n0\r\n\r\n"
        for headers, body in [(b"", b"{}"), (b"Connection: close\r\n", b"{}"),
                              (b"Content-Length: x\r\n", b"{}"), (b"Content-Length: +2\r\n", b"{}"),
                              (b"Content-Length: 2, 2\r\n", b"{}"), (b"Content-Length: 2\r\nContent-Length: 2\r\n", b"{}"),
                              (b"Content-Length: 2\r\nContent-Length: 3\r\n", b"{}"),
                              (b"Transfer-Encoding: chunked\r\n", chunk),
                              (b"Content-Length: 2\r\nTransfer-Encoding: chunked\r\n", chunk),
                              (b"Content-Length: 2\r\nTransfer-Encoding: unknown\r\n", b"{}"),
                              (b"Content-Length: 2\r\nMalformed Header\r\nTransfer-Encoding: chunked\r\n", b"{}")]:
            with self.subTest(headers=headers):
                self.assert_wire_readback_only(headers, body)

    def test_empty_body_or_eof_inside_headers_only_reconciles(self):
        for terminator in (b"\r\n", b""):
            with self.subTest(terminator=terminator):
                self.assert_wire_readback_only(b"Content-Length: 0\r\n", b"", end_headers=terminator)

    def test_complete_fixed_length_wire_response_at_limit_permits_retry(self):
        body = b"{}" + b" " * 4094
        self.wait.side_effect = None
        self.conn.getresponse.side_effect = [self.wire_reply(b"Content-Length: 4096\r\n", body),
            self.reply(200, json.dumps({"merged": True, "sha": self.head}).encode())]
        self.invoke()
        self.assertEqual(len(self.requests), 2)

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
                land.merged_or_open(req, self.head)
        for outcome in (dict(comparison, status="diverged"), dict(comparison, merge_base_commit={"sha":self.base})):
            with patch.object(land, "get", side_effect=[pr, main, outcome]), self.assertRaises(land.Stop):
                land.merged_or_open(req, self.head)
        with patch.object(land, "get", side_effect=[pr, main, comparison]) as api:
            self.assertTrue(land.merged_or_open(req, self.head))
            self.assertEqual(api.call_args.args, ("compare/" + "c"*40 + "..." + "d"*40 + "?per_page=1",))

    def test_response_reconciled_again_after_backoff(self):
        self.conn.getresponse.return_value = self.reply(503, b"{}")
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

    def test_retry_checks_current_refs_again_after_green(self):
        self.conn.getresponse.return_value = self.reply(503, b"{}")
        self.wait.side_effect = None
        def green(req):
            if self.requests:
                self.advance_main()
            return True
        with patch.object(land, "green", green), self.assertRaisesRegex(land.Stop, "branch moved"):
            self.invoke()
        self.assertEqual(len(self.requests), 1)

    def test_terminal_error_is_bounded_and_reported_only_once(self):
        self.wait.side_effect = None
        self.conn.getresponse.side_effect = [
            self.reply(503, b"{invalid", "BAD\n::error::"),
            self.reply(504, b'{"message":"arbitrary text"}'),
            self.reply(500, b'{"message":"ghs_password https://example.test ::error::"}')]
        log = self.root / "summary"
        with patch.dict(os.environ, GITHUB_STEP_SUMMARY=str(log)), patch.object(report, "post") as notify, self.assertRaises(SystemExit):
            self.invoke(workflow=True)
        self.assertEqual([c.args[0] for c in self.wait.call_args_list], [2, 4])
        self.assertEqual(len(self.requests), 3)
        notify.assert_called_once()
        pr, body = notify.call_args.args
        self.assertEqual(pr, 29)
        self.assertIn("all three", body)
        self.assertIn("https://github.com/kitimark/mitos/actions/runs/121", body)
        self.assertEqual(log.read_text().count("no safe API message"), 3)
        for fragment in ("ghs_", "example.test", "::error", "Internal Server Error", "{invalid"):
            self.assertNotIn(fragment, log.read_text() + body)

    def test_early_actionable_failure_and_failed_notification_preserve_summary(self):
        (self.repo / "src.py").write_text("conflict\n")
        self.advance_main()
        log = self.root / "summary"
        with patch.dict(os.environ, GITHUB_STEP_SUMMARY=str(log)), patch.object(report, "post", side_effect=TimeoutError) as notify:
            with self.assertRaises(SystemExit):
                self.invoke(workflow=True)
        notify.assert_called_once()
        self.assertIn("local Git rebase failed", log.read_text())
        self.assertIn("Resolve any conflicts", log.read_text())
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
        for receipt in (self.reply(200, json.dumps({"merged": True, "sha": self.head}).encode()), http.client.RemoteDisconnected()):
            with self.subTest(receipt=receipt):
                self.requests.clear()
                self.calls.clear()
                self.conn.getresponse.side_effect = [receipt]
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
                ("unknown", [http.client.RemoteDisconnected()], ["pass"]),
                ("invalid receipt", [self.reply(200, json.dumps({"merged": False, "sha": self.head}).encode())], ["pass"]),
                ("exhausted", [self.reply(503, b"{}") for _ in range(3)], ["pass"]),
                ("unconfirmed", [self.reply(503, b"{}")], ["pass"]),
                ("checks", [], ["fail"])):
            with self.subTest(outcome=name):
                self.requests.clear()
                self.calls.clear()
                self.conn.getresponse.side_effect = replies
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

    def test_workflow(self):
        wf = workflow_tree.load(land.ROOT / ".github/workflows/land-command.yml")
        self.assertEqual(wf["on"], {"issue_comment":{"types":["created"]}})
        self.assertEqual(wf["permissions"], {})
        self.assertEqual(set(wf["jobs"]), {"land"})
        job = wf["jobs"]["land"]
        self.assertEqual(job["concurrency"], {"group":"land-owner-commands", "queue":"max"})
        for guard in ("github.actor_id == '31288625'", "github.run_attempt == 1", "github.ref == 'refs/heads/main'"):
            self.assertIn(guard, job["if"])
        self.assertEqual(job["permissions"], {"contents":"write","pull-requests":"write","issues":"write","actions":"read","checks":"read"})
        self.assertEqual(job["environment"], "trusted")
        self.assertEqual(job["steps"][0]["with"], {"ref":"${{ github.sha }}", "persist-credentials":"false"})
        self.assertEqual(job["steps"][1]["run"], "python3 -IB .github/scripts/land-command/land.py prepare")
        app = next(step["with"] for step in job["steps"] if step.get("id") == "app")
        self.assertEqual({key: value for key, value in app.items() if key.startswith("permission-")},
                         {"permission-contents": "write"})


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
