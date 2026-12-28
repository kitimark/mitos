"""No network. Exercise the adapter, the real Lean policy and exact API reads."""
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import dispatch as d

BASE, HEAD = "a" * 40, "b" * 40
STAMP = "2026-01-02T03:04:05Z"
BEFORE = "2026-01-02T03:04:04Z"
OWNER = dict(login="kitimark", id=d.OWNER, type="User")
REPO = dict(full_name=d.REPO, id=d.ID, default_branch="main", owner=OWNER)


class Clock(datetime):
    @classmethod
    def now(cls, zone):
        return cls(2026, 1, 2, 3, 4, 6, tzinfo=timezone.utc)


class Dispatch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lib = cls.enterClassContext(tempfile.TemporaryDirectory())
        compiled = d.compile_policy(lib)
        cls.enterClassContext(patch.object(d, "compile_policy", return_value=compiled))

    def setUp(self):
        folder = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(patch.object(d, "datetime", Clock))
        self.enterContext(patch.dict(os.environ, GITHUB_REPOSITORY=d.REPO, GITHUB_REPOSITORY_ID=str(d.ID),
            GITHUB_EVENT_PATH=str(folder / "event"), GITHUB_OUTPUT=str(folder / "output"),
            GITHUB_EVENT_NAME="issue_comment", GITHUB_RUN_ATTEMPT="1", GITHUB_RUN_ID="77",
            GITHUB_REF="refs/heads/main", GITHUB_ACTOR_ID=str(d.OWNER), GITHUB_ACTOR="kitimark",
            GITHUB_WORKFLOW_REF=f"{d.REPO}/{d.WORKFLOW}@refs/heads/main", GITHUB_WORKFLOW_SHA=BASE,
            GITHUB_SHA=BASE, BENCH_HEAD_SHA=HEAD, BENCH_BASE=BASE))
        comment = dict(id=9, user=OWNER, issue_url=d.API + "/issues/42", body="/bench",
                       created_at=STAMP, updated_at=STAMP)
        self.event = dict(repository=REPO, sender=OWNER, comment=comment, action="created",
            issue=dict(state="open", number=42, pull_request=dict(url=d.API + "/pulls/42")))
        self.comments = [dict(comment)]
        self.pull = dict(number=42, state="open", draft=False, base=dict(repo=REPO, ref="main", sha=BASE),
                         head=dict(repo=REPO, ref="test/pr", sha=HEAD))
        self.runs = [dict(id=77, display_title="Sample PR 42 request 9", actor=OWNER,
                          repository=REPO, head_sha=BASE, path=d.WORKFLOW, run_attempt=1, event="issue_comment")]
        self.activity = [dict(ref="refs/heads/test/pr", after=HEAD, timestamp=BEFORE)]
        self.changes = []
        self.enterContext(patch.object(subprocess, "check_output", self.fake))
        self.save()

    def save(self):
        Path(os.environ["GITHUB_EVENT_PATH"]).write_text(json.dumps(self.event))

    def fake(self, args, **kw):
        if args[4] == "graphql":
            self.assertEqual(args[:6], ["gh", "api", "--hostname", "github.com", "graphql", "-f"])
            self.assertEqual(args[7:], ["-F", "pr=42", "-f", "since=" + STAMP])
            for kind in ("BASE_REF_CHANGED", "AUTOMATIC_BASE_CHANGE_SUCCEEDED", "CLOSED",
                         "REOPENED", "READY_FOR_REVIEW", "CONVERT_TO_DRAFT"):
                self.assertIn(kind + "_EVENT", args[6])
            return json.dumps(dict(data=dict(repository=dict(pullRequest=dict(
                timelineItems=dict(nodes=self.changes)))))).encode()
        self.assertEqual(args[:-1], ["gh", "api", "--hostname", "github.com", "--method",
                                     "GET", "-H", "Cache-Control: no-cache"])
        reads = {
            "pulls/42": self.pull,
            "activity?ref=refs%2Fheads%2Ftest%2Fpr&direction=desc&per_page=100": self.activity,
            "actions/workflows/bench.yml/runs?actor=kitimark&event=issue_comment&created=%3E%3D2026-01-02T03%3A04%3A05Z&per_page=100":
                dict(total_count=len(self.runs), workflow_runs=self.runs),
            "issues/42/comments?since=2026-01-02T03%3A04%3A04Z&per_page=100": self.comments,
        }
        table = {"repos/kitimark/mitos/" + k: v for k, v in reads.items()}
        self.assertIn(args[-1], table)
        return json.dumps(table[args[-1]]).encode()

    def test_command(self):
        for row in json.loads(Path("tools/PRTest/grammar.json").read_text()):
            self.event["comment"]["body"] = row["body"]
            self.save()
            output = Path(os.environ["GITHUB_OUTPUT"])
            output.write_text("")
            d.main("filter")
            self.assertEqual(output.read_text(), "sample=true\n" if row["bench"] == "sample" else "")

    def test_delivery(self):
        self.comments.append(dict(self.comments[0], id=10, body="/hold"))
        self.runs.append(dict(self.runs[0], id=78))
        d.main("request")
        self.assertEqual(Path(os.environ["GITHUB_OUTPUT"]).read_text(), f"head={HEAD}\n")
        self.assertEqual(d.recheck(), dict(pr=42, run=77, comment=9, base=BASE, head=HEAD))
        self.runs[1]["id"] = 76
        with self.assertRaises(subprocess.CalledProcessError):
            d.recheck()

    def test_snapshot(self):
        # Neither a stale PR base nor a push while queued can replace a requested SHA.
        self.pull["base"]["sha"] = "c" * 40
        self.push("d" * 40)
        d.main("request")
        self.assertEqual(Path(os.environ["GITHUB_OUTPUT"]).read_text(), f"head={HEAD}\n")
        for base, head in [(HEAD, BASE), ("e" * 40, "f" * 40)]:
            self.pull["base"]["sha"] = base
            self.push(head)
            self.assertEqual(d.recheck(), dict(pr=42, run=77, comment=9, base=BASE, head=HEAD))

    def push(self, sha):
        self.pull["head"]["sha"] = sha
        self.activity.insert(0, dict(ref="refs/heads/test/pr", after=sha, timestamp="2026-01-02T03:04:06Z"))

    def test_request_time(self):
        # Any prefix of later pushes leaves the selected commit unchanged.
        for n in range(100):
            self.assertEqual(d.requested_head("test/pr", STAMP), HEAD)
            self.push(f"{n+1:040x}")
        self.activity = self.activity[:100]
        with self.assertRaises(ValueError):
            d.requested_head("test/pr", STAMP)

    def test_missing_or_substituted_snapshot(self):
        for rows in [[], [dict(self.activity[0], ref="refs/heads/other")]]:
            with patch.object(self, "activity", rows), self.assertRaises(ValueError):
                d.main("request")
        for sha in ["0" * 40, "invalid"]:
            with patch.dict(self.activity[0], after=sha), self.assertRaises(subprocess.CalledProcessError):
                d.main("request")
        self.assertFalse(Path(os.environ["GITHUB_OUTPUT"]).exists())
        with patch.dict(self.activity[0], after="c" * 40), self.assertRaises(subprocess.CalledProcessError):
            d.recheck()

    def test_identity(self):
        for target, change in [
                (os.environ, dict(GITHUB_RUN_ATTEMPT="2")), (os.environ, dict(GITHUB_WORKFLOW_SHA=HEAD)),
                (os.environ, dict(GITHUB_ACTOR_ID="8")),
                (self.event, dict(action="edited")), (self.event["comment"], dict(updated_at=BEFORE)),
                (self.event["comment"], dict(user=dict(OWNER, type="Bot"))),
                (self.event["comment"], dict(performed_via_github_app={"id": 1})),
                (self.event["issue"], dict(draft=True)),
                (self.event["issue"], dict(pull_request={})), (self.pull["base"], dict(ref="dev")),
                (self.pull["head"], dict(repo=dict(REPO, id=43))),
                (self.pull["head"], dict(repo=dict(REPO, full_name="fork/mitos"))),
                (self.pull["base"], dict(repo=dict(REPO, full_name="fork/mitos"))),
                (self.pull["head"], dict(ref="main")),
                (self.runs[0], dict(head_sha=HEAD)), (self.comments[0], dict(updated_at=BEFORE)),
                (self.comments[0], dict(body=" /bench"))]:
            with self.subTest(change=change), patch.dict(target, change):
                self.save()
                with self.assertRaises((KeyError, ValueError)):
                    d.recheck()
        self.changes = [{"__typename": "BaseRefChangedEvent"}]
        with self.assertRaises(ValueError):
            d.recheck()
        self.changes.clear()
        self.activity[0]["timestamp"] = STAMP
        with self.assertRaises(ValueError):
            d.recheck()

    def test_decision(self):
        for target, change in [(self.pull, dict(draft=True)), (self.pull, dict(state="closed")),
                               (os.environ, dict(BENCH_BASE=HEAD)), (os.environ, dict(BENCH_HEAD_SHA=BASE))]:
            with patch.dict(target, change), self.assertRaises(subprocess.CalledProcessError):
                d.recheck()
        self.comments.append(dict(self.comments[0], id=10))
        with self.assertRaises(subprocess.CalledProcessError):
            d.recheck()
        self.comments.clear()
        with self.assertRaises(subprocess.CalledProcessError):
            d.recheck()


if __name__ == "__main__":
    unittest.main()
