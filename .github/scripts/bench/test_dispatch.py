"""No network. Exercise the adapter, the real Lean policy and exact API reads."""
from datetime import datetime, timedelta, timezone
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
        return cls(2026, 1, 2, 3, 4, 10, tzinfo=timezone.utc)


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
            GITHUB_STEP_SUMMARY=str(folder / "summary"),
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
        self.activity = BEFORE
        self.head_activity = BEFORE
        self.tips = {"main": BASE, "test/pr": HEAD}
        self.comparison = dict(base_commit=dict(sha=BASE), merge_base_commit=dict(sha=BASE))
        self.changes = []
        self.enterContext(patch.object(subprocess, "check_output", self.fake))
        self.save()

    def save(self):
        Path(os.environ["GITHUB_EVENT_PATH"]).write_text(json.dumps(self.event))

    def fake(self, args, **kw):
        created = self.event["comment"]["created_at"]
        if args[4] == "graphql":
            self.assertEqual(args[:6], ["gh", "api", "--hostname", "github.com", "graphql", "-f"])
            self.assertEqual(args[7:], ["-F", "pr=42", "-f", "since=" + created])
            for kind in ("BASE_REF_CHANGED", "AUTOMATIC_BASE_CHANGE_SUCCEEDED", "CLOSED",
                         "REOPENED", "READY_FOR_REVIEW", "CONVERT_TO_DRAFT"):
                self.assertIn(kind + "_EVENT", args[6])
            return json.dumps(dict(data=dict(repository=dict(pullRequest=dict(
                timelineItems=dict(nodes=self.changes)))))).encode()
        self.assertEqual(args[:-1], ["gh", "api", "--hostname", "github.com", "--method",
                                     "GET", "-H", "Cache-Control: no-cache"])
        when = created.replace(":", "%3A")
        prior = datetime.fromisoformat(created) - timedelta(seconds=1)
        since = prior.strftime("%Y-%m-%dT%H:%M:%SZ").replace(":", "%3A")
        reads = {
            "pulls/42": self.pull,
            f"compare/{self.tips['main']}...{self.tips['test/pr']}?per_page=1": self.comparison,
            f"actions/workflows/bench.yml/runs?actor=kitimark&event=issue_comment&created=%3E%3D{when}&per_page=100":
                dict(total_count=len(self.runs), workflow_runs=self.runs),
            f"issues/42/comments?since={since}&per_page=100": self.comments,
        }
        for name, rev in self.tips.items():
            ref = "refs/heads/" + name
            reads["git/ref/heads/" + name] = dict(ref=ref, object=dict(type="commit", sha=rev))
            reads["activity?ref=" + ref.replace("/", "%2F") + "&direction=desc&per_page=1"] = [
                dict(ref=ref, after=rev, timestamp=self.activity if name == "main" else self.head_activity)]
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

    def test_behind_before_setup(self):
        # Both tips predate the comment, but the head omits a newer main commit.
        self.comparison["merge_base_commit"]["sha"] = "c" * 40
        with self.assertRaisesRegex(ValueError, "Rebase"):
            d.main("request")
        self.assertFalse(Path(os.environ["GITHUB_OUTPUT"]).exists())
        self.assertIn("new `/bench`", Path(os.environ["GITHUB_STEP_SUMMARY"]).read_text())
        with self.assertRaisesRegex(ValueError, "Rebase"):
            d.recheck()

    def new_request(self, run, comment, stamp):
        base = self.tips["main"]
        os.environ.update(GITHUB_RUN_ID=str(run), GITHUB_SHA=base, GITHUB_WORKFLOW_SHA=base,
                          BENCH_BASE=base, BENCH_HEAD_SHA=self.tips["test/pr"])
        self.event["comment"].update(id=comment, created_at=stamp, updated_at=stamp)
        self.comments = [dict(self.event["comment"])]
        self.runs = [dict(self.runs[0], id=run, head_sha=base, display_title=f"Sample PR 42 request {comment}")]
        self.save()

    def test_main_moves_then_rebase_and_request_again(self):
        self.assertEqual(d.authorize(None)["head"], HEAD)
        base, head = "c" * 40, "d" * 40
        self.tips["main"] = self.pull["base"]["sha"] = base
        self.activity = "2026-01-02T03:04:06Z"
        with self.assertRaisesRegex(ValueError, "main tip changed"):
            d.recheck()

        # A new delivery on the new main still needs a head that includes it.
        self.new_request(78, 10, "2026-01-02T03:04:07Z")
        # The PR API may still return the old base while the ref is already current.
        with patch.dict(self.pull["base"], sha=BASE), self.assertRaisesRegex(ValueError, "live main tip"):
            d.authorize(None)
        self.comparison["base_commit"]["sha"] = base
        with self.assertRaisesRegex(ValueError, "Rebase"):
            d.authorize(None)

        self.tips["test/pr"] = self.pull["head"]["sha"] = head
        self.comparison["merge_base_commit"]["sha"] = base
        self.head_activity = "2026-01-02T03:04:08Z"
        with self.assertRaisesRegex(ValueError, "PR tip changed"):
            d.authorize(None)
        self.new_request(79, 11, "2026-01-02T03:04:09Z")
        d.main("request")
        self.assertEqual(Path(os.environ["GITHUB_OUTPUT"]).read_text(), f"head={head}\n")
        self.assertEqual(d.recheck(), dict(pr=42, run=79, comment=11, base=base, head=head))

    def test_bad_comparison(self):
        for change in [dict(base_commit=dict(sha=HEAD)), dict(merge_base_commit={}),
                       dict(merge_base_commit=dict(sha="bad"))]:
            with self.subTest(change=change), patch.dict(self.comparison, change):
                with self.assertRaises((KeyError, ValueError)):
                    d.main("request")
        self.assertFalse(Path(os.environ["GITHUB_OUTPUT"]).exists())

    def test_identity(self):
        for target, change in [
                (os.environ, dict(GITHUB_RUN_ATTEMPT="2")), (os.environ, dict(GITHUB_WORKFLOW_SHA=HEAD)),
                (os.environ, dict(GITHUB_ACTOR_ID="8")), (os.environ, dict(BENCH_BASE=HEAD)),
                (self.event, dict(action="edited")), (self.event["comment"], dict(updated_at=BEFORE)),
                (self.event["comment"], dict(user=dict(OWNER, type="Bot"))),
                (self.event["comment"], dict(performed_via_github_app={"id": 1})),
                (self.event["issue"], dict(draft=True)),
                (self.event["issue"], dict(pull_request={})), (self.pull["base"], dict(ref="dev")),
                (self.pull["head"], dict(repo=dict(REPO, id=43))),
                (self.pull["head"], dict(repo=dict(REPO, full_name="fork/mitos"))),
                (self.pull["head"], dict(sha=BASE)), (self.pull["base"], dict(sha=HEAD)),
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
        self.activity = STAMP
        with self.assertRaises(ValueError):
            d.recheck()

    def test_decision(self):
        for target, change in [(self.pull, dict(draft=True)), (self.pull, dict(state="closed")),
                               (os.environ, dict(BENCH_HEAD_SHA=BASE))]:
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
