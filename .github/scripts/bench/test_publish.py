"""Replay the actual Lean pack and report entrypoints, with no live GitHub calls."""
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import publish

REQUEST = dict(pr=6, comment=9, run=42, base="a" * 40, head="b" * 40)
RUN = subprocess.run


def comparison():
    reference = dict(files=390, facts=1370, edges=2, unresolved=1366, failed=0, skipped=0,
                     jsonSha256="7c96b22f19939d852184b88834563e4d423d56e2c398d2092403f050175d50e8",
                     markdownSha256="5f796a21bb4d8fa234aa9d58182f7db68beab1a9f34466e1e5585e48157f82a8")
    plan = dict(base=REQUEST["base"], head=REQUEST["head"], full=False, headFirst=False)
    rows = []
    for pair in range(1, 8):
        mode = "first" if pair <= 5 else "prime" if pair == 6 else "warm"
        for side in (["base", "head"] if pair in (1, 3, 5, 6) else ["head", "base"]):
            rows.append(dict(job=dict(pair=pair if pair <= 5 else 0, side=side, mode=mode),
                             status=0, programSha256=("c" if side == "base" else "d") * 64,
                             evidence=reference, wallMs=900 if side == "base" else 600,
                             cacheHits=390 if mode == "warm" else 0,
                             launches=0 if mode == "warm" else 390, phasesMs=["@attacker"]))

    def stats(n):
        return dict(minMs=n, maxMs=n, medianMs=n)

    summary = dict(outcome="equivalent", firstScans="faster", matchingEvidence=reference,
                   speedup="repeatable", pairs=[dict(baseMs=900, headMs=600)] * 5,
                   base=stats(900), head=stats(600))
    records = Path("examples/acme/accepted")
    accepted = sorted([f.stem, hashlib.sha256(f.read_bytes()).hexdigest()] for f in records.glob("*.json"))
    return dict(schema="mitos-bench/1", harness=REQUEST["base"], rows=rows, summary=summary,
                plan=dict(profile="sample", request=plan, accepted=accepted))


def zipped(data, name="bench.json"):
    out = io.BytesIO()
    with zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED) as archive:
        archive.writestr(name, data)
    return out.getvalue()


def prior(comment, uid=41898282):
    return dict(id=11, issue_url="https://api.github.com/repos/kitimark/mitos/issues/6",
                user=dict(id=uid, type="Bot", login="github-actions[bot]"),
                body=f"<!-- mitos-bench:sample:{comment} -->\n@attacker")


class Publisher(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder)
            (path / "compare").mkdir()
            (path / "compare/comparison.json").write_text(json.dumps(comparison()))
            (path / "event").write_text('{"issue":{"number":6},"comment":{"id":9}}')
            with patch.dict(os.environ, RUNNER_TEMP=folder, GITHUB_EVENT_PATH=str(path / "event"),
                            GITHUB_RUN_ATTEMPT="1", GITHUB_RUN_ID="42",
                            BENCH_HEAD_SHA=REQUEST["head"], BENCH_BASE=REQUEST["base"]):
                publish.pack()
            cls.receipt = (path / "bench.json").read_bytes()

    def setUp(self):
        self.pages = [[prior(1, uid=8)]]
        self.writes = []
        self.item = dict(id=7, name="bench-sample", expired=False, workflow_run={"id": 42}, size_in_bytes=1024)
        self.data = zipped(self.receipt)
        self.enterContext(patch.dict(os.environ, GH_TOKEN="unused", BENCH_RESULT="success",
                                     BENCH_DIGEST=hashlib.sha256(self.data).hexdigest()))
        self.check = self.enterContext(patch.object(publish, "recheck", return_value=REQUEST))
        self.enterContext(patch.object(subprocess, "run", self.fake))

    def fake(self, args, **kw):
        if args[0] == "lean":
            self.assertNotIn("GH_TOKEN", kw["env"])
            return RUN(args, **kw)
        self.assertEqual(args[:5], ["gh", "api", "--hostname", "github.com", "--method"])
        method, path = args[5], args[8]
        repo = "repos/kitimark/mitos/"
        comments = repo + "issues/6/comments"
        if method == "GET":
            if path == repo + "actions/runs/42/artifacts?name=bench-sample":
                data = dict(total_count=1, artifacts=[self.item])
            elif path == repo + "actions/artifacts/7/zip":
                kw["stdout"].write(self.data)
                return
            else:
                self.assertEqual(path, comments + "?per_page=100")
                self.assertEqual(args[9:], ["--paginate", "--jq", "@json"])
                return subprocess.CompletedProcess(args, 0, stdout=b"".join(
                    json.dumps(page).encode() + b"\n" for page in self.pages))
        else:
            self.assertIn((method, path), [("POST", comments), ("PATCH", repo + "issues/comments/11")])
            self.assertEqual(args[9:], ["--input", "-"])
            body = json.loads(kw["input"])["body"]
            self.writes.append((method, body))
            data = dict(id=11, body=body)
        return subprocess.CompletedProcess(args, 0, stdout=json.dumps(data).encode())

    def test_single_comment(self):
        self.assertNotIn(b"@attacker", self.receipt)
        self.assertTrue(publish.publish())
        self.assertEqual(self.check.call_count, 2)
        [(method, body)] = self.writes
        self.assertEqual(method, "POST")
        self.assertIn("https://github.com/kitimark/mitos/actions/runs/42", body)
        self.assertIn(f"Requested commits · Base `{REQUEST['base']}` · Head `{REQUEST['head']}`", body)
        self.assertIn("Base 900 ms (900–900)", body)
        self.assertIn("Head 600 ms (600–600)", body)
        self.assertIn("Speedup is repeatable.", body)
        self.assertTrue(body.endswith("\n\n---\n_Generated by Codex_"))
        self.pages.append([prior(8)])
        os.environ["BENCH_RESULT"] = "failure"
        self.assertFalse(publish.publish())
        self.assertEqual(self.writes[-1][0], "PATCH")
        self.assertIn("Measurement failed", self.writes[-1][1])
        self.assertNotIn("@attacker", self.writes[-1][1])

    def test_recheck_and_order(self):
        os.environ["BENCH_RESULT"] = "failure"
        self.pages = [[prior(10)]]
        with self.assertRaises(ValueError):
            publish.publish()
        self.pages = [[prior(9)]]
        self.assertTrue(publish.publish())
        self.pages = [[prior(7), prior(8)]]
        with self.assertRaises(ValueError):
            publish.publish()
        self.pages = [[]]
        self.check.side_effect = [REQUEST, dict(REQUEST, head="c" * 40)]
        with self.assertRaises(ValueError):
            publish.publish()
        self.assertFalse(self.writes)

    def test_failed_measurement_new_comment(self):
        os.environ["BENCH_RESULT"] = "failure"
        self.pages = [[dict(prior(2), body="<!-- mitos-scorecard -->\nsecond line")], []]
        self.assertFalse(publish.publish())
        self.assertEqual(self.check.call_count, 2)
        [(method, body)] = self.writes
        self.assertEqual(method, "POST")
        self.assertIn("Measurement failed", body)
        self.assertNotIn("speedup", body.lower())
        self.assertNotIn("scorecard", body)

    def test_incomplete_comment_read(self):
        os.environ["BENCH_RESULT"] = "failure"
        for pages in ([], [{}], [[], None]):
            self.pages = pages
            with self.assertRaises(ValueError):
                publish.publish()
        self.assertFalse(self.writes)

    def test_closed_before_write(self):
        self.check.side_effect = [REQUEST, ValueError("PR closed")]
        with self.assertRaisesRegex(ValueError, "PR closed"):
            publish.publish()
        self.assertFalse(self.writes)

    def reject(self):
        self.assertFalse(publish.publish())
        self.assertIn("No valid result", self.writes[-1][1])
        self.assertNotIn("@attacker", self.writes[-1][1])

    def test_artifact_binding(self):
        self.item["workflow_run"]["id"] = 43
        self.reject()
        self.item["workflow_run"]["id"] = 42
        os.environ["BENCH_DIGEST"] = "0" * 64
        self.reject()
        for data in [b"", b"@attacker", zipped(b"@attacker"), zipped(self.receipt, "../bench.json"),
                     zipped(b"x" * (publish.LIMIT + 1)), zipped(self.receipt, "dispatch.py")]:
            self.data = data
            os.environ["BENCH_DIGEST"] = hashlib.sha256(self.data).hexdigest()
            self.reject()

    def test_closed_schema(self):
        # Reuse only the trusted comparison module for these mutations.
        lib = self.enterContext(tempfile.TemporaryDirectory())
        env = publish.compile_compare(lib)
        self.enterContext(patch.object(publish, "compile_compare", return_value=env))
        bad = Path(lib) / "receipt"
        for before, after in [
            (b'"run":42', b'"run":43'), (b'"comment":9', b'"comment":10'),
            (b'"GhaUses"', b'"substitute"'),
            (b'"sample"', b'"full"'), (b'a' * 40, b'f' * 40), (b'b' * 40, b'f' * 40),
            (b'"pr":6', b'"pr":6,"pr":6'), (b'"files":390', b'"files":391'),
            (b'"status":0', b'"status":0,"log":"@attacker"'), (b'"wallMs":900', b'"wallMs":600001'),
            (b'c' * 64, b'd' * 64)]:
            with self.subTest(before=before):
                self.assertIn(before, self.receipt)
                bad.write_bytes(self.receipt.replace(before, after, 1))
                with self.assertRaises(subprocess.CalledProcessError) as rejected:
                    publish.lean("report", REQUEST, bad)
                self.assertEqual(rejected.exception.returncode, 1)
                self.assertEqual(rejected.exception.stdout, b"")


if __name__ == "__main__":
    unittest.main()
