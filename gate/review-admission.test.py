import json
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
GATE = ROOT / "gate"
FIXTURES = GATE / "MitosGate/ReviewAdmission/Fixtures.lean"


class ReviewAdmission(unittest.TestCase):
    def test_frozen_owner_keeps_fifo_position_during_verified_replay(self):
        base, before, after = (letter * 40 for letter in "abc")

        def entry(pr, owner, head):
            pin = dict(pr=pr, head=head, base=base, owner=owner, review=owner - 1,
                       reviewedHead=head, reviewedBase=base, binding="e" * 64)
            row = dict(pr=pr, head=head, updatable=True, enforced=True, rest=True, gate="success",
                       pushes=[], ids=[dict(sha=head, id="content")], paths=["doc.txt"],
                       base=dict(kind="current"), words=[dict(kind="ownerLand", said=owner * 2,
                       about=head, approves=False)], verdicts=[], delegates=[])
            return row, pin

        first, binding = entry(7, 40, before)
        later, second = entry(8, 50, "d" * 40)
        snapshot = dict(main=base, prs=[later, first], ordinary=[second, binding],
                        me=dict(provider="agent", name="reader"), pr=8,
                        event=dict(kind="gateDone", pr=7, gate="pending"))

        def decide():
            reply = subprocess.run([ROOT / ".lake/build/bin/mitos-gate", "land"],
                                   input=json.dumps(snapshot), capture_output=True, text=True, check=True)
            return json.loads(reply.stdout)

        first["base"] = dict(kind="clean", replay=after)
        first["ids"].append(dict(sha=after, id="content"))
        expected = dict(kind="push", pr=7, expect=before, replay=after, onto=base)
        decided = decide()
        self.assertEqual(decided["plan"], expected)
        self.assertEqual(decided["step"], dict(kind="wait", ahead=7))
        self.assertEqual(decided["wake"], dict(kind="orchestrator"))
        first.update(head=after, base=dict(kind="current"), gate="pending",
                     pushes=[dict(byUpdater=True, before=before, after=after)])
        binding["head"] = after
        waiting = decide()
        self.assertEqual((waiting["next"], waiting["plan"], waiting["ordinary"]["owner"]),
                         (7, dict(kind="idle"), 40))
        first["gate"] = "success"
        merge = decide()
        self.assertEqual(merge["plan"], dict(kind="merge", pr=7, head=after, onto=base))
        self.assertEqual(merge["ordinary"], binding)
        first["ids"][1]["id"] = "new content"
        self.assertEqual(decide()["next"], 8)
        first["ids"][1]["id"] = "content"
        first["pushes"][0]["byUpdater"] = False
        self.assertEqual(decide()["next"], 8)

    def test_receipt_fold_and_frozen_binding_match_expected_cases(self):
        comparison = runpy.run_path(str(GATE / "admission-compare.py"))
        result = subprocess.run(
            ["lake", "env", "lean", "--run", FIXTURES],
            cwd=ROOT, capture_output=True, text=True, timeout=60,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        with tempfile.TemporaryDirectory() as scratch:
            output = Path(scratch) / "decisions.json"
            output.write_text(result.stdout, encoding="utf-8")
            observed = comparison["read_cases"](output)
        expected = comparison["read_cases"](GATE / "admission-fixtures/expected.json")
        self.assertEqual(list(comparison["compare"](expected, observed)), [])


if __name__ == "__main__":
    unittest.main()
