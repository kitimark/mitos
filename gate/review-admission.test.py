from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
GATE = ROOT / "gate"
FIXTURES = GATE / "MitosGate/ReviewAdmission/Fixtures.lean"


class ReviewAdmission(unittest.TestCase):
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
