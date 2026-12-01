import contextlib
import copy
import io
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


GATE = Path(__file__).resolve().parent
FIXTURE = GATE / "admission-fixtures/expected.json"


class AdmissionComparison(unittest.TestCase):
    def setUp(self):
        self.expected = json.loads(FIXTURE.read_text(encoding="utf-8"))

    def compare(self, workflow, hook, expected=None):
        with tempfile.TemporaryDirectory() as scratch:
            args = []
            for label, rows in [("expected", expected), ("workflow", workflow), ("hook", hook)]:
                if rows is None:
                    args.append(FIXTURE)
                    continue
                path = Path(scratch) / (label + ".json")
                path.write_text(rows if isinstance(rows, str) else json.dumps(rows), encoding="utf-8")
                args.append(path)
            return subprocess.run([sys.executable, "-I", GATE / "admission-compare.py", *args],
                                  capture_output=True, text=True, timeout=10)

    def test_match_regardless_of_case_order(self):
        result = self.compare(self.expected, dict(reversed(list(self.expected.items()))))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(f"match all {len(self.expected)} expected decisions", result.stdout)

    def test_identical_consumer_output_can_still_disagree_with_expected_decision(self):
        observed = copy.deepcopy(self.expected)
        observed["standing-adverse-after-comment-edit"]["decision"] = "admitted"
        result = self.compare(observed, observed)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stderr.splitlines(), [
            "workflow: standing-adverse-after-comment-edit: differs in decision",
            "hook: standing-adverse-after-comment-edit: differs in decision",
        ])

    def test_mismatched_pr_head_and_frozen_binding_are_reported(self):
        observed = copy.deepcopy(self.expected)
        observed["later-review-keeps-binding"]["binding"]["reviewId"] = 102
        observed["bound-head-changed"]["head"] = "a" * 40
        observed["bound-exact-head"]["pr"] = 18
        result = self.compare(self.expected, observed)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stderr.splitlines(), [
            "hook: bound-exact-head: differs in pr",
            "hook: bound-head-changed: differs in head",
            "hook: later-review-keeps-binding: differs in binding",
        ])

    def test_case_coverage_must_be_exact(self):
        observed = copy.deepcopy(self.expected)
        observed["unexpected-case"] = observed.pop("unreceipted-history")
        result = self.compare(observed, self.expected)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stderr.splitlines(), [
            "workflow: unreceipted-history: missing",
            "workflow: unexpected-case: unexpected",
        ])

    def test_invalid_inputs_are_reported_by_role(self):
        for bad, message in [
            ({}, "expected a nonempty object"),
            ("[]", "expected a nonempty object"),
            ("{", "Expecting property name"),
            ('{"duplicate": null, "duplicate": null}', "duplicate object key"),
            ({"Bad name": None}, "invalid case name"),
            ({"fixture": {}}, "fixture: expected pr, head, decision and binding"),
            ({"fixture": dict(self.expected["bound-exact-head"], note="saved")},
             "fixture: expected pr, head, decision and binding"),
        ]:
            with self.subTest(message=message):
                result = self.compare(self.expected, self.expected, expected=bad)
                self.assertEqual(result.returncode, 2)
                self.assertTrue(result.stderr.startswith(f"expected: {message}"), result.stderr)

    def test_invalid_coordinates_and_binding_are_rejected(self):
        binding = self.expected["bound-exact-head"]["binding"]
        for change, message in [
            ({"pr": True}, "invalid PR coordinates"),
            ({"pr": 0}, "invalid PR coordinates"),
            ({"head": "a" * 7}, "invalid PR coordinates"),
            ({"decision": ""}, "invalid decision"),
            ({"binding": {}}, "invalid binding coordinates"),
            ({"binding": dict(binding, reviewId=False)}, "invalid binding coordinates"),
            ({"binding": dict(binding, ownerComment=0)}, "invalid binding coordinates"),
            ({"binding": dict(binding, head="a" * 7)}, "invalid binding coordinates"),
            ({"binding": dict(binding, note="saved")}, "invalid binding coordinates"),
        ]:
            with self.subTest(change=change):
                observed = {"bound-exact-head": dict(self.expected["bound-exact-head"], **change)}
                result = self.compare(self.expected, observed)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stderr.strip(), f"hook: bound-exact-head: {message}")

    def test_unreadable_input_fails(self):
        with tempfile.TemporaryDirectory() as scratch:
            missing = Path(scratch) / "missing.json"
            result = subprocess.run(
                [sys.executable, "-I", GATE / "admission-compare.py", FIXTURE, FIXTURE, missing],
                capture_output=True, text=True, timeout=10,
            )
        self.assertEqual(result.returncode, 2)
        self.assertTrue(result.stderr.startswith("hook: "), result.stderr)

    def test_decoder_recursion_is_a_role_specific_input_error(self):
        script = GATE / "admission-compare.py"
        args = [str(script)] + [str(FIXTURE)] * 3
        stderr = io.StringIO()
        with (
            patch.object(sys, "argv", args),
            patch.object(
                json, "load",
                side_effect=[self.expected, self.expected, RecursionError("decoder recursion limit")],
            ),
            contextlib.redirect_stderr(stderr),
            self.assertRaises(SystemExit) as error,
        ):
            runpy.run_path(str(script), run_name="__main__")
        self.assertEqual(error.exception.code, 2)
        self.assertEqual(stderr.getvalue(), "hook: decoder recursion limit\n")


if __name__ == "__main__":
    unittest.main()
