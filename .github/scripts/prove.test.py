#!/usr/bin/env python3
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
TEST_BIN = ROOT / ".lake/build/bin/mitos-test"
GATE_BIN = ROOT / ".lake/build/bin/mitos-gate"
CI = ROOT / ".github/workflows/ci.yml"
LANES = ROOT / ".github/scripts/ci-lane.sh"
sys.dont_write_bytecode = True
sys.path.append(str(ROOT / "gate"))
import workflow_tree

ALL_LANES = subprocess.run(["bash", str(LANES), "--lanes"], capture_output=True, text=True, check=True).stdout.split()


def lane_functions(source, *names):
    parts = re.findall(r"(?m)^(?:gate_test_shards|lean_test_shards|cheat_shards)=\d+$", source)
    for name in names:
        found = re.search(rf"(?ms)^{name}\(\) \{{\n.*?^\}}$", source)
        assert found, name
        parts.append(found.group(0))
    return "\n".join(parts) + "\n"


def prove_steps(source):
    found = re.search(r"(?ms)^prove\(\) \{\n(.*?)^\}$", source)
    assert found
    return re.findall(r'(?m)^  step "[^"]*" (\S+)$', found.group(1))


# Only the evidence producers are simulated. Always dispatch both phases to the compiled gate.
PLAN_GATE = f'if [ "$1" = workflow ]; then exec "{GATE_BIN}" "$@"; fi\n'

STUB_GATE = (
    '#!/bin/sh\n' + PLAN_GATE + 'printf "%s\\n" "$*" >> "$CALLS"\n'
    'if [ "$1" = cheats ]; then printf "%s\\n" "$*" > "$NATIVE_MARKER"; mkdir -p merged; : > merged/x.log; fi\n'
)


def real_suites_gate():
    return (
        '#!/bin/sh\n' + PLAN_GATE +
        f'if [ "$1" = suites ] && [ "$3" != --prefix ]; then exec "{GATE_BIN}" "$@"; fi\n'
        'if [ "$1" = cheats ]; then printf "%s\\n" "$*" > "$NATIVE_MARKER"; mkdir -p merged; : > merged/x.log; fi\n'
    )


class Fixture:
    def __init__(self):
        self.temp = tempfile.TemporaryDirectory(prefix="gate-suite-fixture-")
        self.base = Path(self.temp.name)
        self.root = self.base / "repo"
        self.output = self.base / "bundles"
        scripts = self.root / ".github/scripts"
        scripts.mkdir(parents=True)
        (self.root / "gate").mkdir()
        (scripts / "land-command").mkdir()
        (scripts / "land-command/test_land.py").write_text("print('land')\n")
        (self.root / "gate/workflow-tree-check.py").write_text("print('tree')\n")
        vendor = self.root / "gate/vendor-test.sh"
        vendor.write_text("#!/bin/sh\necho vendor\n")
        vendor.chmod(0o755)
        self.env = {**os.environ, "GITHUB_RUN_ID": "12345", "RUNNER_TEMP": str(self.base)}
        self.git("init", "-q")
        self.git("add", ".")
        self.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                 "commit", "-qm", "fixture")

    def git(self, *args):
        subprocess.run(["git", "-C", str(self.root), *args], check=True, capture_output=True)

    def all(self):
        self.output.mkdir()
        subprocess.run([str(TEST_BIN), "--native", "--shard", "0/1", "--record-dir", str(self.output / "gate-tests-0")],
                       cwd=self.root, env=self.env, check=True, capture_output=True, timeout=20)

    def close(self):
        self.temp.cleanup()


class ProveTests(unittest.TestCase):
    def fixture(self, *args, **kwargs):
        fixture = Fixture(*args, **kwargs)
        self.addCleanup(fixture.close)
        return fixture

    def good(self, result):
        self.assertEqual(result.returncode, 0, result.stderr + result.stdout)

    def bad(self, result, reason=None):
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("gate-tests: verified", result.stdout)
        if reason:
            self.assertIn(reason, result.stderr)

    def prove_root(self, f, gate_script):
        shutil.copyfile(LANES, f.root / ".github/scripts/ci-lane.sh")
        binary = f.base / "stage/.lake/build/bin/mitos-gate"
        binary.parent.mkdir(parents=True, exist_ok=True)
        binary.write_text(gate_script)
        binary.chmod(0o644)
        subprocess.run(["tar", "-I", "zstd", "-cf", str(f.base / "lake-tree.tar.zst"), "-C", str(f.base / "stage"),
                        ".lake/build/bin/mitos-gate"], check=True)

    def run_prove(self, f, env):
        return subprocess.run(["bash", ".github/scripts/ci-lane.sh", "prove"], cwd=f.root,
                              env={**f.env,
                                   "NATIVE_MARKER": str(f.base / "native-called"), "CALLS": str(f.base / "calls"),
                                   "SELECTED": json.dumps(ALL_LANES), **env},
                              capture_output=True, text=True, timeout=60)

    def test_real_workflow_composition(self):
        workflow = workflow_tree.load(CI)
        prove = workflow["jobs"]["prove"]
        step = next(s for s in prove["steps"] if s.get("run") == ".github/scripts/ci-lane.sh prove")
        self.assertEqual(set(step), {"name", "env", "run"})
        self.assertEqual(step["env"], {"RULES": "${{ needs.rules.result }}", "BUILD": "${{ needs.build.result }}",
                                       "LANES": "${{ needs.lane.result }}", "SELECTED": "${{ needs.build.outputs.lanes }}"})
        self.assertEqual(prove["env"], {"LAKE_NO_CACHE": "1", "MITOS_BUILD_ATTEMPT": "${{ needs.build.outputs.attempt }}"})
        self.assertEqual(prove_steps(LANES.read_text()), ["jobs_succeeded", "unpack_gate", "verify_selected"])
        f = self.fixture()
        f.all()
        shutil.copytree(f.output, f.root / "gate-test-logs")
        self.prove_root(f, real_suites_gate())
        (f.root / "gate-bin").mkdir()
        shutil.copyfile(f.base / "stage/.lake/build/bin/mitos-gate", f.root / "gate-bin/mitos-gate")
        (f.root / "gate-bin/mitos-gate").chmod(0o755)
        (f.base / "funcs.sh").write_text(lane_functions(
            LANES.read_text(), "selected_lanes", "jobs_succeeded", "shard_dirs", "verify_selected"))
        marker = f.base / "native-called"
        ok = {"RULES": "success", "BUILD": "success", "LANES": "success"}

        def run_verify(env):
            return subprocess.run(["bash", "-c", 'set -euo pipefail; source "$1"; ( verify_selected )', "_", str(f.base / "funcs.sh")],
                                  cwd=f.root, env={**env, "NATIVE_MARKER": str(marker), "SELECTED": json.dumps(ALL_LANES)},
                                  capture_output=True, text=True, timeout=30)

        for job in ("RULES", "BUILD", "LANES"):
            for status in ("failure", "cancelled", "skipped", "timed_out", "", "unknown", "Success", "success"):
                with self.subTest(job=job, status=status):
                    env = {**ok, job: status}
                    result = self.run_prove(f, env)
                    if status != "success":
                        self.bad(result)
                        self.assertFalse(marker.exists())
                        continue
                    self.good(result)
                    self.assertTrue(marker.exists())
                    self.assertIn('--checks success --shards success --merged merged', marker.read_text())
                    marker.unlink()
                    shutil.rmtree(f.root / "merged")
        for status in ("failure", "cancelled", "skipped", "timed_out", "", "unknown", "Success"):
            with self.subTest(verify_without_results_check=status):
                self.bad(run_verify({**f.env, **ok, "LANES": status}))
                self.assertFalse(marker.exists())
                self.assertFalse((f.root / "merged").exists())
        env = {key: value for key, value in {**f.env, **ok}.items() if key != "LANES"}
        self.bad(run_verify(env))
        self.assertFalse(marker.exists())
        (f.root / "gate-test-logs/gate-tests-0/record.tsv").unlink()
        self.bad(run_verify({**f.env, **ok}))
        self.assertFalse(marker.exists())
        self.assertFalse((f.root / "merged").exists())
        self.bad(self.run_prove(f, ok))
        self.assertFalse(marker.exists())
        self.assertFalse((f.root / "merged").exists())

    def test_compiled_evidence_plan_in_prove(self):
        f = self.fixture()
        self.prove_root(f, STUB_GATE)
        ok = {"RULES": "success", "BUILD": "success", "LANES": "success"}
        calls = f.base / "calls"
        gates = ["gate-tests-0"]
        cheats = ["cheat-shard-0", "cheat-shard-1", "cheat-shard-2"]
        for lanes in (["gate-tests-1"], gates * 2, gates + ["gate-tests-10"], cheats[:-1],
                      ["run-tests-0"], ["lean-tests-0", "run-tests-0"], ["core-0"], ["other"]):
            with self.subTest(lanes=lanes):
                self.bad(self.run_prove(f, {**ok, "SELECTED": json.dumps(lanes)}))
                self.assertFalse(calls.exists())
        self.good(self.run_prove(f, {**ok, "SELECTED": "[ ]", "LANES": "skipped"}))
        self.assertFalse(calls.exists())
        self.good(self.run_prove(f, {**ok, "SELECTED": json.dumps(cheats + gates)}))
        self.assertEqual(calls.read_text().splitlines(), [
            "suites verify --native --job lane=success --shards 1 gate-test-logs/gate-tests-0",
            "cheats aggregate --checks success --shards success --merged merged "
            "shards/cheat-shard-0 shards/cheat-shard-1 shards/cheat-shard-2",
        ])
        for invalid in (["accept-0"], ["accept-1"], ["accept-0", "accept-1", "accept"]):
            self.bad(self.run_prove(f, {**ok, "SELECTED": json.dumps(invalid)}))
        calls.unlink()
        self.good(self.run_prove(f, {**ok, "SELECTED": '["accept-0","accept-1"]'}))
        self.assertEqual(calls.read_text().splitlines(), [f"accept-ci verify success {f.base}/accept-logs"])
        # Preserve the selection but simulate losing a successful receipt in transit.
        script = f.root / ".github/scripts/ci-lane.sh"
        script.write_text(script.read_text().replace("verified+=(gate-tests)", ":"))
        self.bad(self.run_prove(f, {**ok, "SELECTED": json.dumps(gates)}),
                 "successful verifications do not match")

    def test_prove_fails_unless_every_job_succeeded(self):
        f = self.fixture()
        self.prove_root(f, STUB_GATE)
        statuses = ("success", "failure", "cancelled", "skipped", "timed_out", "", "bogus")
        for rules, build, lanes in itertools.product(statuses, repeat=3):
            with self.subTest(rules=rules, build=build, lanes=lanes):
                result = self.run_prove(f, {"RULES": rules, "BUILD": build, "LANES": lanes})
                if rules != "success":
                    expected = [f"::error::rules ended {rules}"]
                elif build != "success":
                    expected = [f"::error::build ended {build}"]
                elif lanes != "success":
                    expected = [f"::error::a lane ended {lanes}"]
                else:
                    expected = []
                self.assertEqual(bool(result.returncode), bool(expected), result.stderr + result.stdout)
                self.assertEqual([line for line in result.stdout.splitlines() if line.startswith("::error::")], expected)
                if not expected:
                    shutil.rmtree(f.root / "merged", ignore_errors=True)
                self.assertEqual((f.base / "calls").exists() and (f.base / "calls").read_text() != "", not expected)
                (f.base / "calls").unlink(missing_ok=True)

    def test_record_lane_executes_its_checks(self):
        jobs = workflow_tree.load(CI)["jobs"]
        record_jobs = [
            job_name for job_name, job in jobs.items() for step in job.get("steps", [])
            if re.search(r"\bmitos-gate\s+accept\b", step.get("run", ""))
        ]
        self.assertEqual(record_jobs, [])
        source = LANES.read_text()
        body = source[source.index("\naccept() {\n") + len("\naccept() {\n"):]
        body = body[:body.index("\n}\n")].splitlines()
        self.assertEqual(body, [
            '  step "Lint all committed records" lake exe mitos-gate accept --all --lint-only',
            '  step "Every record is accepted, and the gate writes the committed record" lake exe mitos-gate accept --all --record',
        ])
        lane = jobs["lane"]
        self.assertEqual(lane["strategy"]["matrix"]["lane"], "${{ fromJSON(needs.build.outputs.lanes) }}")
        self.assertIn("accept", subprocess.run(["bash", str(LANES), "--lanes"], capture_output=True, text=True, check=True).stdout.split())
        pr = subprocess.run(["bash", str(LANES), "--pr-lanes"], capture_output=True, text=True, check=True)
        self.assertEqual(pr.stdout.split(), ALL_LANES[:-1] + ["accept-0", "accept-1"])
        self.assertIn('accept-0|accept-1) accept_shard "$lane" ;;', source)
        self.assertIn('/usr/bin/time -v .lake/build/bin/mitos-gate accept-ci run "$1" "$out"', source)
        self.assertEqual(lane["permissions"], {"contents": "read"})
        self.assertNotIn("continue-on-error", lane)

    def test_setup_tree_input(self):
        action = workflow_tree.load(ROOT / ".github/actions/setup/action.yml")
        self.assertEqual(set(action["inputs"]), {"tree"})
        self.assertEqual(action["inputs"]["tree"]["default"], "cache")
        step = action["runs"]["steps"][0]
        self.assertEqual(set(step), {"name", "shell", "env", "run"})
        self.assertEqual(step["shell"], "bash")
        self.assertEqual(step["env"], {"TREE": "${{ inputs.tree }}"})
        for tree in ("cache", "artifact", "none", "", "true", "false", "Cache", "cache none"):
            with self.subTest(tree=tree):
                result = subprocess.run(["bash", "-e", "-c", step["run"]],
                    env={**os.environ, "TREE": tree}, capture_output=True, text=True, timeout=5)
                expected = [] if tree in ("cache", "artifact", "none") else ["::error::tree must be cache, artifact or none"]
                self.assertEqual(result.returncode, int(bool(expected)))
                self.assertEqual(result.stdout.splitlines(), expected)

    def test_workflow_shape(self):
        jobs = workflow_tree.load(CI)["jobs"]
        worker = jobs["lane"]
        self.assertEqual(set(worker), {"needs", "if", "runs-on", "timeout-minutes", "permissions", "strategy", "env", "steps"})
        self.assertEqual(worker["needs"], "build")
        self.assertEqual(worker["if"], "needs.build.outputs.lanes != '[]'")
        self.assertEqual(worker["env"], {"LAKE_NO_CACHE": "1", "LANE": "${{ matrix.lane }}",
                                         "MITOS_BUILD_ATTEMPT": "${{ needs.build.outputs.attempt }}"})
        self.assertEqual(worker["permissions"], {"contents": "read"})
        self.assertEqual(worker["strategy"], {"fail-fast": "false", "matrix": {"lane": "${{ fromJSON(needs.build.outputs.lanes) }}"}})
        self.assertEqual(jobs["build"]["outputs"], {"lanes": "${{ steps.select.outputs.lanes }}",
                                                    "attempt": "${{ github.run_attempt }}"})
        self.assertEqual(jobs["scorecard-comment"]["needs"], ["build", "prove"])
        self.assertIn("contains(fromJSON(needs.build.outputs.lanes), 'eval')", jobs["scorecard-comment"]["if"])
        self.assertEqual(jobs["rules"]["needs"], ["build"])
        self.assertEqual(jobs["rules"]["if"], "${{ !cancelled() && needs.build.result != 'skipped' }}")
        self.assertIn("if", jobs["build"])
        self.assertEqual(jobs["prove"]["if"], "always() && needs.build.result != 'skipped'")
        execute = next(s for s in worker["steps"] if "ci-lane.sh" in s.get("run", ""))
        self.assertEqual(set(execute), {"name", "run"})
        upload = next(s for s in worker["steps"] if s.get("uses", "").startswith("actions/upload-artifact"))
        self.assertEqual(upload["if"], "always()")
        self.assertEqual(upload["with"]["retention-days"], "7")
        self.assertEqual(jobs["prove"]["needs"], ["rules", "build", "lane"])
        self.assertEqual(jobs["gate"]["needs"], ["prove"])
        self.assertEqual(jobs["gate"]["if"], "always()")
        for step in jobs["gate"]["steps"]:
            self.assertFalse({"if", "continue-on-error"} & set(step), step)


if __name__ == "__main__":
    unittest.main(verbosity=2)
