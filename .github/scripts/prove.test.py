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


ACCEPT_COUNT = int(re.search(r"(?m)^accept_shards=(\d+)$", LANES.read_text())[1])
WORKERS = [f"accept-{k}" for k in range(ACCEPT_COUNT)]


def lane_functions(source, *names):
    parts = re.findall(r"(?m)^(?:gate_test_shards|lean_test_shards|cheat_shards|accept_shards)=\d+$", source)
    for name in names:
        found = re.search(rf"(?ms)^{name}\(\) \{{\n.*?^\}}$", source)
        assert found, name
        parts.append(found.group(0))
    return "\n".join(parts) + "\n"


def verbs(calls):
    """What prove asked the gate for, in order. ci-select.test.sh checks the arguments."""
    return [" ".join(call.split()[:2]) for call in calls.read_text().splitlines()]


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
        self.env = {**os.environ, "GITHUB_RUN_ID": "12345", "RUNNER_TEMP": str(self.base)}
        # The units that this test's own run skips. The runs below skip none.
        self.env.pop("SKIP", None)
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

    def test_prove_with_the_real_verifier(self):
        f = self.fixture()
        f.all()
        shutil.copytree(f.output, f.root / "gate-test-logs")
        self.prove_root(f, real_suites_gate())
        (f.root / "gate-bin").mkdir()
        shutil.copyfile(f.base / "stage/.lake/build/bin/mitos-gate", f.root / "gate-bin/mitos-gate")
        (f.root / "gate-bin/mitos-gate").chmod(0o755)
        (f.base / "funcs.sh").write_text(lane_functions(
            LANES.read_text(), "skips", "selected_lanes", "jobs_succeeded", "shard_dirs", "verify_selected"))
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
        self.assertEqual(verbs(calls), ["units check"])
        calls.unlink()
        self.good(self.run_prove(f, {**ok, "SELECTED": json.dumps(cheats + gates)}))
        self.assertEqual(verbs(calls), ["suites verify", "cheats aggregate", "units check"])
        for invalid in (WORKERS + [WORKERS[0]], WORKERS + ["accept"], ["accept-1"], WORKERS + [f"accept-{ACCEPT_COUNT}"]):
            self.bad(self.run_prove(f, {**ok, "SELECTED": json.dumps(invalid)}))
        calls.unlink()
        self.good(self.run_prove(f, {**ok, "SELECTED": json.dumps(WORKERS)}))
        self.assertEqual(verbs(calls), ["accept-ci verify", "units check"])
        # Preserve the selection but simulate losing a successful receipt in transit.
        script = f.root / ".github/scripts/ci-lane.sh"
        script.write_text(script.read_text().replace("verified+=(gate-tests)", ":"))
        self.bad(self.run_prove(f, {**ok, "SELECTED": json.dumps(gates)}),
                 "successful verifications do not match")

    def test_acceptance_count_controls_selection_and_prove(self):
        f = self.fixture()
        self.prove_root(f, STUB_GATE)
        script = f.root / ".github/scripts/ci-lane.sh"
        source = script.read_text()
        ok = {"RULES": "success", "BUILD": "success", "LANES": "success"}
        for n in (1, 2, 3):
            script.write_text(source.replace(f"accept_shards={ACCEPT_COUNT}", f"accept_shards={n}"))
            workers = [f"accept-{k}" for k in range(n)]
            result = subprocess.run(["bash", str(script), "--pr-lanes"], check=True, text=True, capture_output=True)
            self.assertEqual(result.stdout.split(), ALL_LANES[:-1] + workers)
            self.good(self.run_prove(f, {**ok, "SELECTED": json.dumps(workers[::-1])}))
            self.assertEqual((f.base / "calls").read_text().splitlines()[-2:],
                             [f"accept-ci verify --shards {n} success {f.base}/accept-logs", "units check ."])
            for invalid in (workers[:-1], workers + [f"accept-{n}"], workers + ["accept"]):
                self.bad(self.run_prove(f, {**ok, "SELECTED": json.dumps(invalid)}))

    def test_serial_acceptance_on_main(self):
        # A pull request takes the parallel workers. A push takes the serial lane, whose two checks
        # each fail it.
        f = self.fixture()
        self.prove_root(f, STUB_GATE + 'if [ "$1" = accept-ci ]; then exit 42; fi\n')
        shutil.copy2(LANES, f.root / ".github/scripts/ci-lane.sh")
        selector = f.root / "gate/MitosGate/Workflow/CiSelect.lean"
        selector.parent.mkdir(parents=True)
        selector.touch()
        (f.root / "lean-toolchain").touch()
        f.git("add", ".")
        f.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid", "commit", "-qm", "lanes")
        # Projection drops nothing. Record Lake's calls and fail either serial check on demand.
        lean, lake = f.base / "lean", f.base / "lake"
        lean.write_text('#!/bin/sh\n[ "$4" = drop ] && : > "$6"\n')
        lake.write_text('#!/bin/sh\necho "$*" >> "$RUNNER_TEMP/commands"\n[ "$5" != "$FAIL" ]\n')
        # The gate of the lanes. Only `units plan`, which a passing lane calls first, may succeed.
        gate = f.root / ".lake/build/bin/mitos-gate"
        gate.parent.mkdir(parents=True)
        gate.write_text('#!/bin/sh\n[ "$*" = "units plan" ] && echo "$*" >> "$RUNNER_TEMP/commands"\n')
        gate.chmod(0o755)
        lean.chmod(0o755)
        lake.chmod(0o755)
        f.env.update(PATH=f"{f.base}:{f.env['PATH']}", GITHUB_OUTPUT=str(f.base / "output"))
        ok = {"RULES": "success", "BUILD": "success", "LANES": "success"}

        def run(lane, fail="none"):
            return subprocess.run(["bash", ".github/scripts/ci-lane.sh", lane], cwd=f.root,
                                  env={**f.env, "FAIL": fail}, text=True, capture_output=True, timeout=20)

        def select(event, expected):
            f.env["GITHUB_EVENT_NAME"] = event
            output = f.base / "output"
            output.write_text("")
            self.good(run("select"))
            outputs = dict(line.split("=", 1) for line in output.read_text().splitlines())
            self.assertEqual(set(outputs), {"lanes", "impl_changed"})
            selected = outputs["lanes"]
            self.assertEqual(json.loads(selected), expected)
            return {**ok, "SELECTED": selected}

        parallel = select("pull_request", ALL_LANES[:-1] + WORKERS)
        self.assertEqual(run("accept").returncode, 2)
        self.bad(self.run_prove(f, parallel))
        self.assertIn(f"accept-ci verify --shards {ACCEPT_COUNT} success", (f.base / "calls").read_text())
        control = select("push", ALL_LANES)
        for worker in WORKERS:
            self.assertEqual(run(worker).returncode, 2)
        commands = f.base / "commands"
        checks = ["exe mitos-gate accept --all --lint-only", "exe mitos-gate accept --all --judge"]
        for fail in ("--lint-only", "--judge", "none"):
            commands.write_text("")
            result = run("accept", fail)
            expected = checks[:1] if fail == "--lint-only" else checks
            handover, *ran = commands.read_text().splitlines()
            self.assertTrue(handover.startswith("build --no-build mitos-gate "))
            self.assertEqual(ran, ["units plan", *expected])
            check = self.good if fail == "none" else self.bad
            check(result)
            status = "failure" if result.returncode else "success"
            check(self.run_prove(f, {**control, "LANES": status}))

    def test_prove_fails_unless_every_job_succeeded(self):
        # ci.yml hands prove the result of each job that it needs (mitos-gate workflow ci-shape checks that).
        # Each one alone has to stop it, so a job that is added there has to be read here too.
        steps = workflow_tree.load(CI)["jobs"]["prove"]["steps"]
        env = next(s["env"] for s in steps if s.get("run", "").endswith("ci-lane.sh prove"))
        results = [name for name, value in env.items() if value.endswith(".result }}")]
        self.assertGreaterEqual(len(results), 3)
        f = self.fixture()
        self.prove_root(f, STUB_GATE)
        ok = dict.fromkeys(results, "success")
        self.good(self.run_prove(f, ok))
        for name, status in itertools.product(results, ("failure", "cancelled", "skipped", "timed_out", "", "bogus")):
            with self.subTest(job=name, status=status):
                (f.base / "calls").unlink(missing_ok=True)
                self.bad(self.run_prove(f, {**ok, name: status}))
                self.assertFalse((f.base / "calls").exists())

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

    def test_setup_waits_for_the_background_toolchains(self):
        steps = workflow_tree.load(ROOT / ".github/actions/setup/action.yml")["runs"]["steps"]
        scripts = "${{ github.action_path }}/../../scripts/"
        at = lambda run: [i for i, s in enumerate(steps) if s.get("run") == run]
        elan = at(scripts + "install-elan.sh")
        start = at(scripts + f'background.sh start lean-toolchains "{scripts}install-toolchains.sh"')
        wait = at(scripts + "background.sh wait lean-toolchains")
        trees = [i for i, s in enumerate(steps) if "tree" in s.get("if", "")]
        self.assertEqual([len(elan), len(start), len(wait), len(trees)], [1, 1, 1, 3])
        # The install overlaps every tree step, and no later step can pass a failed install.
        self.assertTrue(elan[0] < start[0] < min(trees) and max(trees) < wait[0] == len(steps) - 1)
        for i in (elan[0], start[0], wait[0]):
            self.assertEqual(set(steps[i]), {"name", "shell", "run"})


if __name__ == "__main__":
    unittest.main(verbosity=2)
