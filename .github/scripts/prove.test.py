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


def prove_steps(source):
    found = re.search(r"(?ms)^prove\(\) \{\n(.*?)^\}$", source)
    assert found
    return re.findall(r'(?m)^  step "[^"]*" (.+)$', found.group(1))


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
        self.assertEqual(prove_steps(LANES.read_text()), ["jobs_succeeded", "unpack_gate", "verify_selected",
                                                          "gate-bin/mitos-gate units check ."])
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
        self.assertEqual(calls.read_text().splitlines(), ["units check ."])
        calls.unlink()
        self.good(self.run_prove(f, {**ok, "SELECTED": json.dumps(cheats + gates)}))
        self.assertEqual(calls.read_text().splitlines(), [
            "suites verify --native --job lane=success --shards 1 gate-test-logs/gate-tests-0",
            "cheats aggregate --checks success --shards success --merged merged "
            "shards/cheat-shard-0 shards/cheat-shard-1 shards/cheat-shard-2",
            "units check .",
        ])
        for invalid in (WORKERS + [WORKERS[0]], WORKERS + ["accept"], ["accept-1"], WORKERS + [f"accept-{ACCEPT_COUNT}"]):
            self.bad(self.run_prove(f, {**ok, "SELECTED": json.dumps(invalid)}))
        calls.unlink()
        self.good(self.run_prove(f, {**ok, "SELECTED": json.dumps(WORKERS)}))
        self.assertEqual(calls.read_text().splitlines(), [
            f"accept-ci verify --shards {ACCEPT_COUNT} success {f.base}/accept-logs", "units check ."])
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

    def test_serial_acceptance_recovery(self):
        # Rehearse the source edit in an isolated checkout. A missing base selector
        # exercises the full inventory even if no paths normally select acceptance.
        f = self.fixture()
        self.prove_root(f, STUB_GATE + 'if [ "$1" = accept-ci ]; then exit 42; fi\n')
        scripts = f.root / ".github/scripts"
        for name in ("ci-lane.sh", "ci-lane.test.sh", "ci-select.test.sh", "ci-select-mutants.test.py"):
            shutil.copy2(LANES.parent / name, scripts / name)
        patch = str(LANES.with_name("serial-acceptance.patch"))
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
        lean.chmod(0o755)
        lake.chmod(0o755)
        f.env.update(PATH=f"{f.base}:{f.env['PATH']}", GITHUB_EVENT_NAME="pull_request",
                     GITHUB_OUTPUT=str(f.base / "output"))
        ok = {"RULES": "success", "BUILD": "success", "LANES": "success"}

        def run(lane, fail="none"):
            return subprocess.run(["bash", ".github/scripts/ci-lane.sh", lane], cwd=f.root,
                                  env={**f.env, "FAIL": fail}, text=True, capture_output=True, timeout=20)

        def select(expected):
            output = f.base / "output"
            output.write_text("")
            self.good(run("select"))
            selected = output.read_text().strip().removeprefix("lanes=")
            self.assertEqual(json.loads(selected), expected)
            return {**ok, "SELECTED": selected}

        # This same test must work on an owner-reviewed rollback and after restoration.
        serial = "  lanes accept\n" in LANES.read_text()
        dispatch = scripts / "ci-lane.sh"
        if serial:
            f.git("apply", "--index", "-R", patch)
        normal = dispatch.read_text()
        parallel = select(ALL_LANES[:-1] + WORKERS)
        self.assertEqual(run("accept").returncode, 2)
        self.bad(self.run_prove(f, parallel))
        self.assertIn(f"accept-ci verify --shards {ACCEPT_COUNT} success", (f.base / "calls").read_text())
        f.git("apply", "--index", patch)
        # Only the inventory changes in production. All steps, including prove, stay identical.
        self.assertEqual(dispatch.read_text(), normal.replace(
            '  if [ "${GITHUB_EVENT_NAME:-}" = pull_request ]; then pr_lanes; else lanes accept; fi',
            '  lanes accept'))
        control = select(ALL_LANES)
        for worker in WORKERS:
            self.assertEqual(run(worker).returncode, 2)
        commands = f.base / "commands"
        checks = ["exe mitos-gate accept --all --lint-only", "exe mitos-gate accept --all --judge"]
        for fail in ("--lint-only", "--judge", "none"):
            commands.write_text("")
            result = run("accept", fail)
            expected = checks[:1] if fail == "--lint-only" else checks
            self.assertEqual(commands.read_text().splitlines(),
                             ["build --no-build mitos-gate mitos-test MitosGateSuites BenchSuites PRSuites", *expected])
            check = self.good if fail == "none" else self.bad
            check(result)
            status = "failure" if result.returncode else "success"
            check(self.run_prove(f, {**control, "LANES": status}))
        if not serial:
            f.git("apply", "--index", "-R", patch)
        f.git("diff", "--exit-code", "HEAD")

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
            '  step "Lint every plugin and its model" lake exe mitos-gate accept --all --lint-only',
            '  step "Every plugin is accepted" lake exe mitos-gate accept --all --judge',
        ])
        lane = jobs["lane"]
        self.assertEqual(lane["strategy"]["matrix"]["lane"], "${{ fromJSON(needs.build.outputs.lanes) }}")
        self.assertIn("accept", subprocess.run(["bash", str(LANES), "--lanes"], capture_output=True, text=True, check=True).stdout.split())
        pr = subprocess.run(["bash", str(LANES), "--pr-lanes"], capture_output=True, text=True, check=True)
        self.assertEqual(pr.stdout.split(), ALL_LANES[:-1] + WORKERS)
        self.assertIn('accept-*) accept_pr "${lane#accept-}" ;;', source)
        self.assertIn('/usr/bin/time -v .lake/build/bin/mitos-gate accept-ci run --shard "$1/$accept_shards" --jobs "$accept_jobs" "$out"', source)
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
