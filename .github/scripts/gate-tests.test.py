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
HELPER = ROOT / ".github/scripts/gate-tests.py"
GATE_BIN = ROOT / ".lake/build/bin/mitos-gate"
CI = ROOT / ".github/workflows/ci.yml"
WORKFLOW = CI.read_text()
LANES = ROOT / ".github/scripts/ci-lane.sh"
sys.dont_write_bytecode = True
sys.path.append(str(ROOT / "gate"))
import workflow_tree

ALL_LANES = subprocess.run(["bash", str(LANES), "--lanes"], capture_output=True, text=True, check=True).stdout.split()


def lane_functions(source, *names):
    """The variables and the functions of ci-lane.sh that prove runs, as text to source on their own."""
    parts = re.findall(r"(?m)^(?:gate_test_shards|lean_test_shards|cheat_shards)=\d+$", source)
    for name in names:
        found = re.search(rf"(?ms)^{name}\(\) \{{\n.*?^\}}$", source)
        assert found, name
        parts.append(found.group(0))
    return "\n".join(parts) + "\n"


def prove_steps(source):
    """The functions that prove() runs as steps, in order."""
    found = re.search(r"(?ms)^prove\(\) \{\n(.*?)^\}$", source)
    assert found
    return re.findall(r'(?m)^  step "[^"]*" (\S+)$', found.group(1))


# A gate binary for prove's tests: it records its calls, and writes merged logs for the corpus aggregate.
STUB_GATE = (
    '#!/bin/sh\nprintf "%s\\n" "$*" >> "$CALLS"\n'
    'if [ "$1" = cheats ]; then printf "%s\\n" "$*" > "$NATIVE_MARKER"; mkdir -p merged; : > merged/x.log; fi\n'
)


def real_suites_gate():
    """The gate-tests records go to the real gate; the lean-tests and run-tests records, which the fixture
    has none of, and the run-log check are accepted; the corpus aggregate is a stand-in."""
    return (
        '#!/bin/sh\n'
        f'if [ "$1" = suites ] && [ "$3" != --prefix ]; then exec "{GATE_BIN}" "$@"; fi\n'
        'if [ "$1" = cheats ]; then printf "%s\\n" "$*" > "$NATIVE_MARKER"; mkdir -p merged; : > merged/x.log; fi\n'
    )



def parse_record_tsv(text):
    assert text.endswith("\n"), "record.tsv must end with LF"
    lines = text.splitlines()
    assert len(lines) >= 5
    headers = {}
    for line in lines[:5]:
        key, sep, value = line.partition("=")
        assert sep == "="
        headers[key] = value
    rows = []
    for line in lines[5:]:
        path, digest, exit_code, log = line.split("\t")
        rows.append({"path": path, "digest": digest, "exit": int(exit_code), "log": log})
    return headers, rows


class Fixture:
    def __init__(self, count=7, first=None):
        self.temp = tempfile.TemporaryDirectory(prefix="gate-suite-fixture-")
        self.base = Path(self.temp.name)
        self.root = self.base / "repo"
        self.output = self.base / "bundles"
        scripts = self.root / ".github/scripts"
        scripts.mkdir(parents=True)
        (self.root / "gate").mkdir()
        self.helper = scripts / "gate-tests.py"
        shutil.copyfile(HELPER, self.helper)
        self.names = [f"gate/{i:02d}{' space' if i == 1 else ''}-test.sh" for i in range(count)]
        for i, name in enumerate(self.names):
            body = f'#!/bin/sh\nprintf "%s\\n" "{name}" >> "$MARKER"\nprintf "ran {i}\\n"\n'
            if i == 0 and first is not None:
                body = first
            (self.root / name).write_text(body)
            (self.root / name).chmod(0o755)
        self.env = {**os.environ, "GITHUB_RUN_ID": "12345", "RUNNER_TEMP": str(self.base),
                    "MARKER": str(self.base / "markers")}
        self.git("init", "-q")
        self.git("add", ".")
        self.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                 "commit", "-qm", "fixture")

    def git(self, *args):
        subprocess.run(["git", "-C", str(self.root), *args], check=True, capture_output=True)

    def cli(self, *args, env=None):
        return subprocess.run([sys.executable, "-I", str(self.helper), *map(str, args)],
                              cwd=self.root, env=env or self.env, capture_output=True, text=True, timeout=20)

    def execute(self, index, shards=3):
        return self.cli("run", "--shard", f"{index}/{shards}", "--out", self.output / f"gate-tests-{index}")

    def all(self, shards=3):
        for index in range(shards):
            result = self.execute(index, shards=shards)
            if result.returncode:
                raise AssertionError(result.stderr + result.stdout)

    def verify(self, shards=3):
        shard_dirs = [str(self.output / f"gate-tests-{i}") for i in range(shards)]
        return subprocess.run(
            [
                str(GATE_BIN),
                "suites",
                "verify",
                "--root",
                str(self.root),
                "--job",
                "checks-eval=success",
                "--job",
                "gate-tests=success",
                "--shards",
                str(shards),
                *shard_dirs,
            ],
            cwd=self.root,
            env=self.env,
            capture_output=True,
            text=True,
            timeout=20,
        )

    def close(self):
        self.temp.cleanup()


class GateTests(unittest.TestCase):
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

    def test_complete_current_and_changed_inventories(self):
        for count in (3, 4, 7, 27, 28):
            with self.subTest(count=count, shards=3):
                f = self.fixture(count)
                f.all(shards=3)
                self.good(f.verify(shards=3))
                actual = (f.base / "markers").read_text().splitlines()
                self.assertCountEqual(actual, f.names)
                for index in range(3):
                    _, rows = parse_record_tsv((f.output / f"gate-tests-{index}/record.tsv").read_text())
                    self.assertEqual([r["path"] for r in rows], f.names[index::3])
        for count in (1, 2):
            with self.subTest(count=count, shards=count):
                f = self.fixture(count)
                f.all(shards=count)
                self.good(f.verify(shards=count))
                self.assertCountEqual((f.base / "markers").read_text().splitlines(), f.names)
            with self.subTest(count=count, shards=3, expect="empty-shard-refusal"):
                f = self.fixture(count)
                self.bad(f.execute(0, shards=3), "would be empty")
        f = self.fixture(4)
        (f.root / f.names[0]).unlink()
        (f.root / "gate/00-added-test.sh").write_text('#!/bin/sh\nprintf "%s\\n" gate/00-added-test.sh >> "$MARKER"\n')
        (f.root / "gate/00-added-test.sh").chmod(0o755)
        f.git("add", ".")
        f.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid", "commit", "-qm", "replace suite")
        f.all()
        self.good(f.verify())
        self.assertCountEqual((f.base / "markers").read_text().splitlines(),
                              ["gate/00-added-test.sh", *f.names[1:]])

    def test_empty_dirty_and_nonexecutable_sources_refuse(self):
        self.bad(self.fixture(0).execute(0), "inventory is empty")
        for mutation in ("dirty", "unexecutable", "symlink", "untracked", "deleted"):
            with self.subTest(mutation=mutation):
                f = self.fixture()
                file = f.root / f.names[0]
                if mutation == "dirty":
                    file.write_text(file.read_text() + "echo changed\n")
                elif mutation == "unexecutable":
                    file.chmod(0o644)
                elif mutation == "symlink":
                    file.unlink()
                    file.symlink_to(f.root / f.names[1])
                elif mutation == "deleted":
                    file.unlink()
                else:
                    (f.root / "gate/new-test.sh").write_text("#!/bin/sh\ntrue\n")
                    (f.root / "gate/new-test.sh").chmod(0o755)
                self.bad(f.execute(0))

    def test_hidden_files_match_original_bash_glob(self):
        f = self.fixture()
        hidden = f.root / "gate/.hidden-test.sh"
        hidden.write_text("#!/bin/sh\nexit 99\n")
        hidden.chmod(0o755)
        f.git("add", ".")
        f.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
              "commit", "-qm", "hidden file")
        oracle = subprocess.run(["bash", "-c", 'printf "%s\\n" gate/*-test.sh'], cwd=f.root,
                                env={**f.env, "LC_ALL": "C"}, capture_output=True, text=True, check=True)
        self.assertEqual(oracle.stdout.splitlines(), f.names)
        f.all()
        self.good(f.verify())
        self.assertCountEqual((f.base / "markers").read_text().splitlines(), f.names)

    def test_failed_suite_still_runs_later_suites(self):
        for first, status in (("#!/bin/sh\nexit 9\n", 9), ("#!/not-a-real-interpreter\n", 127)):
            with self.subTest(status=status):
                f = self.fixture(first=first)
                self.bad(f.execute(0))
                _, rows = parse_record_tsv((f.output / "gate-tests-0/record.tsv").read_text())
                self.assertEqual([r["exit"] for r in rows], [status, 0, 0])
                self.assertEqual((f.base / "markers").read_text().splitlines(), [f.names[3], f.names[6]])

    def test_output_and_source_changes_refuse_completion(self):
        f = self.fixture()
        self.good(f.execute(0))
        self.bad(f.execute(0))
        self.bad(f.cli("run", "--shard", "0/3", "--out", f.root.parent.parent / "outside"))
        self.bad(f.cli("verify", "--job", "success", "--shards", "3", f.output / "gate-tests-0"))
        for division in ("3/3", "0/0", "-1/3", "a/3", "00/1", "00/3", "0/01"):
            with self.subTest(division=division):
                result = f.cli("run", "--shard", division, "--out", f.base / "unused")
                self.assertEqual(result.returncode, 2, result.stderr + result.stdout)
        for bad_char in ("\t", "\n", "\r"):
            with self.subTest(bad_char=repr(bad_char)):
                f_bad = self.fixture(1)
                bad_suite = f_bad.root / f"gate/00{bad_char}bad-test.sh"
                bad_suite.write_text("#!/bin/sh\nexit 0\n")
                bad_suite.chmod(0o755)
                f_bad.git("add", ".")
                f_bad.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                          "commit", "-qm", "unsafe suite name")
                result = f_bad.execute(0, shards=1)
                self.assertEqual(result.returncode, 1, result.stderr + result.stdout)
                self.assertIn("unsafe suite path", result.stderr)
                self.assertFalse((f_bad.output / "gate-tests-0/record.tsv").exists())
        f = self.fixture(first='#!/bin/sh\nprintf "changed\\n" >> gate/03-test.sh\n')
        self.bad(f.execute(0), "changed during execution")
        self.assertFalse((f.output / "gate-tests-0/record.tsv").exists())

    def test_shared_selector_omission_is_rejected_by_union(self):
        f = self.fixture()
        source = f.helper.read_text()
        source = source.replace("if position % count == index)",
                                "if position % count == index and position != len(suites) - 1)")
        self.assertNotEqual(source, f.helper.read_text())
        f.helper.write_text(source)
        f.all()
        self.bad(f.verify())

    def prove_root(self, f, gate_script):
        """Make f.root hold what ci-lane.sh prove reads: the script, and the tree that the build job packed,
        which holds the gate binary. prove marks the unpacked binary executable, so it is packed without."""
        shutil.copyfile(LANES, f.root / ".github/scripts/ci-lane.sh")
        binary = f.base / "stage/.lake/build/bin/mitos-gate"
        binary.parent.mkdir(parents=True, exist_ok=True)
        binary.write_text(gate_script)
        binary.chmod(0o644)
        subprocess.run(["tar", "-I", "zstd", "-cf", str(f.base / "lake-tree.tar.zst"), "-C", str(f.base / "stage"),
                        ".lake/build/bin/mitos-gate"], check=True)

    def run_prove(self, f, env):
        return subprocess.run(["bash", ".github/scripts/ci-lane.sh", "prove"], cwd=f.root,
                              env={**f.env, "EVENT_NAME": "push", "BASE_REF": "main",
                                   "NATIVE_MARKER": str(f.base / "native-called"), "CALLS": str(f.base / "calls"), **env},
                              capture_output=True, text=True, timeout=60)

    def test_real_workflow_composition(self):
        workflow = workflow_tree.load(CI)
        prove = workflow["jobs"]["prove"]
        step = next(s for s in prove["steps"] if s.get("run") == ".github/scripts/ci-lane.sh prove")
        self.assertEqual(set(step), {"name", "env", "run"})
        self.assertEqual(step["env"], {"RULES": "${{ needs.rules.result }}", "BUILD": "${{ needs.build.result }}",
                                       "LANES": "${{ needs.lane.result }}", "EVENT_NAME": "${{ github.event_name }}",
                                       "BASE_REF": "${{ github.base_ref }}"})
        self.assertEqual(prove["env"], {"LAKE_NO_CACHE": "1"})
        # The job results come first, then the binary, then the run log that needs it, then the evidence.
        self.assertEqual(prove_steps(LANES.read_text()), ["jobs_succeeded", "unpack_gate", "runlog", "verify_selected"])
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
        # The evidence is checked against the lane result on its own, whatever ran before it.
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
                # A failed job result stops prove before it calls the gate binary.
                self.assertEqual((f.base / "calls").exists() and (f.base / "calls").read_text() != "", not expected)
                (f.base / "calls").unlink(missing_ok=True)

    def test_record_lane_executes_its_checks(self):
        jobs = workflow_tree.load(CI)["jobs"]
        record_jobs = [
            job_name for job_name, job in jobs.items() for step in job.get("steps", [])
            if re.search(r"\baccept-plugins\.sh\b", step.get("run", ""))
        ]
        self.assertEqual(record_jobs, [])
        source = LANES.read_text()
        body = source[source.index("\naccept() {\n") + len("\naccept() {\n"):]
        body = body[:body.index("\n}\n")].splitlines()
        self.assertEqual(body, [
            '  step "Lint all committed records" .github/scripts/accept-plugins.sh --lint-only',
            '  step "Every record is accepted, and the gate writes the committed record" .github/scripts/accept-plugins.sh --record',
        ])
        lane = jobs["lane"]
        self.assertIn("accept", lane["strategy"]["matrix"]["lane"])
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

    def test_workflow_shape_and_contract_mutations(self):
        jobs = workflow_tree.load(CI)["jobs"]
        worker = jobs["lane"]
        self.assertEqual(set(worker), {"needs", "runs-on", "timeout-minutes", "permissions", "strategy", "env", "steps"})
        self.assertEqual(worker["needs"], "build")
        self.assertEqual(worker["env"], {"LAKE_NO_CACHE": "1", "LANE": "${{ matrix.lane }}",
                                         "EVENT_NAME": "${{ github.event_name }}", "BASE_REF": "${{ github.base_ref }}"})
        self.assertEqual(worker["permissions"], {"contents": "read"})
        lanes = subprocess.run(["bash", str(LANES), "--lanes"], capture_output=True, text=True, check=True).stdout.split()
        self.assertEqual(worker["strategy"], {"fail-fast": "false", "matrix": {"lane": lanes}})
        self.assertNotIn("if", worker)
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
        f = self.fixture(1)
        checker = f.root / ".github/scripts/cheat-shard.test.sh"
        shutil.copyfile(ROOT / ".github/scripts/cheat-shard.test.sh", checker)
        lane_script = f.root / ".github/scripts/ci-lane.sh"
        sentence = f.root / "gate/MitosGate/CheatsShard.lean"
        sentence.parent.mkdir()
        shutil.copyfile(ROOT / "gate/MitosGate/CheatsShard.lean", sentence)
        workflow = f.root / ".github/workflows/ci.yml"
        workflow.parent.mkdir()
        lane_source = LANES.read_text()

        def check(source, lanes_source=lane_source):
            workflow.write_text(source)
            lane_script.write_text(lanes_source)
            return subprocess.run(["bash", str(checker)], capture_output=True, text=True, timeout=20)

        self.good(check(WORKFLOW))
        start, end = WORKFLOW.index("  lane:\n"), WORKFLOW.index("  # Runs when a job before it failed")
        worker_source = WORKFLOW[start:end]
        lane_step = '        run: .github/scripts/ci-lane.sh "$LANE"\n'
        prove_name = "      - name: Every job succeeded, the run log holds, and every lane family has its evidence\n"
        changes = {
            "matrix": worker_source.replace("gate-tests-1, gate-tests-2, ", "gate-tests-1, "),
            "cheat matrix": worker_source.replace("cheat-shard-1, cheat-shard-2, ", "cheat-shard-1, "),
            "swallowed failure": worker_source.replace(lane_step, "        continue-on-error: true\n" + lane_step),
            "skipped executor": worker_source.replace(lane_step, "        if: false\n" + lane_step),
            "deadline": worker_source.replace("timeout-minutes: 30", "timeout-minutes: 40"),
            "privilege": worker_source.replace("contents: read", "contents: write"),
            "own rule": worker_source.replace("    needs: build\n", "    needs: build\n    if: github.event.action != 'labeled' && true\n"),
            "evidence from tree": worker_source.replace("path: ${{ runner.temp }}/out", "path: .lake/cheats/"),
            "retention": worker_source.replace("          retention-days: 7\n", ""),
        }
        mutations = {name: (WORKFLOW[:start] + source + WORKFLOW[end:], lane_source) for name, source in changes.items()}
        for name, source in {
            "needs": WORKFLOW.replace("needs: [rules, build, lane]", "needs: [build, lane]"),
            "needs no lanes": WORKFLOW.replace("needs: [rules, build, lane]", "needs: [rules, build]"),
            "prove skips with failure": WORKFLOW.replace("if: always() && needs.build.result != 'skipped'", "if: success()"),
            "constant lane result": WORKFLOW.replace("LANES: ${{ needs.lane.result }}", "LANES: success", 1),
            "constant build result": WORKFLOW.replace("BUILD: ${{ needs.build.result }}", "BUILD: success", 1),
            "constant rules result": WORKFLOW.replace("RULES: ${{ needs.rules.result }}", "RULES: success", 1),
            "prove step hidden": WORKFLOW.replace(prove_name, prove_name + "        continue-on-error: true\n"),
            "prove step skip": WORKFLOW.replace(prove_name, prove_name + "        if: false\n"),
            "prove step other call": WORKFLOW.replace("        run: .github/scripts/ci-lane.sh prove\n", "        run: .github/scripts/ci-lane.sh rules\n"),
            "prove lost history": WORKFLOW.replace(
                "          fetch-depth: 0\n          persist-credentials: false\n\n      - uses: actions/download-artifact",
                "          persist-credentials: false\n\n      - uses: actions/download-artifact", 1),
            "rules on label events": WORKFLOW.replace(
                "  rules:\n    needs: [build]\n    if: ${{ !cancelled() && needs.build.result != 'skipped' }}\n", "  rules:\n"),
            "gate no needs": WORKFLOW.replace("  gate:\n    needs: [prove]\n", "  gate:\n"),
            "gate needs more": WORKFLOW.replace("  gate:\n    needs: [prove]\n", "  gate:\n    needs: [prove, build]\n"),
            "gate skip": WORKFLOW.replace("  gate:\n    needs: [prove]\n    if: always()\n",
                                          "  gate:\n    needs: [prove]\n    if: success()\n"),
            "gate not on cancel": WORKFLOW.replace("  gate:\n    needs: [prove]\n    if: always()\n",
                                                   "  gate:\n    needs: [prove]\n    if: ${{ !cancelled() }}\n"),
            "gate no if": WORKFLOW.replace("  gate:\n    needs: [prove]\n    if: always()\n", "  gate:\n    needs: [prove]\n"),
            "gate step skip": WORKFLOW.replace("        run: .github/scripts/ci-trust.sh aggregate\n",
                                               "        if: success()\n        run: .github/scripts/ci-trust.sh aggregate\n"),
            "gate step hidden": WORKFLOW.replace("        run: .github/scripts/ci-trust.sh aggregate\n",
                                                 "        continue-on-error: true\n        run: .github/scripts/ci-trust.sh aggregate\n"),
        }.items():
            mutations[name] = (source, lane_source)
        mutations["missing protocol test"] = (WORKFLOW, lane_source.replace("gate-tests.test.py", "omitted.test.py"))
        for name, (old, new) in {
            "count": ("gate_test_shards=3", "gate_test_shards=2"),
            "unchecked lane result": ('    [ "$LANES" = success ] ||', "    true ||"),
            "unchecked rules result": ('  [ "$RULES" = success ] ||', "  true ||"),
            "unchecked build result": ('  [ "$BUILD" = success ] ||', "  true ||"),
            "constant verify status": ('--job "lane=$LANES" --shards "$gate_test_shards"', '--job "lane=success" --shards "$gate_test_shards"'),
            "unchecked verify status": (' --job "lane=$LANES" --shards "$gate_test_shards"', ' --shards "$gate_test_shards"'),
            "constant corpus result": ('--checks "$BUILD" --shards "$LANES"', "--checks success --shards success"),
            "verify step strict shell": ("set -euo pipefail\n", ""),
            "removed verification": ("gate-bin/mitos-gate suites verify", "gate-bin/mitos-gate suites omitted"),
            "removed corpus": ("gate-bin/mitos-gate cheats aggregate", "gate-bin/mitos-gate cheats omitted"),
            "binary not executable": ("  chmod +x gate-bin/mitos-gate\n", ""),
            "prove builds Lean": ("  mkdir -p gate-bin\n", "  mkdir -p gate-bin\n  lake build mitos-gate\n"),
            "evidence swallowed": ('shard_dirs gate-test-logs gate-tests "$gate_test_shards")\n', 'shard_dirs gate-test-logs gate-tests "$gate_test_shards") || true\n'),
        }.items():
            self.assertIn(old, lane_source, name)
            mutations[name] = (WORKFLOW, lane_source.replace(old, new))
        prove_calls = [
            '  step "Every job before prove succeeded, and the lane job ran" jobs_succeeded\n',
            '  step "The gate binary that the build job linked and checked" unpack_gate\n',
            '  step "Run-log day files match the base, one record per (task, role, attempt)" runlog\n',
            '  step "The evidence of every lane family" verify_selected\n',
        ]
        self.assertIn("".join(prove_calls), lane_source)
        for name, order in {"results after the evidence": (3, 1, 2, 0), "binary unpacked after the evidence": (0, 3, 1, 2)}.items():
            mutations[name] = (WORKFLOW, lane_source.replace("".join(prove_calls), "".join(prove_calls[i] for i in order)))
        mutations["gate suites skip"] = (WORKFLOW, lane_source.replace(
            '--out "$out"\n', '--out "$out" || true\n', 1))
        mutations["shard status dropped"] = (WORKFLOW, lane_source.replace('  return "$status"\n', '  return 0\n', 1))
        # the corpus aggregate before the gate-tests, lean-tests and run-tests records
        lines = lane_source.splitlines(keepends=True)
        first = next(i for i, line in enumerate(lines) if line == '  if grep -qxF gate-tests <<< "$fams"; then\n')
        corpus = next(i for i, line in enumerate(lines) if line == '  if grep -qxF cheat-shard <<< "$fams"; then\n')
        end = next(i for i in range(corpus, len(lines)) if lines[i] == "  fi\n") + 1
        block = lines[corpus:end]
        del lines[corpus:end]
        lines[first:first] = block
        mutations["late verification"] = (WORKFLOW, "".join(lines))
        for name, (source, lanes_source) in mutations.items():
            with self.subTest(mutation=name):
                self.assertNotEqual((source, lanes_source), (WORKFLOW, lane_source))
                result = check(source, lanes_source)
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertIn("FAIL", result.stderr)


    def test_prove_helper_mutations_are_caught_by_the_selection_test(self):
        """ci-select.test.sh runs ci-lane.sh prove and its helpers, so a one-line change to any of them turns it red."""
        root = Path(tempfile.mkdtemp(prefix="prove-mutations-"))
        self.addCleanup(shutil.rmtree, root, ignore_errors=True)
        scripts = root / ".github/scripts"
        scripts.mkdir(parents=True)
        checker = scripts / "ci-select.test.sh"
        lane_script = scripts / "ci-lane.sh"
        shutil.copyfile(ROOT / ".github/scripts/ci-select.test.sh", checker)
        source = LANES.read_text()

        def run(lanes_source):
            lane_script.write_text(lanes_source)
            return subprocess.run(["bash", str(checker)], capture_output=True, text=True, timeout=120)

        self.good(run(source))
        shards = 'shard_dirs gate-test-logs gate-tests "$gate_test_shards")'
        mutations = {
            "lane result unchecked": ('[ "$LANES" = success ] || { echo "::error::a lane ended', 'true || { echo "::error::a lane ended'),
            "rules result unchecked": ('[ "$RULES" = success ] ||', "true ||"),
            "build result unchecked": ('[ "$BUILD" = success ] ||', "true ||"),
            "a skipped lane job passes": ('[ "$LANES" = skipped ] ||', "true ||"),
            "constant status for gate-tests": ('--job "lane=$LANES" --shards "$gate_test_shards"', '--job "lane=success" --shards "$gate_test_shards"'),
            "constant status for lean-tests": ('lean-tests --job "lane=$LANES"', 'lean-tests --job "lane=success"'),
            "constant status for run-tests": ('run-tests --job "lane=$LANES"', 'run-tests --job "lane=success"'),
            "constant results for the corpus": ('--checks "$BUILD" --shards "$LANES"', "--checks success --shards success"),
            "any selection accepted": ("jq -e -c -s 'if length == 1 and (.[0] | type == \"array\" and all(.[]; type == \"string\")) then .[0] else empty end'", "jq -c -s '.[0]'"),
            "an empty selection compared as text": ("if jq -e 'length == 0' <<< \"$sel\" > /dev/null; then", "if [ \"${SELECTED}\" = '[]' ]; then"),
            "an unknown family passes": ('      *) echo "::error::prove verifies no evidence of the lane family $fam"; return 1 ;;', "      *) ;;"),
            "merged logs unchecked": ('    [ -n "$(ls -A merged 2>/dev/null)" ] ||', "    true ||"),
            "prove selects one lane": ("SELECTED=$(lanes | jq -Rnc '[inputs]')", "SELECTED='[\"eval\"]'"),
            "prove selects no lane": ("SELECTED=$(lanes | jq -Rnc '[inputs]')", "SELECTED='[]'"),
            "run log without the merge base": ('base=$(git merge-base "origin/$BASE_REF" HEAD)', "base=$(git rev-parse HEAD)"),
            "run log without --base": ('gate-bin/mitos-gate runlog --base "$dir/ops/runs" --head ops/runs', "gate-bin/mitos-gate runlog --head ops/runs"),
            "run log not run": ("    gate-bin/mitos-gate runlog --head ops/runs", "    : runlog --head ops/runs"),
            "binary not marked executable": ("  chmod +x gate-bin/mitos-gate\n", ""),
            "fewer gate-tests shards": ("gate_test_shards=3", "gate_test_shards=2"),
            "shard numbers of two digits": ("s/-[0-9]+$//", "s/-[0-9]$//"),
        }
        for name, (old, new) in mutations.items():
            with self.subTest(mutation=name):
                self.assertIn(old, source, name)
                result = run(source.replace(old, new, 1))
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertIn("FAIL", result.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
