#!/usr/bin/env python3
import hashlib
import itertools
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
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

    def verify(self, status="success", checks_eval="success", shards=3, parent=None, env=None, dirs=None, cwd=None):
        shard_dirs = dirs if dirs is not None else [
            str((parent or self.output) / f"gate-tests-{i}") for i in range(shards)
        ]
        return subprocess.run(
            [
                str(GATE_BIN),
                "suites",
                "verify",
                "--root",
                str(self.root),
                "--job",
                f"checks-eval={checks_eval}",
                "--job",
                f"gate-tests={status}",
                "--shards",
                str(shards),
                *shard_dirs,
            ],
            cwd=cwd or self.root,
            env=env or self.env,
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

    def test_receiver_rejects_missing_tracked_source(self):
        for mutation in ("deleted", "dirty-forged-digest", "head-100644", "unexecutable",
                         "symlink", "untracked", "symlink-gate-dir"):
            with self.subTest(mutation=mutation):
                f = self.fixture(4)
                f.all()
                self.good(f.verify())
                if mutation == "deleted":
                    (f.root / f.names[-1]).unlink()
                    self.bad(f.verify(), "inventory differs from Git HEAD")
                elif mutation == "dirty-forged-digest":
                    suite = f.root / f.names[0]
                    old_digest = hashlib.sha256(suite.read_bytes()).hexdigest()
                    suite.write_text(suite.read_text() + "echo tampered\n")
                    new_digest = hashlib.sha256(suite.read_bytes()).hexdigest()
                    record = f.output / "gate-tests-0/record.tsv"
                    record.write_text(record.read_text().replace(old_digest, new_digest),
                                      encoding="utf-8", newline="\n")
                    self.bad(f.verify(), "differs from the checkout")
                elif mutation == "head-100644":
                    f.git("update-index", "--chmod=-x", f.names[0])
                    f.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                          "commit", "-qm", "drop exec bit")
                    (f.root / f.names[0]).chmod(0o755)
                    new_commit = subprocess.check_output(
                        ["git", "-C", str(f.root), "rev-parse", "HEAD"], text=True).strip()
                    new_tree = subprocess.check_output(
                        ["git", "-C", str(f.root), "rev-parse", "HEAD^{tree}"], text=True).strip()
                    for idx in range(3):
                        rec = f.output / f"gate-tests-{idx}/record.tsv"
                        lines = rec.read_text().splitlines()
                        lines[2] = f"commit={new_commit}"
                        lines[3] = f"tree={new_tree}"
                        rec.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
                    self.bad(f.verify(), "not executable in the checkout")
                elif mutation == "unexecutable":
                    (f.root / f.names[0]).chmod(0o644)
                    self.bad(f.verify(), "not an executable regular suite")
                elif mutation == "symlink":
                    target = f.root / f.names[0]
                    target.unlink()
                    target.symlink_to(f.root / f.names[1])
                    self.bad(f.verify(), "not an executable regular suite")
                elif mutation == "untracked":
                    extra = f.root / "gate/extra-test.sh"
                    extra.write_text("#!/bin/sh\ntrue\n")
                    extra.chmod(0o755)
                    self.bad(f.verify(), "inventory differs from Git HEAD")
                else:
                    real_gate = f.base / "real-gate"
                    shutil.move(str(f.root / "gate"), str(real_gate))
                    (f.root / "gate").symlink_to(real_gate, target_is_directory=True)
                    self.bad(f.verify(), "gate directory is not a regular directory")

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

    def test_status_and_schema_mutations(self):
        f = self.fixture()
        f.all()
        for status in ("failure", "cancelled", "skipped", "timed_out", "", "unknown"):
            self.bad(f.verify(status=status), "not success")
            self.bad(f.verify(checks_eval=status), "not success")
        for bad_run_id in ("0", "", "abc"):
            with self.subTest(run_id=bad_run_id):
                self.bad(f.verify(env={**f.env, "GITHUB_RUN_ID": bad_run_id}), "positive decimal run id")
        original = f.output / "gate-tests-0/record.tsv"
        content = original.read_text()
        lines = content.splitlines()

        def edit_row(index, fn):
            out = list(lines)
            cols = out[5 + index].split("\t")
            out[5 + index] = "\t".join(fn(cols))
            return "\n".join(out) + "\n"

        changes = {
            "version": content.replace("version=1\n", "version=2\n", 1),
            "boolean-version": content.replace("version=1\n", "version=true\n", 1),
            "run": content.replace("run=12345\n", "run=6789\n", 1),
            "commit": "\n".join([lines[0], lines[1], f"commit={'0' * 40}", *lines[3:]]) + "\n",
            "tree": "\n".join([*lines[:3], f"tree={'0' * 40}", *lines[4:]]) + "\n",
            "index": content.replace("shard=0/3\n", "shard=1/3\n", 1),
            "count": content.replace("shard=0/3\n", "shard=0/4\n", 1),
            "leading-zero-shard": content.replace("shard=0/3\n", "shard=00/3\n", 1),
            "boolean-index": content.replace("shard=0/3\n", "shard=false/3\n", 1),
            "extra-header": "\n".join([*lines[:5], "extra=unknown", *lines[5:]]) + "\n",
            "duplicate-header": "version=1\n" + content,
            "missing-header": "\n".join([*lines[:3], *lines[4:]]) + "\n",
            "omitted-suite": "\n".join(lines[:-1]) + "\n",
            "duplicated-suite": "\n".join([*lines, lines[5]]) + "\n",
            "wrong-suite": edit_row(0, lambda c: [f.names[1], c[1], c[2], c[3]]),
            "digest": edit_row(0, lambda c: [c[0], "0" * 64, c[2], c[3]]),
            "uppercase-digest": edit_row(0, lambda c: [c[0], c[1].upper(), c[2], c[3]]),
            "nonzero": edit_row(0, lambda c: [c[0], c[1], "1", c[3]]),
            "leading-zero-exit": edit_row(0, lambda c: [c[0], c[1], "00", c[3]]),
            "boolean-exit": edit_row(0, lambda c: [c[0], c[1], "false", c[3]]),
            "float-exit": edit_row(0, lambda c: [c[0], c[1], "0.0", c[3]]),
            "log-traversal": edit_row(0, lambda c: [c[0], c[1], c[2], "../outside"]),
            "row-extra-column": edit_row(0, lambda c: [*c, "extra"]),
            "row-missing-column": edit_row(0, lambda c: c[:3]),
            "reordered": "\n".join([*lines[:5], *reversed(lines[5:])]) + "\n",
            "crlf": content.replace("\n", "\r\n"),
            "no-trailing-newline": content[:-1],
            "trailing-blank-line": content + "\n",
            "empty-file": "",
        }
        for label, mutated in changes.items():
            with self.subTest(mutation=label):
                original.write_bytes(mutated.encode("utf-8"))
                self.bad(f.verify())
        with self.subTest(mutation="non-utf8"):
            original.write_bytes(b"\xff\xfe\xfd")
            self.bad(f.verify())
        original.write_text(content, encoding="utf-8", newline="\n")
        self.good(f.verify(env={**f.env, "GITHUB_RUN_ATTEMPT": "2"}))

    def test_missing_extra_partial_and_symlink_evidence(self):
        for mutation in ("missing-log", "symlink-log", "missing-record", "partial", "extra-file",
                         "subdir-in-shard", "extra-shard", "missing-shard", "symlink-shard"):
            with self.subTest(mutation=mutation):
                f = self.fixture(4)
                f.all()
                shard = f.output / "gate-tests-0"
                if mutation in ("missing-log", "symlink-log"):
                    (shard / "000.log").unlink()
                    if mutation == "symlink-log":
                        (shard / "000.log").symlink_to(f.output / "gate-tests-1/000.log")
                elif mutation == "missing-record":
                    (shard / "record.tsv").unlink()
                elif mutation == "partial":
                    (shard / "record.tsv").rename(shard / "record.tmp")
                elif mutation == "extra-file":
                    (shard / "extra").touch()
                elif mutation == "subdir-in-shard":
                    (shard / "sub").mkdir()
                elif mutation == "extra-shard":
                    (f.output / "gate-tests-3").mkdir()
                elif mutation == "missing-shard":
                    shutil.rmtree(shard)
                else:
                    shutil.rmtree(shard)
                    shard.symlink_to(f.output / "gate-tests-1", target_is_directory=True)
                self.bad(f.verify())

    def test_receiver_path_guards_and_large_shards(self):
        f = self.fixture(4)
        f.all()
        sym_parent = f.base / "sym_bundles"
        sym_parent.symlink_to(f.output, target_is_directory=True)
        with self.subTest(case="symlink-parent"):
            self.bad(f.verify(parent=sym_parent), "share one regular parent")
        with self.subTest(case="p12-symlink-parent-dotdot"):
            self.bad(f.verify(dirs=[f"{sym_parent}/gate-tests-0/../gate-tests-{i}" for i in range(3)]))
        with self.subTest(case="p9-internal-dot"):
            self.bad(f.verify(dirs=[
                f"{f.output}/./gate-tests-0",
                str(f.output / "gate-tests-1"),
                str(f.output / "gate-tests-2"),
            ]))
        with self.subTest(case="duplicate-dir-arg"):
            self.bad(f.verify(dirs=[
                str(f.output / "gate-tests-0"),
                str(f.output / "gate-tests-0"),
                str(f.output / "gate-tests-2"),
            ]), "unique shard directories")
        with self.subTest(case="cross-parent"):
            other = f.base / "other"
            other.mkdir()
            shutil.copytree(f.output / "gate-tests-2", other / "gate-tests-2")
            self.bad(f.verify(dirs=[
                str(f.output / "gate-tests-0"),
                str(f.output / "gate-tests-1"),
                str(other / "gate-tests-2"),
            ]), "share one regular parent")

        f1 = self.fixture(1)
        f1.all(shards=1)
        with self.subTest(case="relative-and-trailing-slash-valid"):
            self.good(f1.verify(shards=1, dirs=["bundles/gate-tests-0"], cwd=f1.base))
            self.good(f1.verify(shards=1, dirs=["bundles/gate-tests-0/"], cwd=f1.base))
        with self.subTest(case="p12b-escape-dotdot"):
            fake_parent = f1.base / "fake_parent"
            fake_parent.mkdir()
            (fake_parent / ".poison").touch()
            (fake_parent / "escape").symlink_to(f1.output / "gate-tests-0", target_is_directory=True)
            self.bad(f1.verify(shards=1, dirs=[f"{fake_parent}/escape/../gate-tests-0"]))
        with self.subTest(case="p9-leading-dot"):
            self.bad(f1.verify(shards=1, dirs=["./gate-tests-0"], cwd=f1.output))
        with self.subTest(case="l28-large-shards"):
            start = time.monotonic()
            result = f1.verify(shards=50000, dirs=[str(f1.output / "gate-tests-0")])
            elapsed = time.monotonic() - start
            self.assertEqual(result.returncode, 1, result.stderr + result.stdout)
            self.assertIn("expected positive shard count matching directory count", result.stderr)
            self.assertLess(elapsed, 0.5, f"large --shards check took {elapsed:.3f}s")

    def test_shared_selector_omission_is_rejected_by_union(self):
        f = self.fixture()
        source = f.helper.read_text()
        source = source.replace("if position % count == index)",
                                "if position % count == index and position != len(suites) - 1)")
        self.assertNotEqual(source, f.helper.read_text())
        f.helper.write_text(source)
        f.all()
        self.bad(f.verify())

    def test_real_workflow_composition(self):
        workflow = workflow_tree.load(CI)
        prove = workflow["jobs"]["prove"]
        results = next(s for s in prove["steps"] if s.get("name") == "Every job before prove succeeded")
        verify_step = next(s for s in prove["steps"] if s.get("name", "").startswith("Verify gate test shards"))
        cheat_step = next(s for s in prove["steps"] if s.get("name", "").startswith("Cheat corpus is rejected"))
        self.assertEqual(set(verify_step), {"name", "env", "run"})
        self.assertEqual(set(cheat_step), {"name", "env", "run"})
        self.assertTrue(verify_step["run"].startswith("set -euo pipefail\n"))
        self.assertEqual(verify_step["env"], {"LANES": "${{ needs.lane.result }}"})
        self.assertEqual(cheat_step["env"], {"BUILD": "${{ needs.build.result }}",
                                             "LANES": "${{ needs.lane.result }}"})
        order = [prove["steps"].index(s) for s in (results, verify_step, cheat_step)]
        self.assertEqual(order, sorted(order))
        f = self.fixture()
        f.all()
        shutil.copytree(f.output, f.root / "gate-test-logs")
        (f.root / "gate-bin").mkdir()
        (f.root / "gate-bin/mitos-gate").write_text(
            f'#!/bin/sh\nif [ "$1" = "suites" ]; then\n  exec "{GATE_BIN}" "$@"\nfi\n'
            'printf "%s\\n" "$*" > "$NATIVE_MARKER"\nmkdir merged\n')
        marker = f.base / "native-called"
        ok = {"RULES": "success", "BUILD": "success", "LANES": "success"}

        def run(script, env):
            return subprocess.run(["bash", "-c", script], cwd=f.root,
                                  env={**env, "NATIVE_MARKER": str(marker)},
                                  capture_output=True, text=True, timeout=20)

        def run_prove_steps(env):
            for step in (verify_step, cheat_step):
                result = run(step["run"], env)
                if result.returncode != 0:
                    return result
            return result

        for job in ("RULES", "BUILD", "LANES"):
            for status in ("failure", "cancelled", "skipped", "timed_out", "", "unknown", "Success", "success"):
                with self.subTest(job=job, status=status):
                    env = {**f.env, **ok, job: status}
                    first = run(results["run"], env)
                    if status != "success":
                        self.bad(first)
                        continue
                    self.good(first)
                    self.good(run_prove_steps(env))
                    self.assertTrue(marker.exists())
                    self.assertIn('--checks success --shards success --merged merged', marker.read_text())
                    marker.unlink()
                    shutil.rmtree(f.root / "merged")
        for status in ("failure", "cancelled", "skipped", "timed_out", "", "unknown", "Success"):
            with self.subTest(verify_without_results_step=status):
                self.bad(run_prove_steps({**f.env, **ok, "LANES": status}))
                self.assertFalse(marker.exists())
                self.assertFalse((f.root / "merged").exists())
        env = {key: value for key, value in {**f.env, **ok}.items() if key != "LANES"}
        self.bad(run_prove_steps(env))
        self.assertFalse(marker.exists())
        (f.root / "gate-test-logs/gate-tests-0/record.tsv").unlink()
        self.bad(run_prove_steps({**f.env, **ok}))
        self.assertFalse(marker.exists())
        self.assertFalse((f.root / "merged").exists())

    def test_prove_fails_unless_every_job_succeeded(self):
        step = next(s for s in workflow_tree.load(CI)["jobs"]["prove"]["steps"]
                    if s.get("name") == "Every job before prove succeeded")
        self.assertEqual(set(step), {"name", "env", "run"})
        self.assertEqual(step["env"], {
            "RULES": "${{ needs.rules.result }}",
            "BUILD": "${{ needs.build.result }}",
            "LANES": "${{ needs.lane.result }}",
        })
        statuses = ("success", "failure", "cancelled", "skipped", "timed_out", "", "bogus")
        for rules, build, lanes in itertools.product(statuses, repeat=3):
            with self.subTest(rules=rules, build=build, lanes=lanes):
                result = subprocess.run(["bash", "-e", "-c", step["run"]],
                    env={**os.environ, "RULES": rules, "BUILD": build, "LANES": lanes},
                    capture_output=True, text=True, timeout=5)
                if rules != "success":
                    expected = [f"::error::rules ended {rules}"]
                elif build != "success":
                    expected = [f"::error::build ended {build}"]
                elif lanes != "success":
                    expected = [f"::error::a lane ended {lanes}"]
                else:
                    expected = []
                self.assertEqual(result.returncode, int(bool(expected)))
                self.assertEqual(result.stdout.splitlines(), expected)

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
        verify_name = "      - name: Verify gate test shards (mitos-gate suites verify)\n"
        verify_env = "        env:\n          LANES: ${{ needs.lane.result }}\n        run: |\n          set -euo pipefail\n"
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
            "count": WORKFLOW.replace("--shards 3 \\", "--shards 2 \\"),
            "needs": WORKFLOW.replace("needs: [rules, build, lane]", "needs: [build, lane]"),
            "needs no lanes": WORKFLOW.replace("needs: [rules, build, lane]", "needs: [rules, build]"),
            "prove skips with failure": WORKFLOW.replace("if: always() && needs.build.result != 'skipped'", "if: success()"),
            "constant lane result": WORKFLOW.replace("LANES: ${{ needs.lane.result }}", "LANES: success", 1),
            "constant build result": WORKFLOW.replace("BUILD: ${{ needs.build.result }}", "BUILD: success", 1),
            "unchecked lane result": WORKFLOW.replace('[ "$LANES" = success ] ||', 'true ||'),
            "constant verify status": WORKFLOW.replace(verify_env, verify_env.replace("${{ needs.lane.result }}", "success")),
            "unchecked verify status": WORKFLOW.replace('            --job "lane=${LANES:-}" \\\n', ''),
            "verify step hidden": WORKFLOW.replace(verify_name, verify_name + "        continue-on-error: true\n"),
            "verify step skip": WORKFLOW.replace(verify_name, verify_name + "        if: false\n"),
            "verify step strict shell": WORKFLOW.replace(
                "          set -euo pipefail\n          chmod +x gate-bin/mitos-gate\n",
                "          chmod +x gate-bin/mitos-gate\n",
            ),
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
            "removed verification": WORKFLOW.replace("gate-bin/mitos-gate suites verify", "gate-bin/mitos-gate suites omitted"),
        }.items():
            mutations[name] = (source, lane_source)
        mutations["missing protocol test"] = (WORKFLOW, lane_source.replace("gate-tests.test.py", "omitted.test.py"))
        mutations["gate suites skip"] = (WORKFLOW, lane_source.replace(
            '--out "$out"\n', '--out "$out" || true\n', 1))
        mutations["shard status dropped"] = (WORKFLOW, lane_source.replace('  return "$status"\n', '  return 0\n', 1))
        lines = WORKFLOW.splitlines(keepends=True)
        verify_at = next(i for i, line in enumerate(lines) if "Verify gate test shards" in line)
        cheat_at = next(i for i, line in enumerate(lines) if "Cheat corpus is rejected" in line)
        verify_block = lines[verify_at:cheat_at]
        del lines[verify_at:cheat_at]
        upload_at = next(i for i, line in enumerate(lines) if "Upload the merged cheat logs" in line)
        lines[upload_at:upload_at] = verify_block
        mutations["late verification"] = ("".join(lines), lane_source)
        for name, (source, lanes_source) in mutations.items():
            with self.subTest(mutation=name):
                self.assertNotEqual((source, lanes_source), (WORKFLOW, lane_source))
                result = check(source, lanes_source)
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertIn("FAIL", result.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
