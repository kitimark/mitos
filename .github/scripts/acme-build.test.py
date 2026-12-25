"""Tests of the main-only artifact and an optional Linux sandbox round trip."""
import contextlib
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch
import zipfile

spec = importlib.util.spec_from_file_location("acme", Path(__file__).with_name("acme-build.py"))
acme = importlib.util.module_from_spec(spec)
sys.dont_write_bytecode = True
spec.loader.exec_module(acme)

RUN = dict(path=".github/workflows/main-cache.yml", event="workflow_dispatch",
           head_branch="main", head_repository=dict(full_name="org/repo"), id=12,
           status="completed", conclusion="success", head_sha="a" * 40)


def fixture(extra=None):
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w") as archive:
        archive.writestr("lib/lean/Models/Example.olean", b"sample")
        if extra is not None:
            archive.writestr(extra, b"extra")
    return buf.getvalue()


class AcmeTest(unittest.TestCase):
    def test_only_main(self):
        self.assertTrue(acme.producer(RUN, "org/repo"))
        self.assertTrue(acme.producer(dict(RUN, event="push"), "org/repo"))
        for change in [dict(event="workflow_run"), dict(event="pull_request"),
                       dict(head_branch="other"), dict(head_repository=dict(full_name="fork/repo")),
                       dict(path="other"), dict(status="in_progress"), dict(conclusion="failure")]:
            self.assertFalse(acme.producer(dict(RUN, **change), "org/repo"))

    def test_inputs(self):
        with tempfile.TemporaryDirectory() as root, contextlib.chdir(root):
            def git(*args):
                return subprocess.check_output(["git", *args], text=True).strip()
            def commit(file):
                path = Path(file)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("change")
                git("add", file)
                git("-c", "user.name=test", "-c", "user.email=test@example.org",
                    "-c", "commit.gpgsign=false", "commit", "-qm", "test")
            git("init", "-q")
            commit("base")
            base = git("rev-parse", "HEAD")
            commit("eval/score/Main.lean")
            self.assertTrue(acme.matches(base))
            self.assertFalse(acme.matches(git("rev-parse", "HEAD")))
            for path in ["core/Mitos/X.lean", "examples/acme/Plugins/X.lean",
                         "examples/acme/lake-manifest.json", "lean-toolchain",
                         "gate/MitosGate/Sandbox.lean", ".github/workflows/main-cache.yml"]:
                previous = git("rev-parse", "HEAD")
                commit(path)
                self.assertFalse(acme.matches(previous), path)

    def test_download(self):
        data = fixture()
        item = dict(name="acme-build", id=4, expired=False,
                    digest="sha256:" + hashlib.sha256(data).hexdigest())
        def fetch(items):
            responses = [json.dumps(dict(workflow_runs=[RUN])), json.dumps(dict(artifacts=items)), data]
            with patch.object(acme, "matches", return_value=True), \
                    patch.object(subprocess, "check_output", side_effect=responses):
                return acme.download("org/repo")
        self.assertEqual(fetch([item]), data)
        self.assertIsNone(fetch([dict(item, expired=True)]))
        self.assertIsNone(fetch([dict(item, name="other")]))
        with self.assertRaises(ValueError):
            fetch([dict(item, digest="bad")])

    def test_atomic(self):
        with tempfile.TemporaryDirectory() as root:
            ws = Path(root).resolve()
            dest = ws / ".lake"
            link = zipfile.ZipInfo("lib/lean/link")
            link.external_attr = (stat.S_IFLNK | 0o777) << 16
            for bad in [link, "ir/../../outside", "config/pins", "/absolute"]:
                with self.assertRaises(ValueError):
                    acme.install(ws, fixture(bad))
                self.assertFalse(dest.exists())
            with self.assertRaises(zipfile.BadZipFile):
                acme.install(ws, b"broken")
            self.assertFalse(dest.exists())
            acme.install(ws, fixture())
            self.assertEqual((dest / "build/lib/lean/Models/Example.olean").read_bytes(), b"sample")
            with self.assertRaises(ValueError):
                acme.install(ws, fixture())

    def test_no_download_on_mismatch(self):
        with patch.object(acme, "matches", return_value=False), \
                patch.object(subprocess, "check_output", return_value=json.dumps(dict(workflow_runs=[RUN]))) as get:
            self.assertIsNone(acme.download("org/repo"))
            self.assertEqual(get.call_count, 1)


def replay():
    """Exercise the same restore, sandbox and scorer checks as on a hit, without network."""
    lake = acme.WORKSPACE / ".lake"
    build = lake / "build"

    def modules():
        return {p.relative_to(build): hashlib.sha256(p.read_bytes()).digest()
                for p in build.rglob("*.olean")}

    expected = modules()
    if not expected:
        raise RuntimeError("no modules in sandbox output")
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as archive:
        for path in build.rglob("*"):
            if path.is_file():
                archive.write(path, path.relative_to(build))
    data = buf.getvalue()
    print(f"acme: {len(data)} compressed bytes, {len(expected)} modules", flush=True)
    with tempfile.TemporaryDirectory(dir=".lake") as tmp:
        original = Path(tmp) / "original"
        lake.rename(original)
        try:
            for i in range(5):
                start = time.monotonic()
                acme.install(acme.WORKSPACE, data)
                restored = time.monotonic()
                subprocess.run(["lake", "exe", "mitos-gate", "sandbox", "build", "--workspace",
                                str(acme.WORKSPACE)], check=True)
                built = time.monotonic()
                subprocess.run(["lake", "--dir", "eval/score", "build", "--no-build",
                                "acme/Models", "acme/Plugins"], check=True)
                done = time.monotonic()
                if modules() != expected:
                    raise RuntimeError("the set or bytes of the sandbox modules changed")
                print(f"acme replay {i + 1}: restore {restored-start:.3f}s, sandbox {built-restored:.3f}s, "
                      f"scorer check {done-built:.3f}s, all modules match", flush=True)
                lake.rename(Path(tmp) / str(i))
        finally:
            if lake.exists():
                lake.rename(Path(tmp) / "failed")
            original.rename(lake)


if __name__ == "__main__":
    if sys.argv[1:] == ["--replay"]:
        replay()
    else:
        unittest.main()
