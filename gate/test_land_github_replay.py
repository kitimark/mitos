import os
import subprocess
import sys
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from land_github_api import LAB_REPO
from land_github_replay import check_remote_fixture, prepare_replay, publish_replay, verify_fixture
from land_local_git import GitError, LocalGit


RUN = subprocess.run
TOPIC = "land-lab/replay"


class GitHubLabReplayTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.work = self.root / "work"
        self.bare = self.root / "remote.git"
        self.work.mkdir()
        self.git("init", "--bare", "--template=", self.bare)
        self.git("init", "--template=", "-b", "main")
        self.commit("sample.txt", "PASS\n")
        self.git("branch", TOPIC)
        self.base = self.commit("advance.txt", "ONE\n")
        self.git("switch", TOPIC)
        self.head = self.commit("fixture.txt", "ONE\n")
        self.git("push", self.bare, "main", TOPIC)
        self.lab = Mock(repo=LAB_REPO, id=42)
        self.target = SimpleNamespace(pr=6, ref=TOPIC, head=self.head, base=self.base)
        self.lab.pull.return_value = self.target
        self.calls = []
        self.before_push = None
        self.enterContext(patch.dict(os.environ, {"GH_TOKEN": "test-fixture"}))
        self.enterContext(patch("land_github_replay.subprocess.run", side_effect=self.file_transport))

    def git(self, *args):
        cmd = ["git", "-C", str(self.work), "-c", "user.name=Fixture", "-c", "user.email=lab@example.invalid",
               "-c", f"core.hooksPath={os.devnull}", *args]
        return RUN(cmd, env={"PATH": os.environ["PATH"], "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull},
                   check=True, capture_output=True, text=True).stdout.strip()

    def commit(self, name, content=None):
        (self.work / name).parent.mkdir(parents=True, exist_ok=True)
        (self.work / name).write_text(name if content is None else content)
        self.git("add", "--", name)
        self.git("commit", "-m", name)
        return self.git("rev-parse", "HEAD")

    def file_transport(self, command, *, env, **options):
        url = f"https://github.com/{LAB_REPO}.git"
        at = command.index(url)
        self.assertEqual(command.count(url), 1)
        self.assertEqual(env["GIT_ALLOW_PROTOCOL"], "https")
        self.assertEqual(env["GH_TOKEN"], "test-fixture")
        self.assertIn("http.followRedirects=false", command)
        self.assertIn("credential.helper=!gh auth git-credential", command)
        self.assertNotIn(env["GH_TOKEN"], command)
        self.calls.append(command)
        if "push" in command and self.before_push:
            self.before_push()
        mirror = command[:at] + [self.bare.as_uri()] + command[at + 1:]
        return RUN(mirror, env={**env, "GIT_ALLOW_PROTOCOL": "file"}, **options)

    def source_head(self):
        return self.git("--git-dir", self.bare, "rev-parse", f"refs/heads/{TOPIC}")

    def test_replay_publishes_only_the_synthetic_head_with_its_explicit_lease(self):
        result = prepare_replay(self.lab, 6, self.root)
        self.assertEqual((result.pr, result.ref, result.head, result.base), (6, TOPIC, self.head, self.base))
        self.assertNotEqual(result.candidate, self.head)
        self.assertEqual(self.source_head(), self.head)
        self.assertTrue(publish_replay(self.lab, result))
        self.assertEqual(self.lab.installation.call_count, 1)
        self.assertEqual(self.lab.pull.call_count, 2)
        push = self.calls[-1]
        source = f"refs/heads/{TOPIC}"
        self.assertIn(f"--force-with-lease={source}:{self.head}", push)
        self.assertEqual(push[push.index(f"https://github.com/{LAB_REPO}.git") + 1:], [f"{result.candidate}:{source}"])
        self.assertEqual(self.source_head(), result.candidate)
        self.assertEqual(self.git("--git-dir", self.bare, "rev-parse", f"{source}^"), self.base)
        self.assertEqual(self.git("--git-dir", self.bare, "rev-parse", "refs/heads/main"), self.base)
        self.assertEqual(self.git("--git-dir", self.bare, "show", f"{source}:fixture.txt"), "ONE")

    def test_up_to_date_source_runs_no_push_and_empty_source_is_refused(self):
        self.git("rebase", "main")
        self.target.head = self.git("rev-parse", "HEAD")
        self.git("push", "--force", self.bare, TOPIC)
        ready = prepare_replay(self.lab, 6, self.root)
        self.assertEqual(ready.head, ready.candidate)
        self.assertFalse(publish_replay(self.lab, ready))
        self.assertEqual(len(self.calls), 1)
        self.git("push", "--force", self.bare, f"main:refs/heads/{TOPIC}")
        self.target.head = self.base
        with self.assertRaises(GitError):
            prepare_replay(self.lab, 6, self.root)
        self.assertFalse(any("push" in cmd for cmd in self.calls))

    def test_foreign_source_and_same_candidate_from_another_writer_are_not_success(self):
        result = prepare_replay(self.lab, 6, self.root)
        foreign = self.commit("foreign")
        self.before_push = lambda: self.git("push", self.bare, TOPIC)
        with self.assertRaises(GitError):
            publish_replay(self.lab, result)
        self.assertEqual(self.source_head(), foreign)
        self.before_push = lambda: self.git("--git-dir", result.directory, "push", "--force",
                                           self.bare, f"{result.candidate}:refs/heads/{TOPIC}")
        with self.assertRaises(GitError):
            publish_replay(self.lab, result)
        self.assertEqual(self.source_head(), result.candidate)

    def test_changed_base_or_fetched_source_cannot_be_published(self):
        result = prepare_replay(self.lab, 6, self.root)
        self.target.base = self.head
        with self.assertRaises(GitError):
            publish_replay(self.lab, result)
        self.target.base = self.base
        self.target.head = self.base
        with self.assertRaises(GitError):
            prepare_replay(self.lab, 6, self.root)
        self.assertEqual(self.source_head(), self.head)
        self.assertFalse(any("push" in cmd for cmd in self.calls))

    def test_receiver_can_reject_an_otherwise_valid_leased_source_update(self):
        result = prepare_replay(self.lab, 6, self.root)
        self.git("--git-dir", self.bare, "config", "receive.denyNonFastForwards", "true")
        with self.assertRaises(GitError):
            publish_replay(self.lab, result)
        self.assertEqual(self.source_head(), self.head)
        self.assertEqual(self.git("--git-dir", self.bare, "rev-parse", "refs/heads/main"), self.base)

    def test_source_lease_does_not_lock_remote_main(self):
        result = prepare_replay(self.lab, 6, self.root)
        self.git("switch", "main")
        new_main = self.commit("later")
        self.before_push = lambda: self.git("push", self.bare, "main")
        self.assertTrue(publish_replay(self.lab, result))
        self.assertEqual(self.git("--git-dir", self.bare, "rev-parse", "refs/heads/main"), new_main)
        self.assertEqual(self.git("--git-dir", self.bare, "rev-parse", f"{result.candidate}^"), self.base)

    def test_mismatched_prepared_candidate_does_not_push(self):
        result = prepare_replay(self.lab, 6, self.root)
        with self.assertRaises(GitError):
            publish_replay(self.lab, replace(result, candidate=self.base))
        self.assertFalse(any("push" in cmd for cmd in self.calls))

    def test_stale_installation_identity_or_main_source_stops_before_git(self):
        self.lab.installation.side_effect = GitError("invalid installation")
        result = prepare_replay(self.lab, 6, self.root)
        self.lab.installation.assert_not_called()
        with self.assertRaises(GitError):
            publish_replay(self.lab, result)
        self.lab.installation.side_effect = None
        self.lab.id += 1
        with self.assertRaises(GitError):
            publish_replay(self.lab, result)
        self.lab.id -= 1
        for unsafe in ("main", "land-lab/../main", "land-lab/nested/topic", "--all"):
            self.target.ref = unsafe
            with self.subTest(ref=unsafe), self.assertRaises(GitError):
                prepare_replay(self.lab, 6, self.root)
        self.lab.repo = "kitimark/mitos"
        self.target.ref = TOPIC
        with self.assertRaises(GitError):
            publish_replay(self.lab, result)
        self.assertEqual(len(self.calls), 1)
        self.assertEqual(self.source_head(), self.head)

    def test_local_preflight_refuses_paths_modes_renames_and_unsafe_intermediate_commits(self):
        directory = f"--git-dir={self.work / '.git'}"
        for name in ("gate/land_github_lab.py", ".github/workflows/extra.yml", "labs/land/candidate.yml",
                     ".gitattributes", "example.sh", "lab-no-check/tool.py", "fixture.txt.bak", "FIXTURE.TXT"):
            with self.subTest(path=name):
                self.git("reset", "--hard", self.head)
                (self.work / "fixture.txt").write_text("TWO\n")
                self.git("add", "fixture.txt")
                bad = self.commit(name, "ONE\n")
                with self.assertRaises(GitError):
                    verify_fixture(directory, self.base, bad)
                self.git("rm", "--", name)
                changed_back = self.commit("fixture.txt", "ONE\n")
                with self.assertRaises(GitError):
                    verify_fixture(directory, self.base, changed_back)
        for change in ("executable", "symlink", "gitlink", "rename", "delete", "other content"):
            with self.subTest(change=change):
                self.git("reset", "--hard", self.head)
                if change == "executable":
                    (self.work / "fixture.txt").write_text("TWO\n")
                    self.git("add", "fixture.txt")
                    self.git("update-index", "--chmod=+x", "fixture.txt")
                elif change == "symlink":
                    (self.work / "fixture.txt").unlink()
                    (self.work / "fixture.txt").symlink_to("sample.txt")
                    self.git("add", "fixture.txt")
                elif change == "gitlink":
                    self.git("update-index", "--cacheinfo", f"160000,{self.head},fixture.txt")
                elif change == "rename":
                    self.git("mv", "fixture.txt", "advance.txt")
                elif change == "delete":
                    self.git("rm", "fixture.txt")
                else:
                    (self.work / "fixture.txt").write_text("UNAPPROVED\n")
                    self.git("add", "fixture.txt")
                self.git("commit", "-m", change)
                with self.assertRaises(GitError):
                    verify_fixture(directory, self.base, self.git("rev-parse", "HEAD"))

    def test_missing_requires_only_the_exact_probe_and_uses_pinned_objects(self):
        self.git("switch", "main")
        probe = self.commit("lab-no-check/probe.txt", "ONE\n")
        self.git("push", self.bare, f"{probe}:refs/heads/land-lab/missing")
        pull = SimpleNamespace(base=self.base, head=probe)
        check_remote_fixture(self.lab, pull, "missing", on_base=True)
        self.assertEqual(self.calls[-1][-2:], [self.base, probe])
        script = Path(__file__).with_name("land_github_replay.py")
        command = [sys.executable, "-IB", str(script), str(self.work / ".git"), self.base, probe, "--missing"]
        self.assertIn(probe, RUN(command, check=True, capture_output=True, text=True).stdout)
        wrong = self.commit("fixture.txt", "TWO\n")
        self.git("push", self.bare, f"{wrong}:refs/heads/land-lab/mixed")
        with self.assertRaises(GitError):
            check_remote_fixture(self.lab, SimpleNamespace(base=self.base, head=wrong), "missing", on_base=True)
        with self.assertRaises(GitError):
            verify_fixture(f"--git-dir={self.work / '.git'}", self.base, self.head, on_base=True)
        with self.assertRaises(GitError):
            check_remote_fixture(self.lab, SimpleNamespace(base=self.base, head="a" * 40), "green", on_base=True)

    def test_local_git_never_receives_provider_credentials(self):
        with patch("subprocess.Popen", wraps=subprocess.Popen) as processes:
            prepared = prepare_replay(self.lab, 6, self.root)
            self.assertTrue(publish_replay(self.lab, prepared))
        credentialed = [c.args[0] for c in processes.call_args_list if "GH_TOKEN" in c.kwargs.get("env", {})]
        self.assertEqual(len(credentialed), 2)
        for command, operation in zip(credentialed, ("fetch", "push")):
            self.assertIn(operation, command)
            self.assertIn("core.hooksPath=" + os.devnull, command)
            self.assertIn("--no-recurse-submodules" if operation == "fetch" else "--recurse-submodules=no", command)
            self.assertIn(str(prepared.directory), command)

    def test_unsafe_original_never_reaches_rebase(self):
        unsafe = self.commit("gate/unexpected.py", "ONE\n")
        self.git("push", self.bare, TOPIC)
        self.target.head = unsafe
        with patch.object(LocalGit, "rebase") as rebase, self.assertRaises(GitError):
            prepare_replay(self.lab, 6, self.root)
        rebase.assert_not_called()
        self.assertFalse(any("push" in cmd for cmd in self.calls))

    def test_candidate_is_checked_after_rebase_before_publication(self):
        self.git("switch", "main")
        unexpected = self.commit("gate/unexpected.py", "ONE\n")
        def candidate(local, head, base):
            self.git("--git-dir", local.path, "fetch", self.work.as_uri(), unexpected)
            return unexpected
        with patch.object(LocalGit, "rebase", candidate), self.assertRaises(GitError):
            prepare_replay(self.lab, 6, self.root)
        self.assertFalse(any("push" in cmd for cmd in self.calls))

    def test_incomplete_blob_and_shallow_local_history_fail_closed(self):
        shallow = self.root / "shallow"
        self.git("clone", "--depth=1", "-b", TOPIC, self.bare.as_uri(), shallow)
        directory = f"--git-dir={shallow / '.git'}"
        with self.assertRaises(GitError):
            verify_fixture(directory, self.head, self.head)
        oid = self.git("rev-parse", self.head + ":fixture.txt")
        (self.work / ".git/objects" / oid[:2] / oid[2:]).unlink()
        with self.assertRaises(GitError):
            verify_fixture(f"--git-dir={self.work / '.git'}", self.base, self.head)

    def test_missing_credential_cannot_fall_back_to_a_saved_login(self):
        with patch.dict(os.environ, {"GH_TOKEN": ""}), self.assertRaises(GitError):
            prepare_replay(self.lab, 6, self.root)
        self.assertEqual(self.calls, [])


if __name__ == "__main__":
    unittest.main()
