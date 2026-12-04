import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from land_local_git import GitError, LocalGit


class LocalGitTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.work = self.root / "work"
        self.bare = self.root / "bare.git"
        self.run_git("init", "--bare", "--template=", self.bare)
        self.run_git("init", "-b", "main", "--template=", self.work)
        self.base = self.commit("base", "initial")
        self.run_git("branch", "topic")
        self.target = self.commit("upstream", "upstream")
        self.run_git("switch", "topic")
        self.first = self.commit("feature", "first")
        self.head = self.commit("extra", "second")
        self.push()
        self.local = LocalGit(self.bare)

    def run_git(self, *args):
        result = subprocess.run(
            ["git", "-c", "user.name=Author", "-c", "user.email=author@example.org",
             "-c", f"core.hooksPath={os.devnull}", *args],
            cwd=self.work if self.work.exists() else self.root, check=True,
            env={"PATH": os.environ["PATH"], "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull},
            capture_output=True, text=True,
        )
        return result.stdout.strip()

    def commit(self, name, contents):
        (self.work / name).write_text(contents)
        self.run_git("add", "--", name)
        self.run_git("commit", "-m", contents)
        return self.run_git("rev-parse", "HEAD")

    def push(self):
        self.run_git("push", self.bare, "main", "topic")

    def test_replays_each_commit_onto_main_then_leases_the_source(self):
        self.assertEqual(self.local.rebase(self.head, self.base), self.head)
        candidate = self.local.rebase(self.head, self.target)
        self.assertEqual(self.local.tip("topic"), self.head)
        self.assertEqual(self.run_git("--git-dir", self.bare, "rev-parse", f"{candidate}~2"), self.target)
        self.assertEqual(self.run_git("--git-dir", self.bare, "log", "--reverse", "--format=%an %s",
                                      f"{self.target}..{candidate}"), "Author first\nAuthor second")
        for name, expected in (("upstream", "upstream"), ("feature", "first"), ("extra", "second")):
            self.assertEqual(self.run_git("--git-dir", self.bare, "show", f"{candidate}:{name}"), expected)
        self.local.publish("topic", self.head, candidate)
        self.assertEqual(self.local.tip("topic"), candidate)
        self.assertEqual(self.local.tip("main"), self.target)

    def test_racing_foreign_push_wins_the_lease(self):
        candidate = self.local.rebase(self.head, self.target)
        foreign = self.commit("new", "outside push")
        self.push()
        with self.assertRaises(GitError):
            self.local.publish("topic", self.head, candidate)
        self.assertEqual(self.local.tip("topic"), foreign)

    def test_main_option_names_zero_creation_and_symbolic_ref(self):
        for ref, before in (("main", self.target), ("-option", self.head), ("topic/../main", self.head),
                            ("missing", "0" * 40)):
            with self.subTest(ref=ref), self.assertRaises(GitError):
                self.local.publish(ref, before, self.head)
        self.run_git("--git-dir", self.bare, "symbolic-ref", "refs/heads/alias", "refs/heads/main")
        self.local.publish("alias", self.target, self.head)
        self.assertEqual(self.local.tip("main"), self.target)
        self.assertEqual(self.local.tip("alias"), self.head)
        with self.assertRaises(GitError):
            LocalGit(self.work / ".git")

    def test_conflict_and_already_applied_change_leave_refs_untouched(self):
        self.run_git("switch", "main")
        conflicting = self.commit("feature", "another change")
        self.push()
        with self.assertRaises(GitError):
            self.local.rebase(self.head, conflicting)
        duplicate = self.commit("feature", "first")
        self.push()
        with self.assertRaises(GitError):
            self.local.rebase(self.head, duplicate)
        self.assertEqual(self.local.tip("main"), duplicate)
        self.assertEqual(self.local.tip("topic"), self.head)

    def test_refuses_empty_or_merged_history_even_on_current_base(self):
        with self.assertRaises(GitError):
            self.local.rebase(self.target, self.target)
        self.run_git("commit", "--allow-empty", "-m", "empty")
        self.push()
        with self.assertRaises(GitError):
            self.local.rebase(self.local.tip("topic"), self.base)
        self.run_git("merge", "--no-ff", "main", "-m", "upstream merge")
        self.push()
        with self.assertRaises(GitError):
            self.local.rebase(self.local.tip("topic"), self.target)

    def test_ignores_configured_replay_drivers_and_reference_hooks(self):
        marker = self.root / "executed"
        self.commit(".gitattributes", "feature filter=sideeffect\n")
        self.push()
        self.run_git("--git-dir", self.bare, "config", "filter.sideeffect.smudge", f"touch {marker}")
        hook = self.bare / "hooks/reference-transaction"
        hook.parent.mkdir(exist_ok=True)
        hook.write_text(f"#!/bin/sh\ntouch {marker}\n")
        hook.chmod(0o755)
        head = self.local.tip("topic")
        candidate = self.local.rebase(head, self.target)
        self.local.publish("topic", head, candidate)
        self.assertFalse(marker.exists())


if __name__ == "__main__":
    unittest.main()
