import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from land_local_git import GitError, LocalGit, MissingCandidate, ReplayConflict, git_process


SLOT = "a" * 32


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

    def run_git(self, *args, input_text=None):
        result = subprocess.run(
            ["git", "-c", "user.name=Author", "-c", "user.email=author@example.org",
             "-c", f"core.hooksPath={os.devnull}", *args],
            cwd=self.work if self.work.exists() else self.root, check=True,
            env={"PATH": os.environ["PATH"], "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull},
            capture_output=True, text=True, input=input_text,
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
        self.local.publish("topic", self.head, candidate, self.target)
        self.assertEqual(self.local.tip("topic"), candidate)
        self.assertEqual(self.local.tip("main"), self.target)

    def test_racing_foreign_push_wins_the_lease(self):
        candidate = self.local.rebase(self.head, self.target)
        foreign = self.commit("new", "outside push")
        self.push()
        with self.assertRaises(GitError):
            self.local.publish("topic", self.head, candidate, self.target)
        self.assertEqual(self.local.tip("topic"), foreign)

    def test_main_option_names_and_zero_creation(self):
        for ref, before in (("main", self.target), ("-option", self.head), ("topic/../main", self.head),
                            ("missing", "0" * 40)):
            with self.subTest(ref=ref), self.assertRaises(GitError):
                self.local.publish(ref, before, self.head, self.target)
        with self.assertRaises(GitError):
            LocalGit(self.work / ".git")

    def test_aliased_source_or_main_is_refused_and_preserved(self):
        repo = ("--git-dir", self.bare)
        for target in ("main", "topic"):
            alias = "refs/heads/alias"
            self.run_git(*repo, "symbolic-ref", alias, f"refs/heads/{target}")
            with self.assertRaises(GitError):
                self.local.tip("alias")
            with self.assertRaises(GitError):
                self.local.publish("alias", self.local.tip(target), self.first, self.target)
            self.assertEqual(self.run_git(*repo, "symbolic-ref", alias), f"refs/heads/{target}")
            self.assertEqual(self.local.tip("topic"), self.head)
            self.assertEqual(self.local.tip("main"), self.target)
        self.run_git(*repo, "update-ref", "refs/heads/upstream", self.target)
        self.run_git(*repo, "symbolic-ref", "refs/heads/main", "refs/heads/upstream")
        with self.assertRaises(GitError):
            self.local.tip("main")
        with self.assertRaises(GitError):
            self.local.publish("topic", self.head, self.first, self.target)
        self.assertEqual(self.run_git(*repo, "symbolic-ref", "refs/heads/main"), "refs/heads/upstream")
        self.assertEqual(self.local.tip("topic"), self.head)
        self.assertEqual(self.local.tip("upstream"), self.target)

    def test_main_and_source_are_both_locked_while_validating_the_ref_types(self):
        read = self.local.tip
        attempted = []

        def race(ref):
            with self.assertRaises(subprocess.CalledProcessError) as refused:
                self.run_git("--git-dir", self.bare, "symbolic-ref", f"refs/heads/{ref}", "refs/heads/other")
            self.assertIn("cannot lock ref", refused.exception.stderr)
            attempted.append(ref)
            return read(ref)

        with patch.object(self.local, "tip", side_effect=race):
            self.local.publish("topic", self.head, self.first, self.target)
        self.assertCountEqual(attempted, ["main", "topic"])
        self.assertEqual(self.local.tip("main"), self.target)
        self.assertEqual(self.local.tip("topic"), self.first)

    def test_changed_main_refuses_source_update(self):
        candidate = self.local.rebase(self.head, self.target)
        self.run_git("--git-dir", self.bare, "update-ref", "refs/heads/main", self.first)
        with self.assertRaises(GitError):
            self.local.publish("topic", self.head, candidate, self.target)
        self.assertEqual(self.local.tip("main"), self.first)
        self.assertEqual(self.local.tip("topic"), self.head)

    def test_death_after_prepare_aborts_direct_and_symbolic_updates(self):
        repo = ("--git-dir", self.bare)
        self.run_git(*repo, "symbolic-ref", "refs/heads/alias", "refs/heads/main")
        for ref, before in (("topic", self.head), ("alias", self.target)):
            pid = os.fork()
            if pid == 0:
                try:
                    self.local.tip = lambda name: os._exit(75)
                    self.local.publish(ref, before, self.first, self.target)
                finally:
                    os._exit(1)
            _, status = os.waitpid(pid, 0)
            self.assertEqual(os.waitstatus_to_exitcode(status), 75)
            self.run_git(*repo, "-c", "core.filesRefLockTimeout=2000", "update-ref", "--stdin",
                         input_text=f"verify refs/heads/main {self.target}\n")
            self.assertEqual(self.local.tip("topic"), self.head)
            self.assertEqual(self.local.tip("main"), self.target)
            self.assertEqual(self.run_git(*repo, "symbolic-ref", "refs/heads/alias"), "refs/heads/main")

    def test_eof_after_update_before_prepare_does_not_publish(self):
        def interrupt(args, *positional, **options):
            process = git_process(args, *positional, **options)
            if "update-ref" in args:
                pipe = process.stdin
                write = pipe.write

                def deliver(commands):
                    if not commands.endswith("prepare\n"):
                        return write(commands)
                    write(commands.removesuffix("prepare\n"))
                    pipe.close()
                    process.stdin = None
                    process.wait(timeout=5)
                    raise BrokenPipeError

                pipe.write = deliver
            return process

        with patch("land_local_git.git_process", side_effect=interrupt), self.assertRaises(GitError):
            self.local.publish("topic", self.head, self.first, self.target)
        self.assertEqual(self.local.tip("topic"), self.head)
        self.assertEqual(self.local.tip("main"), self.target)

    def test_private_pin_survives_pruning_until_release(self):
        repo = ("--git-dir", self.bare)
        pin = f"refs/land/replay/{SLOT}"
        candidate = self.local.rebase(self.head, self.target)
        self.assertEqual(self.run_git(*repo, "for-each-ref", "refs/land"), "")
        self.local.pin(SLOT, candidate)
        self.local.pin(SLOT, candidate)
        self.run_git(*repo, "gc", "--prune=now")
        self.assertEqual(self.run_git(*repo, "rev-parse", pin), candidate)
        self.assertEqual(self.run_git(*repo, "cat-file", "-t", candidate), "commit")
        self.assertEqual(self.local.tip("topic"), self.head)
        with self.assertRaises(GitError):
            self.local.pin(SLOT, self.first)
        with self.assertRaises(GitError):
            self.local.pin("../../heads/main", candidate)
        with self.assertRaises(GitError):
            self.local.release("../../heads/main", self.target)
        self.assertEqual(self.run_git(*repo, "rev-parse", pin), candidate)
        self.local.release(SLOT, candidate)
        self.local.release(SLOT, candidate)
        self.assertEqual(self.run_git(*repo, "for-each-ref", "refs/land"), "")
        self.run_git(*repo, "gc", "--prune=now")
        with self.assertRaises(MissingCandidate):
            self.local.pin(SLOT, candidate)
        with self.assertRaises(GitError) as wrong_kind:
            self.local.pin(SLOT, self.run_git(*repo, "rev-parse", f"{self.head}^{{tree}}"))
        self.assertNotIsInstance(wrong_kind.exception, MissingCandidate)
        self.assertEqual(self.run_git(*repo, "for-each-ref", "refs/land"), "")

    def test_release_preserves_replaced_symbolic_and_other_journal_pins(self):
        repo = ("--git-dir", self.bare)
        pin = f"refs/land/replay/{SLOT}"
        other = "b" * 32
        self.local.pin(other, self.target)
        self.local.pin(SLOT, self.first)
        self.local.release(SLOT, self.target)
        self.assertEqual(self.run_git(*repo, "rev-parse", pin), self.first)
        for branch in ("main", "missing"):
            target = f"refs/heads/{branch}"
            self.run_git(*repo, "symbolic-ref", pin, target)
            self.local.release(SLOT, self.target)
            with self.assertRaises(GitError):
                self.local.pin(SLOT, self.target)
            self.assertEqual(self.run_git(*repo, "symbolic-ref", pin), target)
        self.assertEqual(self.run_git(*repo, "rev-parse", f"refs/land/replay/{other}"), self.target)
        self.assertEqual(self.local.tip("main"), self.target)

    def test_symbolic_swap_to_same_oid_between_read_and_delete_is_refused(self):
        repo = ("--git-dir", self.bare)
        pin = f"refs/land/replay/{SLOT}"
        self.local.pin(SLOT, self.target)
        read = self.local._direct_oid

        def swap(name):
            oid = read(name)
            if oid == self.target:
                self.run_git(*repo, "symbolic-ref", pin, "refs/heads/main")
            return oid

        with patch.object(self.local, "_direct_oid", side_effect=swap), self.assertRaises(GitError):
            self.local.release(SLOT, self.target)
        self.assertEqual(self.run_git(*repo, "symbolic-ref", pin), "refs/heads/main")
        self.assertEqual(self.local.tip("main"), self.target)

    def test_pin_creation_locks_the_slot_during_the_vacancy_check(self):
        pin = f"refs/land/replay/{SLOT}"
        attempted = []

        def contend(args, *positional, **options):
            if args[1:] == ("show-ref", "--exists", pin):
                with self.assertRaises(subprocess.CalledProcessError) as refused:
                    self.run_git("--git-dir", self.bare, "symbolic-ref", pin, "refs/heads/missing")
                self.assertIn("cannot lock ref", refused.exception.stderr)
                attempted.append(pin)
            return git_process(args, *positional, **options)

        with patch("land_local_git.git_process", side_effect=contend):
            self.local.pin(SLOT, self.first)
        self.assertEqual(attempted, [pin])
        self.assertEqual(self.run_git("--git-dir", self.bare, "rev-parse", pin), self.first)

    def test_an_inconclusive_vacancy_check_aborts_pin_creation(self):
        pin = f"refs/land/replay/{SLOT}"

        def unreadable(args, *positional, **options):
            if args[1:] == ("show-ref", "--exists", pin):
                args = (self.local.git_dir, "invalid-git-command")
            return git_process(args, *positional, **options)

        with patch("land_local_git.git_process", side_effect=unreadable), self.assertRaises(GitError):
            self.local.pin(SLOT, self.first)
        with self.assertRaises(subprocess.CalledProcessError) as missing:
            self.run_git("--git-dir", self.bare, "show-ref", "--exists", pin)
        self.assertEqual(missing.exception.returncode, 2)
        self.local.pin(SLOT, self.first)
        self.assertEqual(self.run_git("--git-dir", self.bare, "rev-parse", pin), self.first)

    def test_conflict_and_already_applied_change_leave_refs_untouched(self):
        self.run_git("switch", "main")
        conflicting = self.commit("feature", "another change")
        self.push()
        with self.assertRaises(ReplayConflict):
            self.local.rebase(self.head, conflicting)
        duplicate = self.commit("feature", "first")
        self.push()
        with self.assertRaises(GitError) as empty:
            self.local.rebase(self.head, duplicate)
        self.assertNotIsInstance(empty.exception, ReplayConflict)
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
        self.local.publish("topic", head, candidate, self.target)
        self.assertFalse(marker.exists())


if __name__ == "__main__":
    unittest.main()
