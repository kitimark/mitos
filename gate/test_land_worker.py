import fcntl
import os
import subprocess
import sys
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from land_local_git import LocalGit
from land_worker import Checks, Comment, Pull, Receipt, Snapshot, activate, reconcile


REPO = 1448527965
OWNER = 31288625
OLD_COMMANDS_804 = (7411792440, 7416833021)


def git(directory, *args):
    return subprocess.run(
        ["git", "-c", f"core.hooksPath={os.devnull}", "-C", str(directory), *args],
        env={"PATH": os.environ["PATH"], "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull,
             "GIT_ALLOW_PROTOCOL": "file"}, text=True, check=True, capture_output=True,
    ).stdout.strip()


def make_repository(root):
    work = root / "checkout"
    work.mkdir()
    git(work, "init", "-q", "-b", "main")
    git(work, "config", "user.name", "Land fixture")
    git(work, "config", "user.email", "land@example.invalid")

    def commit(filename):
        (work / filename).write_text(filename)
        git(work, "add", "--", filename)
        git(work, "commit", "-qm", filename)
        return git(work, "rev-parse", "HEAD")

    ancestor = commit("initial")
    main = commit("upstream")
    for ref, parent, path in (("one", main, "one.txt"), ("two", main, "two.txt"),
                              ("spec/653-derivations-key-injon", ancestor, "statements.lock")):
        git(work, "checkout", "-qb", ref, parent)
        commit(path)
    bare = root / "fixture.git"
    git(root, "clone", "--bare", "--quiet", str(work), str(bare))
    return LocalGit(bare)


class Authority:
    def __init__(self, local):
        self.git = local
        self.repo = REPO
        self.owner = OWNER
        self.revision = 0
        self.through = 0
        self.complete = True
        self.main = local.tip("main")
        self.comments = []
        self.pulls = {n: Pull(n, REPO, ref, local.tip(ref), 1, 1,
                              target="main", open=True, draft=False, stacked=False) for n, ref in
                      ((2, "two"), (804, "spec/653-derivations-key-injon"), (1, "one"))}
        self.publish_calls = []
        self.submit_calls = []
        self.applied = []
        self.unknown = set()
        self.fenced = set()
        self.before_publish = None
        self.before_submit = None
        self.drop_publish_response = False
        self.drop_submit_response = False
        self.uncertain_submit = False

    def snapshot(self):
        return Snapshot(self.repo, self.owner, self.revision, self.through, self.main,
                        tuple(reversed(self.comments)), tuple(self.pulls.values()), self.complete)

    def comment(self, n, body="/land", *, ident=None, **changes):
        p = self.pulls[n]
        ident = self.through + 1 if ident is None else ident
        c = Comment(ident, n, body, OWNER, True, p.ref, p.head, p.generation, p.lifecycle)
        self.comments.append(replace(c, **changes))
        self.through = max(self.through, ident)
        self.revision += 1
        return ident

    def change(self, n, **fields):
        pull = self.pulls[n]
        for field in ("source_repo", "ref", "target", "open", "draft", "stacked"):
            if field in fields and fields[field] != getattr(pull, field):
                fields["lifecycle"] = pull.lifecycle + 1
                break
        self.pulls[n] = replace(pull, **fields)
        self.revision += 1

    def check(self, n, **fields):
        head = self.pulls[n].head
        self.change(n, checks=replace(Checks(n, self.main, head, head, True), **fields))

    def publish(self, snapshot, replay, local):
        self.publish_calls.append(replay)
        if self.before_publish:
            self.before_publish()
        if self.snapshot() != snapshot:
            return False
        p = self.pulls[replay.pr]
        if (p.ref, p.head, p.generation, self.main) != (replay.ref, replay.before,
                                                       replay.generation, replay.base):
            return False
        local.publish(replay.ref, replay.before, replay.candidate)
        self.change(p.pr, head=replay.candidate, generation=p.generation + 1, replay_id=replay.id)
        if self.drop_publish_response:
            self.drop_publish_response = False
            raise TimeoutError
        return True

    def rebase_merge(self, snapshot, offer):
        self.submit_calls.append(offer)
        if offer in self.applied or offer in self.fenced or offer in self.unknown:
            return self.receipt(offer)
        if self.before_submit:
            self.before_submit()
        if self.snapshot() != snapshot:
            return self.receipt(offer)
        p = self.pulls[offer.pr]
        if (p.open, p.target, p.ref, self.main, p.head) != (True, "main", offer.ref, offer.base,
                                                          offer.candidate):
            return self.receipt(offer)
        if (p.checks is None or p.checks.passed is not True
                or p.checks != Checks(p.pr, offer.base, offer.candidate, offer.candidate, True)
                or self.git.tip(p.ref) != offer.candidate or self.git.tip("main") != offer.base):
            return self.receipt(offer)
        if self.uncertain_submit:
            self.unknown.add(offer)
            raise TimeoutError
        self.applied.append(offer)
        self.change(p.pr, open=False)
        if self.drop_submit_response:
            self.drop_submit_response = False
            raise TimeoutError
        return Receipt(offer, True)

    def receipt(self, offer):
        if offer in self.unknown:
            return None
        if offer in self.applied:
            return Receipt(offer, True)
        self.fenced.add(offer)
        return Receipt(offer, False)


class LandWorker(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.local = make_repository(self.root)
        self.source = Authority(self.local)
        self.journal = self.root / "land.db"

    def activate(self):
        activate(self.journal, self.source)

    def wake(self):
        return reconcile(self.journal, self.source, self.local)

    def test_cutover_excludes_both_804_commands_until_a_fresh_one(self):
        source = self.source
        for comment_id in OLD_COMMANDS_804:
            source.comment(804, ident=comment_id)
        source.check(804)
        self.activate()
        for _ in range(2):
            self.wake()
        self.assertEqual(source.publish_calls, [])
        self.assertEqual(source.submit_calls, [])
        fresh = source.comment(804)
        source.comment(1)
        source.check(1)
        original = source.pulls[804]
        self.wake()
        self.assertEqual([r.command for r in source.publish_calls], [fresh])
        candidate = self.local.tip(original.ref)
        self.assertNotEqual(candidate, original.head)
        self.assertEqual(self.local.tip("main"), source.main)
        self.wake()
        self.assertEqual(source.submit_calls, [])
        source.check(804)
        self.wake()
        self.assertEqual([(o.pr, o.command, o.base, o.candidate) for o in source.applied],
                         [(804, fresh, source.main, candidate)])

    def test_activation_and_each_wake_require_complete_bound_authority(self):
        source = self.source
        with self.assertRaises(ValueError):
            self.wake()
        source.complete = False
        with self.assertRaises(ValueError):
            self.activate()
        source.complete = True
        self.activate()
        with self.assertRaises(ValueError):
            self.activate()
        source.comment(1)
        source.check(1)
        for field, wrong in (("complete", False), ("repo", REPO + 1), ("owner", OWNER + 1),
                             ("through", 0)):
            with self.subTest(field=field):
                original = getattr(source, field)
                setattr(source, field, wrong)
                self.wake()
                setattr(source, field, original)
                self.assertEqual(source.submit_calls, [])
        view = source.snapshot()
        for field in ("comments", "pulls"):
            items = getattr(view, field)
            duplicate = replace(view, **{field: items + (items[0],)})
            with self.subTest(field=field), patch.object(source, "snapshot", return_value=duplicate):
                self.wake()
                self.assertEqual(source.publish_calls, [])
                self.assertEqual(source.submit_calls, [])
        self.wake()
        self.assertEqual([o.pr for o in source.applied], [1])

    def test_missing_attribution_on_a_possible_hold_waits_for_complete_evidence(self):
        source = self.source
        self.activate()
        source.comment(1)
        source.check(1)
        source.comment(1, "/hold", native=None)
        self.wake()
        self.assertEqual(source.submit_calls, [])

    def test_creation_evidence_must_identify_current_source_and_lifecycle(self):
        source = self.source
        self.activate()
        for wrong in ({"generation": None}, {"lifecycle": None}, {"generation": 0},
                      {"lifecycle": 0}, {"head": source.pulls[2].head},
                      {"ref": "two"}):
            source.comment(1, **wrong)
        source.check(1)
        self.wake()
        self.assertEqual(source.submit_calls, [])
        fresh = source.comment(1)
        self.wake()
        self.assertEqual([o.command for o in source.applied], [fresh])

    def test_missed_and_duplicate_wakes_choose_first_native_command_in_id_order(self):
        source = self.source
        self.activate()
        source.comment(2, "/land ")
        source.comment(2, actor=OWNER + 1)
        source.comment(2, native=False)
        first = source.comment(1)
        source.comment(2)
        source.comment(1)
        source.comment(1, "/hold", native=False)
        source.check(2)
        self.wake()
        self.wake()
        self.assertEqual(source.submit_calls, [])
        source.check(1)
        self.wake()
        self.assertEqual([(o.pr, o.command) for o in source.applied], [(1, first)])

    def test_hold_and_reentry_move_behind_peer(self):
        source = self.source
        self.activate()
        source.comment(1)
        self.wake()
        peer = source.comment(2)
        source.comment(1, "/hold")
        source.comment(1)
        source.check(1)
        source.check(2)
        self.wake()
        self.assertEqual([(o.pr, o.command) for o in source.applied], [(2, peer)])

    def test_only_current_required_checks_on_actual_candidate_allow_submission(self):
        source = self.source
        self.activate()
        source.comment(1)
        wrong = source.pulls[2].head
        for changes in ({"pr": 2}, {"head": wrong}, {"checkout": wrong}, {"base": wrong},
                        {"passed": False}, {"passed": 1}):
            with self.subTest(changes=changes):
                source.check(1, **changes)
                self.wake()
                self.assertEqual(source.submit_calls, [])
        source.check(1)
        self.wake()
        self.assertEqual(len(source.applied), 1)

    def test_observation_must_agree_with_both_local_refs_before_merge(self):
        source = self.source
        self.activate()
        source.comment(1)
        actual_main = source.main
        source.main = source.pulls[2].head
        source.check(1)
        self.wake()
        self.assertEqual(source.publish_calls, [])
        self.assertEqual(source.submit_calls, [])
        source.main = actual_main
        source.check(1)
        p = source.pulls[1]
        self.local.publish(p.ref, p.head, source.pulls[2].head)
        self.wake()
        self.assertEqual(source.publish_calls, [])
        self.assertEqual(source.submit_calls, [])

    def test_foreign_push_away_and_back_needs_new_enrollment(self):
        source = self.source
        self.activate()
        source.comment(1)
        self.wake()
        initial = source.pulls[1]
        for sha in (source.pulls[2].head, initial.head):
            p = source.pulls[1]
            self.local.publish(p.ref, p.head, sha)
            source.change(1, head=sha, generation=p.generation + 1, replay_id=None)
        source.check(1)
        self.wake()
        self.assertEqual(source.submit_calls, [])
        fresh = source.comment(1)
        self.wake()
        self.assertEqual([o.command for o in source.applied], [fresh])

    def test_lifecycle_round_trips_need_a_fresh_command_even_on_the_same_head(self):
        source = self.source
        self.activate()
        initial = source.pulls[1]
        for field, temporary in (("target", "release"), ("open", False), ("draft", True),
                                 ("stacked", True), ("source_repo", REPO + 1), ("ref", "two")):
            with self.subTest(field=field):
                source.change(1, checks=None)
                source.comment(1)
                self.wake()
                source.change(1, **{field: temporary})
                source.change(1, **{field: getattr(initial, field)})
                source.check(1)
                self.wake()
                self.assertEqual(source.submit_calls, [])
        fresh = source.comment(1)
        self.wake()
        self.assertEqual([o.command for o in source.applied], [fresh])

    def test_hold_during_replay_prevents_branch_update(self):
        source = self.source
        self.activate()
        source.comment(804)
        source.before_publish = lambda: source.comment(804, "/hold")
        original = source.pulls[804]
        self.wake()
        self.wake()
        self.assertEqual(len(source.publish_calls), 1)
        self.assertEqual(self.local.tip(original.ref), original.head)
        self.assertEqual(source.submit_calls, [])

    def test_retarget_holds_main_changes_and_ci_replacement_in_flight(self):
        for field in ("target", "hold", "main", "checkout"):
            with self.subTest(field=field):
                self.journal = self.root / (field + ".db")
                source = self.source = Authority(self.local)
                self.activate()
                source.comment(1)
                source.check(1)

                def changed():
                    if field == "hold":
                        source.comment(1, "/hold")
                    elif field == "target":
                        source.change(1, target="release")
                    elif field == "checkout":
                        source.check(1, checkout=source.pulls[2].head)
                    else:
                        source.main = source.pulls[2].head
                        source.revision += 1

                source.before_submit = changed
                self.wake()
                self.assertEqual(len(source.submit_calls), 1)
                self.assertEqual(source.applied, [])
                self.assertEqual(source.submit_calls[0].candidate, source.pulls[1].head)
                self.assertIn(source.submit_calls[0], source.fenced)

    def test_out_of_scope_pr_never_publishes_or_submits(self):
        for field, value in (("target", "release"), ("open", False), ("draft", True),
                             ("stacked", True), ("source_repo", REPO + 1)):
            with self.subTest(field=field):
                self.journal = self.root / (field + ".db")
                source = self.source = Authority(self.local)
                self.activate()
                source.change(1, **{field: value})
                source.comment(1)
                source.check(1)
                self.wake()
                self.assertEqual(source.publish_calls, [])
                self.assertEqual(source.submit_calls, [])

    def test_lost_leased_update_and_merge_responses_recover_without_duplicate_effects(self):
        source = self.source
        self.activate()
        enrolled = source.comment(804)
        source.drop_publish_response = True
        self.wake()
        candidate = self.local.tip(source.pulls[804].ref)
        self.wake()
        self.assertEqual(len(source.publish_calls), 1)
        self.assertEqual(source.submit_calls, [])
        source.check(804)
        source.drop_submit_response = True
        self.wake()
        source.comment(804, "/hold")
        self.wake()
        self.wake()
        self.assertEqual(source.submit_calls, source.applied)
        self.assertEqual([(o.command, o.candidate) for o in source.applied], [(enrolled, candidate)])

    def test_equal_candidate_without_the_workers_replay_receipt_invalidates_enrollment(self):
        source = self.source
        self.activate()
        source.comment(804)
        source.drop_publish_response = True
        self.wake()
        applied = source.pulls[804]
        for fields in ({"replay_id": None}, {"replay_id": applied.replay_id,
                                             "generation": applied.generation + 1}):
            source.change(804, **fields)
            source.check(804)
            self.wake()
            self.assertEqual(source.submit_calls, [])
        fresh = source.comment(804)
        self.wake()
        self.assertEqual([o.command for o in source.applied], [fresh])

    def test_prepared_replay_is_rebuilt_when_main_advances_before_publication(self):
        source = self.source
        self.activate()
        source.comment(804)
        with patch.object(source, "publish", side_effect=TimeoutError) as interrupted:
            self.wake()
        old_replay = interrupted.call_args.args[1]
        new_main = source.pulls[2].head
        git(self.local.path, "update-ref", "refs/heads/main", new_main, source.main)
        source.main = new_main
        source.revision += 1
        self.wake()
        replay, = source.publish_calls
        self.assertEqual(replay.base, new_main)
        self.assertNotEqual(replay.candidate, old_replay.candidate)
        self.assertEqual(git(self.local.path, "rev-parse", f"refs/heads/{replay.ref}^"), new_main)

    def test_concurrent_wake_cannot_take_the_journal_lock_during_submission(self):
        source = self.source
        self.activate()
        source.comment(1)
        source.check(1)
        with self.journal.open("rb") as contender:
            def probe():
                with self.assertRaises(BlockingIOError):
                    fcntl.flock(contender, fcntl.LOCK_EX | fcntl.LOCK_NB)

            source.before_submit = probe
            self.wake()
            self.assertEqual([o.pr for o in source.applied], [1])
            fcntl.flock(contender, fcntl.LOCK_EX | fcntl.LOCK_NB)

    def test_definitive_negative_receipt_fences_a_delayed_request_before_retry(self):
        source = self.source
        self.activate()
        source.comment(1)
        source.check(1)
        old_view = source.snapshot()
        source.uncertain_submit = True
        self.wake()
        delayed, = source.submit_calls
        source.uncertain_submit = False
        source.unknown.clear()
        self.wake()
        self.assertEqual(source.rebase_merge(old_view, delayed), Receipt(delayed, False))
        self.assertEqual(source.applied, [])
        self.wake()
        retried, = source.applied
        self.assertNotEqual(retried.id, delayed.id)
        self.assertEqual(replace(retried, id=delayed.id), delayed)

    def test_uncertain_operation_blocks_peer_even_after_hold_and_close(self):
        source = self.source
        self.activate()
        source.comment(1)
        source.comment(2)
        source.check(1)
        source.check(2)
        source.uncertain_submit = True
        self.wake()
        source.comment(1, "/hold")
        source.change(1, open=False)
        for _ in range(2):
            self.wake()
        self.assertEqual([o.pr for o in source.submit_calls], [1])
        self.assertEqual(source.applied, [])
        offer, = source.submit_calls
        for wrong in (True, Receipt(offer, 1), Receipt(replace(offer, command=offer.command + 1), True)):
            with patch.object(source, "receipt", return_value=wrong):
                self.assertEqual(self.wake(), "uncertain")
                self.assertEqual(source.submit_calls, [offer])
        source.unknown.clear()
        source.uncertain_submit = False
        self.wake()
        self.wake()
        self.assertEqual([o.pr for o in source.applied], [2])


if __name__ == "__main__":
    unittest.main()
