import fcntl
import json
import os
import sqlite3
import subprocess
import sys
import tempfile
import unittest
from contextlib import closing
from dataclasses import replace
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from land_local_git import GitError, LocalGit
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


def prune_unreachable(repo):
    git(repo, "reflog", "expire", "--expire=now", "--expire-unreachable=now", "--all")
    git(repo, "gc", "--prune=now")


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
        self.fenced_replays = set()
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
        self.change(n, checks=replace(Checks(n, self.main, head, head, "success"), **fields))

    def fence_replay(self, snapshot, replay):
        p = self.pulls.get(replay.pr)
        if self.snapshot() != snapshot:
            return False
        if p and (p.replay_id, p.ref, p.head, p.generation) == (
                replay.id, replay.ref, replay.candidate, replay.generation + 1):
            return False
        self.fenced_replays.add(replay.id)
        return True

    def publish(self, snapshot, replay, local):
        self.publish_calls.append(replay)
        if self.before_publish:
            self.before_publish()
        if replay.id in self.fenced_replays or self.snapshot() != snapshot:
            return False
        p = self.pulls[replay.pr]
        if (p.ref, p.head, p.generation, self.main) != (replay.ref, replay.before,
                                                       replay.generation, replay.base):
            return False
        local.publish(replay.ref, replay.before, replay.candidate, replay.base)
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
        if (p.checks != Checks(p.pr, offer.base, offer.candidate, offer.candidate, "success")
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

    def seed_journal(self, facts):
        with closing(sqlite3.connect(self.journal)) as db, db:
            db.execute("CREATE TABLE facts (name TEXT PRIMARY KEY, value TEXT NOT NULL)")
            db.executemany("INSERT INTO facts VALUES (?, ?)",
                           [(name, json.dumps(value)) for name, value in facts.items()])

    def prepare_with_lost_response(self):
        with patch.object(self.source, "publish", side_effect=TimeoutError) as interrupted:
            self.wake()
        return interrupted.call_args.args[1]

    def restart_prepared_follower(self):
        source = self.source
        with patch.object(source, "publish", side_effect=SystemExit) as crashed:
            with self.assertRaises(SystemExit):
                self.wake()
        prepared = crashed.call_args.args[1]
        self.local = source.git = LocalGit(self.local.path)
        with patch.object(source, "fence_replay", return_value=None) as fence:
            self.wake()
        fence.assert_not_called()
        self.assertEqual(source.publish_calls, [prepared])
        return prepared

    def replay_pins(self):
        rows = git(self.local.path, "for-each-ref", "--format=%(refname) %(objectname)", "refs/land/replay/")
        return dict(row.split() for row in rows.splitlines())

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
        with patch.object(source, "main", "0" * 40), self.assertRaises(ValueError):
            self.activate()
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

    def test_missing_identity_on_a_possible_hold_waits_for_complete_evidence(self):
        source = self.source
        self.activate()
        source.comment(1)
        source.check(1)
        source.comment(1, "/hold")
        view = source.snapshot()
        hold, land = view.comments
        for missing in ({"native": None}, {"pr": None}, {"pr": True}, {"pr": "1"}, {"pr": 0}):
            incomplete = replace(view, comments=(replace(hold, **missing), land))
            with self.subTest(missing=missing), patch.object(source, "snapshot", return_value=incomplete):
                self.assertEqual(self.wake(), "wait")
                self.assertEqual(source.publish_calls, [])
                self.assertEqual(source.submit_calls, [])

    def test_unreadable_comments_wait_only_if_they_can_be_fresh_native_owner_commands(self):
        source = self.source
        source.comment(2, None, actor=None, native=None)
        source.comment(1, "/hold", actor=None, native=None)
        self.activate()
        enrollment = source.comment(1)
        source.check(1)
        source.comment(1, None, actor=OWNER + 1, native=None)
        source.comment(1, None, actor=None, native=False)
        source.comment(1, "/hold", actor=OWNER + 1, native=None)
        source.comment(1, "/hold", actor=None, native=False)
        source.comment(1, "ordinary conversation", actor=None, native=None)
        view = source.snapshot()
        last, *earlier = view.comments
        for body, actor, native in ((None, OWNER, True), (None, None, True),
                                    (None, OWNER, None), (7, None, None), ("/hold", None, True)):
            possible = replace(last, body=body, actor=actor, native=native)
            unread = replace(view, comments=(possible, *earlier))
            with self.subTest(body=body, actor=actor, native=native), patch.object(source, "snapshot", return_value=unread):
                self.assertEqual(self.wake(), "wait")
                self.assertEqual(source.publish_calls, [])
                self.assertEqual(source.submit_calls, [])
        self.wake()
        self.assertEqual([o.command for o in source.applied], [enrollment])

    def test_malformed_earlier_pull_waits_even_with_a_ready_follower(self):
        source = self.source
        self.activate()
        for n in (1, 2):
            source.comment(n)
            source.check(n)
        view = source.snapshot()
        for field, values in (("pr", (True, None)), ("source_repo", (None,)),
                              ("ref", (None, "", 1)), ("target", (None, "", 1)),
                              ("head", (None, "", 1, "bad", "0" * 40)), ("open", (None,)), ("draft", (None,)),
                              ("stacked", (None,)), ("generation", (None,)), ("lifecycle", (None,))):
            for value in values:
                bad = replace(source.pulls[1], **{field: value})
                incomplete = replace(view, pulls=(bad, source.pulls[2]))
                with self.subTest(field=field, value=value), patch.object(source, "snapshot", return_value=incomplete):
                    self.assertEqual(self.wake(), "wait")
                    self.assertEqual(source.publish_calls, [])
                    self.assertEqual(source.submit_calls, [])
        self.wake()
        self.assertEqual([o.pr for o in source.applied], [1])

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
        for changes in ({"pr": 2}, {"pr": True}, {"head": wrong}, {"checkout": wrong}, {"base": wrong},
                        {"result": "failure"}, {"result": 1}):
            with self.subTest(changes=changes):
                source.check(1, **changes)
                self.wake()
                self.assertEqual(source.submit_calls, [])
        source.check(1)
        self.wake()
        self.assertEqual(len(source.applied), 1)

    def test_only_an_exact_terminal_failure_releases_a_ready_follower(self):
        source = self.source
        self.activate()
        source.comment(1)
        follower = source.comment(2)
        source.check(2)
        wrong = source.pulls[2].head
        for fields in ({"result": "pending"}, {"result": None}, {"result": "error"},
                       {"result": False}, {"result": "failure", "checkout": wrong},
                       {"result": "failure", "head": wrong}, {"result": "failure", "pr": 2},
                       {"result": "failure", "base": wrong}):
            with self.subTest(fields=fields):
                source.check(1, **fields)
                self.wake()
                self.assertEqual(source.publish_calls, [])
                self.assertEqual(source.submit_calls, [])
        source.check(1, result="failure")
        self.wake()
        self.assertEqual([(o.pr, o.command) for o in source.applied], [(2, follower)])

    def test_only_a_confirmed_git_conflict_releases_a_ready_follower(self):
        source = self.source
        work = self.root / "checkout"
        git(work, "checkout", "-qB", "one", "main^")
        (work / "upstream").write_text("conflicting addition")
        git(work, "add", "upstream")
        git(work, "commit", "-qm", "conflicting addition")
        git(self.local.path, "fetch", str(work), "+refs/heads/one:refs/heads/one")
        source.change(1, head=self.local.tip("one"), generation=2)
        self.activate()
        source.comment(1)
        follower = source.comment(804)
        source.check(804)
        rebase = self.local.rebase

        def unreadable_front(head, *args):
            if head == source.pulls[1].head:
                raise GitError("could not read object")
            return rebase(head, *args)

        with patch.object(self.local, "rebase", side_effect=unreadable_front):
            self.wake()
            self.assertEqual(source.publish_calls, [])
            self.assertEqual(source.submit_calls, [])
        replay = self.restart_prepared_follower()
        source.check(804)
        self.wake()
        self.assertEqual([(o.command, o.candidate) for o in source.applied], [(follower, replay.candidate)])

    def test_recovered_earlier_request_preserves_followers_own_replay(self):
        source = self.source
        self.activate()
        earlier = source.comment(1)
        follower = source.comment(804)
        source.check(1, result="failure")
        replay = self.restart_prepared_follower()
        self.assertEqual(replay.command, follower)
        source.check(1)
        source.check(804)
        self.wake()
        self.wake()
        self.assertEqual([(o.command, o.candidate) for o in source.applied],
                         [(earlier, source.pulls[1].head), (follower, replay.candidate)])
        self.assertEqual(source.publish_calls, [replay])

    def test_earlier_recovery_or_follower_change_invalidates_inflight_submission(self):
        for change in ("earlier recovers", "follower moves"):
            with self.subTest(change=change):
                self.journal = self.root / (change + ".db")
                source = self.source = Authority(self.local)
                self.activate()
                source.comment(1)
                follower = source.comment(2)
                source.check(1, result="failure")
                source.check(2)
                if change == "earlier recovers":
                    source.before_submit = lambda: source.check(1, result="pending")
                else:
                    def push():
                        p = source.pulls[2]
                        head = source.pulls[1].head
                        self.local.publish(p.ref, p.head, head, source.main)
                        source.change(2, head=head, generation=p.generation + 1)

                    source.before_submit = push
                self.wake()
                source.before_submit = None
                self.wake()
                self.assertEqual([o.command for o in source.submit_calls], [follower])
                self.assertEqual(source.applied, [])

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
        self.local.publish(p.ref, p.head, source.pulls[2].head, source.main)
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
            self.local.publish(p.ref, p.head, sha, source.main)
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
        old_replay = self.prepare_with_lost_response()
        new_main = source.pulls[2].head
        git(self.local.path, "update-ref", "refs/heads/main", new_main, source.main)
        source.main = new_main
        source.revision += 1
        self.wake()
        replay, = source.publish_calls
        self.assertEqual(replay.base, new_main)
        self.assertNotEqual(replay.candidate, old_replay.candidate)
        self.assertEqual(git(self.local.path, "rev-parse", f"refs/heads/{replay.ref}^"), new_main)

    def test_replay_intent_survives_a_crash_and_real_git_pruning(self):
        source = self.source
        self.activate()
        enrollment = source.comment(804)
        with patch.object(source, "publish", side_effect=SystemExit) as interrupted:
            with self.assertRaises(SystemExit):
                self.wake()
        prepared = interrupted.call_args.args[1]
        bare = self.local.path
        prune_unreachable(bare)
        git(bare, "cat-file", "-e", f"{prepared.candidate}^{{commit}}")
        self.local = source.git = LocalGit(bare)
        self.wake()
        self.assertEqual(source.publish_calls, [prepared])
        self.assertEqual(self.local.tip(prepared.ref), prepared.candidate)
        source.check(804)
        self.wake()
        self.assertEqual([(o.command, o.candidate) for o in source.applied],
                         [(enrollment, prepared.candidate)])

    def test_legacy_journal_keeps_cutoff_and_recovers_original_pending_replay(self):
        self.recover_legacy_replay(slot=None)

    def test_legacy_pending_replay_removes_its_original_slot_on_confirmation(self):
        self.recover_legacy_replay(slot="d" * 32)

    def recover_legacy_replay(self, slot):
        source = self.source
        cutoff = source.comment(1)
        source.check(1)
        command = source.comment(804)
        p = source.pulls[804]
        candidate = self.local.rebase(p.head, source.main)
        self.local.publish(p.ref, p.head, candidate, source.main)
        operation = "b" * 32
        source.change(p.pr, head=candidate, generation=p.generation + 1, replay_id=operation)
        source.check(p.pr)
        facts = {
            "activation": {"repo": REPO, "owner": OWNER, "through": cutoff},
            "accepted": {"command": command, "pr": p.pr, "ref": p.ref, "head": p.head,
                         "generation": p.generation, "lifecycle": p.lifecycle},
            "replay": {"id": operation, "pr": p.pr, "command": command, "ref": p.ref,
                       "before": p.head, "generation": p.generation, "base": source.main,
                       "candidate": candidate},
        }
        if slot:
            self.local.pin(slot, candidate)
            facts["activation"]["slot"] = slot
            facts["accepted:804"] = facts.pop("accepted")
        self.seed_journal(facts)
        self.wake()
        self.wake()
        self.assertEqual(self.replay_pins(), {})
        self.assertEqual(source.publish_calls, [])
        self.assertEqual([(o.pr, o.command, o.candidate) for o in source.applied],
                         [(804, command, candidate)])

    def test_accepted_only_legacy_journal_releases_exact_old_pin_and_keeps_enrollment(self):
        source = self.source
        cutoff = source.comment(1)
        source.check(1)
        command = source.comment(804)
        p = source.pulls[804]
        slot = "c" * 32
        candidate = self.local.rebase(p.head, source.main)
        self.local.pin(slot, candidate)
        self.local.publish(p.ref, p.head, candidate, source.main)
        source.change(p.pr, head=candidate, generation=p.generation + 1, replay_id="b" * 32)
        source.check(p.pr)
        self.seed_journal({
            "activation": {"repo": REPO, "owner": OWNER, "through": cutoff, "slot": slot},
            "accepted:804": {"command": command, "pr": p.pr, "ref": p.ref, "head": candidate,
                             "generation": p.generation + 1, "lifecycle": p.lifecycle},
        })
        self.wake()
        self.wake()
        self.assertEqual(self.replay_pins(), {})
        self.assertEqual(source.publish_calls, [])
        self.assertEqual([(o.command, o.candidate) for o in source.applied], [(command, candidate)])

    def test_legacy_idle_slot_with_unknown_pin_is_preserved_during_fresh_replay(self):
        source = self.source
        slot = "e" * 32
        old_ref = f"refs/land/replay/{slot}"
        unknown = source.pulls[2].head
        self.local.pin(slot, unknown)
        self.seed_journal({"activation": {"repo": REPO, "owner": OWNER, "through": 0, "slot": slot}})
        command = source.comment(804)
        self.wake()
        replay, = source.publish_calls
        pins = self.replay_pins()
        self.assertEqual(pins.pop(old_ref), unknown)
        self.assertEqual(list(pins.values()), [replay.candidate])
        source.check(804)
        self.wake()
        self.assertEqual(self.replay_pins(), {old_ref: unknown})
        self.assertEqual([o.command for o in source.applied], [command])

    def test_hold_after_first_pin_crash_cleans_up_without_fencing(self):
        source = self.source
        self.activate()
        source.comment(804)
        pin = self.local.pin

        def crash_after_pin(slot, candidate):
            pin(slot, candidate)
            raise SystemExit

        with patch.object(self.local, "pin", side_effect=crash_after_pin):
            with self.assertRaises(SystemExit):
                self.wake()
        self.assertEqual(len(self.replay_pins()), 1)
        source.comment(804, "/hold")
        self.local = source.git = LocalGit(self.local.path)
        with patch.object(source, "fence_replay", return_value=None) as fence:
            self.wake()
        fence.assert_not_called()
        self.assertEqual(self.replay_pins(), {})
        self.assertEqual(source.publish_calls, [])
        self.assertEqual(source.submit_calls, [])

    def test_crash_on_either_side_of_first_pin_requires_no_publication_fence(self):
        source = self.source
        self.activate()
        command = source.comment(804)
        with patch.object(source, "fence_replay", return_value=None) as fence:
            for write_pin in (False, True):
                with self.subTest(write_pin=write_pin):
                    pin = self.local.pin

                    def crash(slot, candidate):
                        if write_pin:
                            pin(slot, candidate)
                        raise SystemExit

                    with patch.object(self.local, "pin", side_effect=crash):
                        with self.assertRaises(SystemExit):
                            self.wake()
                    self.assertEqual(source.publish_calls, [])
                    bare = self.local.path
                    prune_unreachable(bare)
                    self.local = source.git = LocalGit(bare)
            self.wake()
        fence.assert_not_called()
        replay, = source.publish_calls
        self.assertEqual(replay.command, command)
        source.check(804)
        self.wake()
        self.assertEqual([o.candidate for o in source.applied], [replay.candidate])
        self.assertEqual(self.replay_pins(), {})

    def test_crash_after_fence_cannot_revive_the_old_publication_id(self):
        source = self.source
        self.activate()
        source.comment(1)
        source.check(1, result="failure")
        follower = source.comment(804)
        old = self.prepare_with_lost_response()
        source.check(1)
        fence = source.fence_replay

        def crash_after_fence(snapshot, replay):
            self.assertTrue(fence(snapshot, replay))
            raise SystemExit

        with patch.object(source, "fence_replay", side_effect=crash_after_fence):
            with self.assertRaises(SystemExit):
                self.wake()
        self.assertIn(old.id, source.fenced_replays)
        self.local = source.git = LocalGit(self.local.path)
        source.check(1, result="failure")
        with patch.object(source, "fence_replay", return_value=None):
            self.wake()
            self.assertEqual(source.publish_calls, [])
            self.assertIn(old.candidate, self.replay_pins().values())
        self.wake()
        self.wake()
        new, = source.publish_calls
        self.assertNotEqual(new.id, old.id)
        self.assertEqual(new.command, follower)
        source.check(804)
        self.wake()
        self.assertEqual([o.candidate for o in source.applied], [new.candidate])

    def test_withdrawn_follower_releases_its_pin_while_earlier_ci_is_pending(self):
        source = self.source
        self.activate()
        source.comment(1)
        source.check(1, result="failure")
        source.comment(804)
        replay = self.prepare_with_lost_response()
        self.assertIn(replay.candidate, self.replay_pins().values())
        source.comment(804, "/hold")
        source.check(1, result="pending")
        self.wake()
        self.assertIn(replay.id, source.fenced_replays)
        self.assertEqual(self.replay_pins(), {})
        self.assertEqual(self.local.tip(replay.ref), replay.before)
        self.assertEqual(source.publish_calls, [])
        self.assertEqual(source.submit_calls, [])

    def test_withdrawn_replay_retries_pin_cleanup_after_a_crash(self):
        source = self.source
        self.activate()
        source.comment(804)
        prepared = self.prepare_with_lost_response()
        pin, = self.replay_pins()
        source.comment(804, "/hold")
        with patch.object(source, "fence_replay", return_value=None):
            self.wake()
        self.assertEqual(self.replay_pins(), {pin: prepared.candidate})
        with patch.object(self.local, "release", side_effect=SystemExit):
            with self.assertRaises(SystemExit):
                self.wake()
        self.assertIn(prepared.id, source.fenced_replays)
        self.assertEqual(self.replay_pins(), {pin: prepared.candidate})
        self.local = source.git = LocalGit(self.local.path)
        self.wake()
        self.assertEqual(self.replay_pins(), {})
        self.assertEqual(self.local.tip(prepared.ref), prepared.before)
        self.assertEqual(self.local.tip("main"), prepared.base)
        self.assertEqual(source.publish_calls, [])
        self.assertEqual(source.applied, [])

    def test_confirmed_replay_retries_after_its_pin_is_gone(self):
        source = self.source
        self.activate()
        command = source.comment(804)
        source.drop_publish_response = True
        self.wake()
        replay, = source.publish_calls
        self.assertIn(replay.candidate, self.replay_pins().values())
        release = self.local.release

        def crash_after_release(*args):
            release(*args)
            raise SystemExit

        source.check(804)
        with patch.object(self.local, "release", side_effect=crash_after_release):
            with self.assertRaises(SystemExit):
                self.wake()
        self.assertEqual(self.replay_pins(), {})
        self.local = source.git = LocalGit(self.local.path)
        self.wake()
        self.wake()
        self.assertEqual(source.publish_calls, [replay])
        self.assertEqual([(o.command, o.candidate) for o in source.applied], [(command, replay.candidate)])
        self.assertEqual(self.local.tip(replay.ref), replay.candidate)
        self.assertEqual(self.local.tip("main"), replay.base)
        self.assertEqual(self.replay_pins(), {})

    def test_withdrawal_preserves_a_replaced_pin_and_all_branch_tips(self):
        source = self.source
        self.activate()
        source.comment(804)
        replay = self.prepare_with_lost_response()
        pin, = self.replay_pins()
        replacement = source.pulls[2].head
        git(self.local.path, "update-ref", pin, replacement, replay.candidate)
        source.comment(804, "/hold")
        self.wake()
        self.wake()
        self.assertIn(replay.id, source.fenced_replays)
        self.assertEqual(self.replay_pins(), {pin: replacement})
        self.assertEqual(self.local.tip(replay.ref), replay.before)
        self.assertEqual(self.local.tip("main"), replay.base)
        self.assertEqual(source.publish_calls, [])
        self.assertEqual(source.applied, [])

    def test_recovery_and_withdrawal_preserve_a_dangling_replacement_pin(self):
        source = self.source
        self.activate()
        source.comment(804)
        replay = self.prepare_with_lost_response()
        pin, = self.replay_pins()
        bare = self.local.path
        missing = "refs/heads/missing"
        git(bare, "symbolic-ref", pin, missing)
        self.local = source.git = LocalGit(bare)
        self.assertEqual(self.wake(), "wait")
        self.assertEqual(git(bare, "symbolic-ref", "--no-recurse", pin), missing)
        source.comment(804, "/hold")
        self.assertEqual(self.wake(), "idle")
        self.assertIn(replay.id, source.fenced_replays)
        self.assertEqual(git(bare, "symbolic-ref", "--no-recurse", pin), missing)
        with self.assertRaises(subprocess.CalledProcessError) as absent:
            git(bare, "show-ref", "--exists", missing)
        self.assertEqual(absent.exception.returncode, 2)
        self.assertEqual(self.local.tip(replay.ref), replay.before)
        self.assertEqual(self.local.tip("main"), replay.base)
        self.assertEqual(source.publish_calls, [])
        self.assertEqual(source.submit_calls, [])

    def test_missing_prepared_candidate_needs_a_fence_before_replacement(self):
        source = self.source
        self.activate()
        source.comment(804)
        old = self.prepare_with_lost_response()
        bare = self.local.path
        ref, = git(bare, "for-each-ref", "--format=%(refname)", "refs/land/replay/").splitlines()
        git(bare, "update-ref", "-d", ref, old.candidate)
        prune_unreachable(bare)
        with self.assertRaises(subprocess.CalledProcessError):
            git(bare, "cat-file", "-e", old.candidate)
        with patch.object(source, "fence_replay", return_value=False):
            self.wake()
            self.assertEqual(source.publish_calls, [])
        self.wake()
        self.wake()
        replacement, = source.publish_calls
        self.assertIn(old.id, source.fenced_replays)
        self.assertNotEqual(replacement.id, old.id)
        self.assertEqual(replacement.command, old.command)
        self.assertEqual(self.local.tip(replacement.ref), replacement.candidate)

    def test_local_main_advancing_at_publication_keeps_source_unchanged(self):
        source = self.source
        self.activate()
        source.comment(804)
        p = source.pulls[804]
        publish = self.local.publish
        new_main = source.pulls[2].head

        def advance_then_publish(*args):
            git(self.local.path, "update-ref", "refs/heads/main", new_main, source.main)
            return publish(*args)

        with patch.object(self.local, "publish", side_effect=advance_then_publish):
            self.wake()
        self.assertEqual(len(source.publish_calls), 1)
        self.assertEqual(self.local.tip("main"), new_main)
        self.assertEqual(self.local.tip(p.ref), p.head)
        self.assertEqual(source.pulls[804], p)
        self.assertEqual(source.submit_calls, [])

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
        self.assertEqual((offer.pr, offer.command), (1, 1))
        for wrong in (True, Receipt(offer, 1), Receipt(replace(offer, pr=True), True),
                      Receipt(replace(offer, command=True), True), Receipt(replace(offer, command=2), True)):
            with patch.object(source, "receipt", return_value=wrong):
                self.assertEqual(self.wake(), "uncertain")
                self.assertEqual(source.submit_calls, [offer])
        source.unknown.clear()
        source.applied.append(offer)
        source.uncertain_submit = False
        self.assertEqual(self.wake(), "recovered")
        self.wake()
        self.assertEqual([o.pr for o in source.applied], [1, 2])


if __name__ == "__main__":
    unittest.main()
