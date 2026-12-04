import copy
import io
import json
import os
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from dataclasses import replace
from pathlib import Path
from unittest.mock import call, patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import land_github_lab as worker
import test_land_github_checks as ci
import test_land_github_events as events
import test_land_github_veto as notes
from land_github_api import CANARY, LAB_REPO, OWNER_ID, Lab, Refused
from land_github_events import receive
from land_github_replay import check_remote_fixture
from land_local_git import GitError, LocalGit
from test_land_worker import git

PR, ID, START = ci.PULL.pr, 81, notes.START
ROOT = f"repos/{LAB_REPO}"
TAG = f"refs/tags/land-lab-attempt/{PR}"
MARK = call("POST", ROOT + "/git/refs", {"ref": TAG, "sha": ci.HEAD})
MERGE = call("PUT", f"{ROOT}/pulls/{PR}/merge", {"sha": ci.HEAD, "merge_method": "rebase"})
MARKED = (201, {"ref": TAG, "object": {"type": "commit", "sha": ci.HEAD}})


def branch(name, sha):
    return {"ref": f"refs/heads/{name}", "object": {"type": "commit", "sha": sha}}


class LabExercise(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.event = self.root / "dispatch.json"
        self.enterContext(patch.dict(os.environ, {
            "GITHUB_ACTIONS": "true", "GITHUB_EVENT_NAME": "workflow_dispatch",
            "GITHUB_REPOSITORY": LAB_REPO, "GITHUB_REPOSITORY_ID": "42", "GITHUB_ACTOR_ID": str(OWNER_ID),
            "GITHUB_RUN_ID": "143", "GITHUB_RUN_ATTEMPT": "1", "GITHUB_REF": "refs/heads/main",
            "GITHUB_WORKFLOW_REF": f"{LAB_REPO}/.github/workflows/land-exercise.yml@refs/heads/main",
            "LAND_ACTIVATED_AT": START, "GITHUB_EVENT_PATH": str(self.event),
        }))
        self.lab = Lab(42)
        self.notes = notes.Lab()
        self.selected = self.notes.add(ID, "/land", notes.T1)
        repo = {"id": 42, "full_name": LAB_REPO, "private": True, "visibility": "private",
                "default_branch": "main", "fork": False, "archived": False,
                "owner": {"login": "kitimark", "type": "User", "id": OWNER_ID}}
        self.pull = {"number": PR, "state": "open", "draft": False, "merged": False,
                     "head": {"ref": ci.PULL.ref, "sha": ci.HEAD, "repo": repo},
                     "base": {"ref": "main", "sha": ci.BASE, "repo": repo}}
        self.reads = {"": repo, f"pulls/{PR}": self.pull, "stacks?per_page=100": [],
                      f"git/ref/heads/{ci.PULL.ref}": branch(ci.PULL.ref, ci.HEAD),
                      "git/ref/heads/main": branch("main", ci.BASE),
                      f"issues/{PR}": self.notes.issue, f"issues/{PR}/comments?per_page=100": self.notes.rows}
        self.installation = 200, {"total_count": 1, "repositories": [repo]}
        self.reads.update(ci.evidence())
        self.get = self.enterContext(patch("land_github_api.request", side_effect=self.http_get))
        self.writes = self.enterContext(patch("land_github_lab.request"))
        self.fixture_check = self.enterContext(patch.object(worker, "check_remote_fixture"))

    def http_get(self, method, endpoint, body=None):
        self.assertEqual((method, body), ("GET", None))
        if endpoint == "installation/repositories?per_page=2":
            return self.installation
        self.assertTrue(endpoint == ROOT or endpoint.startswith(ROOT + "/"), endpoint)
        return 200, copy.deepcopy(self.reads[endpoint[len(ROOT):].lstrip("/")])

    def arm(self, case):
        self.event.write_text(json.dumps({"inputs": {"case": case, "pr": str(PR), "comment": str(ID)}}))
        return worker.arm(self.lab, case, PR, ID, START)

    def positive_receipt(self, merged):
        for first, tip in (("6" * 40, ci.HEAD), ("7" * 40, merged)):
            commits = [
                {"sha": first, "parents": [{"sha": ci.BASE}], "commit": {"tree": {"sha": "8" * 40}}},
                {"sha": tip, "parents": [{"sha": first}], "commit": {"tree": {"sha": ci.HEAD_TREE}}},
            ]
            self.reads[f"compare/{ci.BASE}...{tip}?per_page=100"] = {
                "status": "ahead", "merge_base_commit": {"sha": ci.BASE}, "total_commits": 2, "commits": commits}
        def result(method, endpoint, payload):
            if method == "POST":
                return MARKED
            self.pull.update(state="closed", merged=True, merge_commit_sha=merged)
            self.reads["git/ref/heads/main"] = branch("main", merged)
            return 200, {"merged": True, "sha": merged}
        self.writes.side_effect = result

    def test_green_checks_candidate_and_confirms_result_against_merged_pr_and_main(self):
        trial = self.arm("green")
        merged = "a" * 40
        self.positive_receipt(merged)
        answer = worker.submit(self.lab, trial)
        self.assertEqual((answer["result"], answer["previous_main"], answer["new_main"], answer["head"]),
                         ("merged", ci.BASE, merged, ci.HEAD))
        self.assertEqual(self.writes.call_args_list, [MARK, MERGE])
        self.assertIn(call("GET", f"{ROOT}/{ci.JOBS}"), self.get.call_args_list)
        self.assertIn(call("GET", f"{ROOT}/{ci.CHECKS}"), self.get.call_args_list)
        self.assertIn(call("GET", ROOT + "/git/ref/heads/main"), self.get.call_args_list)

    def test_unrelated_parent_or_different_intermediate_tree_prevents_a_positive_receipt(self):
        trial = self.arm("green")
        merged = "a" * 40
        for wrong in ("parent", "tree", "partial"):
            with self.subTest(wrong=wrong):
                self.pull.update(state="open", merged=False)
                self.reads["git/ref/heads/main"] = branch("main", ci.BASE)
                self.positive_receipt(merged)
                observed = self.reads[f"compare/{ci.BASE}...{merged}?per_page=100"]
                if wrong == "parent":
                    observed["commits"][1]["parents"] = [{"sha": ci.BASE}]
                elif wrong == "tree":
                    observed["commits"][0]["commit"]["tree"]["sha"] = "f" * 40
                else:
                    observed["total_commits"] = 3
                self.writes.reset_mock()
                with self.assertRaises(worker.Uncertain):
                    worker.submit(self.lab, trial)
                self.assertEqual(self.writes.call_args_list, [MARK, MERGE])

    def test_ready_run_with_a_different_checked_out_candidate_cannot_be_armed(self):
        job = self.reads[ci.JOBS]["jobs"][0]
        job["steps"][1]["name"] = f"Bind {PR} {ci.BASE} {'9' * 40} {ci.MERGE}"
        with self.assertRaises(Refused):
            self.arm("green")
        self.writes.assert_not_called()

    def test_unverified_green_receipt_is_uncertain(self):
        trial = self.arm("green")
        self.writes.side_effect = [MARKED, (200, {"merged": True, "sha": "a" * 40})]
        with self.assertRaises(worker.Uncertain):
            worker.submit(self.lab, trial)
        self.assertEqual(self.writes.call_args_list, [MARK, MERGE])

    def test_absent_check_and_terminal_failure_are_measured_at_provider(self):
        for case in ("failed", "missing"):
            with self.subTest(case=case):
                if case == "failed":
                    self.reads.update(ci.evidence("failure"))
                else:
                    self.reads[f"commits/{ci.HEAD}/check-runs?check_name={worker.GATE}&filter=all&per_page=1"] = {
                        "total_count": 0, "check_runs": []}
                trial = self.arm(case)
                self.writes.reset_mock()
                self.writes.side_effect = [MARKED, (405, {"message": "Required status check land-lab-gate has not passed."})]
                result = worker.submit(self.lab, trial)
                self.assertEqual((result["result"], result["status"], result["head"]),
                                 ("provider refused", 405, ci.HEAD))
                self.assertEqual(self.writes.call_args_list, [MARK, MERGE])

    def test_rule_message_without_unchanged_refs_is_inconclusive(self):
        self.reads.update(ci.evidence("failure"))
        trial = self.arm("failed")

        def response(method, endpoint, payload):
            if method == "POST":
                return MARKED
            self.reads["git/ref/heads/main"] = branch("main", "d" * 40)
            return 405, {"message": "Required status check land-lab-gate has not passed."}

        self.writes.side_effect = response
        with self.assertRaises(Refused):
            worker.submit(self.lab, trial)
        self.assertEqual(self.writes.call_args_list, [MARK, MERGE])

    def test_canary_retarget_at_same_head(self):
        trial = self.arm("retarget")
        self.pull["base"]["ref"] = CANARY
        self.reads[f"git/ref/heads/{CANARY}"] = branch(CANARY, ci.BASE)
        self.writes.side_effect = [MARKED, (403, {"message": "Changes to this branch are restricted."})]
        result = worker.submit(self.lab, trial)
        self.assertEqual((result["result"], result["target"], result["head"]), ("provider refused", CANARY, ci.HEAD))
        self.assertEqual(self.writes.call_args_list, [MARK, MERGE])

    def test_advanced_base_diverged_candidate(self):
        trial = self.arm("moved-base")
        moved = "b" * 40
        self.pull["base"]["sha"] = moved
        self.reads["git/ref/heads/main"] = branch("main", moved)
        self.reads[f"compare/{ci.BASE}...{moved}?per_page=1"] = {"status": "ahead", "merge_base_commit": {"sha": ci.BASE}}
        self.reads[f"compare/{moved}...{ci.HEAD}?per_page=1"] = {"status": "diverged", "merge_base_commit": {"sha": ci.BASE}}
        self.writes.side_effect = [MARKED, (405, {"message": "Head branch is out of date."})]
        result = worker.submit(self.lab, trial)
        self.assertEqual((result["result"], result["base"], result["head"]), ("provider refused", moved, ci.HEAD))
        self.assertEqual(self.writes.call_args_list, [MARK, MERGE])

    def test_hold_and_ambiguous_edit_make_no_merge_request(self):
        held = self.arm("held")
        notice = self.notes.add(ID + 1, "/hold", notes.T2)
        self.assertEqual(worker.submit(self.lab, held), {"result": "withdrawn", "merge_requests": 0})
        notice["updated_at"] = "2026-12-04T13:59:59Z"
        with self.assertRaises(Refused):
            worker.submit(self.lab, held)
        self.writes.assert_not_called()

    def test_withdrawal_before_final_check_leaves_only_marker(self):
        trial = self.arm("green")

        def mark(*args):
            self.notes.add(ID + 1, "/hold", notes.T2)
            return MARKED

        self.writes.side_effect = mark
        with self.assertRaises(worker.Held):
            worker.submit(self.lab, trial)
        self.assertEqual(self.writes.call_args_list, [MARK])

    def test_lost_response_and_duplicate_marker_never_retry_merge(self):
        trial = self.arm("lost-response")
        self.writes.side_effect = [MARKED, (200, {"merged": True, "sha": "a" * 40}),
                                   (422, {"message": "Reference already exists"})]
        for _ in range(2):
            with self.assertRaises(worker.Uncertain):
                worker.submit(self.lab, trial)
        self.assertEqual(self.writes.call_args_list, [MARK, MERGE, MARK])

    def test_unreadable_marker_and_merge_timeouts_are_uncertain(self):
        trial = self.arm("green")
        for replies, expected in (([Refused("lost marker result")], [MARK]),
                                  ([MARKED, Refused("lost merge result")], [MARK, MERGE])):
            with self.subTest(expected=expected):
                self.writes.reset_mock()
                self.writes.side_effect = replies
                with self.assertRaises(worker.Uncertain):
                    worker.submit(self.lab, trial)
                self.assertEqual(self.writes.call_args_list, expected)

    def test_generic_denials_and_failed_authentication_never_confirm_rule(self):
        self.reads.update(ci.evidence("failure"))
        trial = self.arm("failed")
        for status, message in ((401, "Bad credentials"), (403, "Resource not accessible by integration"),
                                (405, "Method Not Allowed"), (409, "Conflict"), (422, "Validation failed")):
            with self.subTest(status=status):
                self.writes.reset_mock()
                self.writes.side_effect = [MARKED, (status, {"message": message})]
                with self.assertRaises(worker.Uncertain):
                    worker.submit(self.lab, trial)
                self.assertEqual(self.writes.call_args_list, [MARK, MERGE])
        self.installation = 401, {"message": "Bad credentials"}
        self.writes.reset_mock()
        with self.assertRaises(Refused):
            worker.submit(self.lab, trial)
        self.writes.assert_not_called()

    def test_stale_or_replaced_armed_trial_cannot_write(self):
        trial = self.arm("green")
        for changes in ({"run_id": 777}, {"pr": 8}, {"comment": 77}, {"case": "lost-response"},
                        {"repo_id": 99}, {"activated_at": "2001-01-01T00:00:00Z"},
                        {"head": "f" * 40}, {"base": "e" * 40}):
            with self.subTest(changes=changes), self.assertRaises(Refused):
                worker.submit(self.lab, replace(trial, **changes))
            self.writes.assert_not_called()
        with patch.dict(os.environ, {"GITHUB_RUN_ATTEMPT": "2"}), self.assertRaises(Refused):
            worker.submit(self.lab, trial)
        self.writes.assert_not_called()

    def published_replay(self):
        original = "9" * 40
        self.pull["head"]["sha"] = original
        self.reads["git/ref/heads/" + ci.PULL.ref] = branch(ci.PULL.ref, original)
        trial = self.arm("replay")
        self.pull["head"]["sha"] = ci.HEAD
        self.reads["git/ref/heads/" + ci.PULL.ref] = branch(ci.PULL.ref, ci.HEAD)
        return trial, {"result": "source updated", "before": original,
                       "candidate": ci.HEAD, "prepared_on": ci.BASE}

    def test_one_dispatch_waits_then_marks_and_merges_the_published_candidate(self):
        trial, published = self.published_replay()
        with patch.dict(self.reads[ci.RUNS]["workflow_runs"][0], {"status": "in_progress", "conclusion": None}):
            with self.assertRaises(worker.Pending):
                worker.await_replay(self.lab, trial, published)
            with self.assertRaises(worker.Pending):
                worker.submit(self.lab, trial, published)
        self.writes.assert_not_called()
        self.assertEqual(worker.await_replay(self.lab, trial, published), replace(trial, head=ci.HEAD))
        merged = "a" * 40
        self.positive_receipt(merged)
        answer = worker.submit(self.lab, trial, published)
        self.assertNotEqual(trial.head, ci.HEAD)
        self.assertEqual((answer["result"], answer["head"], answer["previous_main"], answer["new_main"]),
                         ("merged", ci.HEAD, ci.BASE, merged))
        self.assertEqual(self.writes.call_args_list, [MARK, MERGE])

    def test_replay_rejects_a_mismatched_publication_or_changed_candidate_source_or_base(self):
        trial, published = self.published_replay()
        for fields in ({"result": "unconfirmed"}, {"before": ci.HEAD}, {"candidate": trial.head},
                       {"prepared_on": "b" * 40}):
            with self.subTest(fields=fields), self.assertRaises(Refused) as refusal:
                worker.await_replay(self.lab, trial, dict(published, **fields))
            self.assertNotIsInstance(refusal.exception, worker.Pending)
        changes = (("head", "sha", "c" * 40), ("head", "ref", "land-lab/elsewhere"),
                   ("base", "sha", "b" * 40))
        for side, key, moved in changes:
            changed = dict(self.pull[side], **{key: moved})
            path = "git/ref/heads/" + changed["ref"]
            with self.subTest(side=side, key=key), patch.dict(self.pull, {side: changed}), patch.dict(
                    self.reads, {path: branch(changed["ref"], changed["sha"])}):
                with self.assertRaises(Refused) as refusal:
                    worker.submit(self.lab, trial, published)
                self.assertNotIsInstance(refusal.exception, worker.Pending)
        with patch.dict(os.environ, {"GITHUB_RUN_ID": "144"}), self.assertRaises(Refused):
            worker.await_replay(self.lab, trial, published)
        self.writes.assert_not_called()

    def test_replay_rechecks_current_ci_and_owner_withdrawal_after_green(self):
        trial, published = self.published_replay()
        worker.await_replay(self.lab, trial, published)
        self.reads.update(ci.evidence("failure"))
        with self.assertRaises(Refused) as failed:
            worker.submit(self.lab, trial, published)
        self.assertNotIsInstance(failed.exception, worker.Pending)
        self.reads.update(ci.evidence())
        self.notes.add(ID + 1, "/hold", notes.T2)
        with self.assertRaises(worker.Held):
            worker.submit(self.lab, trial, published)
        self.writes.assert_not_called()

    def native_event(self):
        repo = self.reads[""]
        event = events.original()
        event["repository"] = dict(repo, name=LAB_REPO.split("/")[1], url=notes.API,
                                   html_url=notes.WEB.rsplit("/pull/", 1)[0])
        event["issue"], event["sender"], event["comment"] = self.notes.issue, repo["owner"].copy(), self.selected
        env = dict(events.environment(), GITHUB_REPOSITORY=LAB_REPO, GITHUB_REPOSITORY_OWNER="kitimark",
                   LAND_OWNER_ID=str(OWNER_ID), GITHUB_REPOSITORY_OWNER_ID=str(OWNER_ID),
                   GITHUB_ACTOR="kitimark", GITHUB_ACTOR_ID=str(OWNER_ID), LAND_ACTIVATED_AT=START,
                   LAND_NATIVE_PR=str(PR), LAND_NATIVE_HEAD=self.pull["head"]["sha"],
                   LAND_NATIVE_BASE=self.pull["base"]["sha"])
        return env, event

    def local_source(self):
        work = self.root / "work"
        work.mkdir()
        git(work, "init", "-qb", "main")
        git(work, "config", "user.name", "Lab")
        git(work, "config", "user.email", "lab@example.invalid")

        def commit(path, content):
            (work / path).write_text(content + "\n")
            git(work, "add", path)
            git(work, "commit", "-qm", path)
            return git(work, "rev-parse", "HEAD")

        start = commit("sample.txt", "PASS")
        base = commit("advance.txt", "ONE")
        for ref, path, content in (("one", "fixture.txt", "ONE"), ("two", "advance.txt", "TWO")):
            git(work, "switch", "-c", ref, base)
            commit(path, content)
        git(work, "switch", "-c", ci.PULL.ref, start)
        head = commit("fixture.txt", "ONE")
        bare = self.root / "lab.git"
        git(work, "clone", "--bare", ".", str(bare))
        local = LocalGit(bare)

        def verify(lab, pull, case, *, on_base):
            def fetch(directory, operation, options, *refs):
                self.assertEqual(operation, "fetch")
                return git(directory, operation, *options, local.path.as_uri(), *refs)
            with patch("land_github_replay._https_git", side_effect=fetch):
                check_remote_fixture(lab, pull, case, on_base=on_base)

        self.fixture_check.side_effect = verify
        self.pull["head"]["sha"], self.pull["base"]["sha"] = head, base
        self.reads["git/ref/heads/" + ci.PULL.ref] = branch(ci.PULL.ref, head)
        self.reads["git/ref/heads/main"] = branch("main", base)
        return local, head, base

    def test_changed_ref_head_or_base_during_preparation_refuses_publication(self):
        local, head, base = self.local_source()
        trial = self.arm("replay")
        other_ref = "land-lab/other"
        git(local.path, "update-ref", "refs/heads/" + other_ref, head)
        for ref, source, target in ((other_ref, head, base), (ci.PULL.ref, local.tip("one"), base),
                                    (ci.PULL.ref, head, local.tip("two"))):
            with self.subTest(ref=ref, head=source, base=target):
                git(local.path, "update-ref", "refs/heads/" + ref, source)
                git(local.path, "update-ref", "refs/heads/main", target)
                self.pull["head"].update(ref=ref, sha=source)
                self.pull["base"]["sha"] = target
                self.reads["git/ref/heads/" + ref] = branch(ref, source)
                self.reads["git/ref/heads/main"] = branch("main", target)

                def fetch(directory, operation, options, *refspecs):
                    self.assertEqual(operation, "fetch")
                    return git(directory, "fetch", *options, local.path.as_uri(), *refspecs)

                with patch("land_github_replay._https_git", side_effect=fetch) as transport, patch.object(
                        worker, "publish_replay") as publish:
                    with self.assertRaises(Refused):
                        worker.replay_source(self.lab, trial)
                    self.assertEqual(transport.call_count, 1)
                    publish.assert_not_called()
                self.assertEqual((local.tip(ref), local.tip("main")), (source, target))
        self.writes.assert_not_called()

    def test_native_hold_while_fetching_replay_stops_source_publication(self):
        local, head, base = self.local_source()
        trial = self.arm("replay")

        def fetch(directory, operation, options, *refspecs):
            self.assertEqual(operation, "fetch")
            output = git(directory, "fetch", *options, local.path.as_uri(), *refspecs)
            self.notes.add(ID + 1, "/hold", notes.T2)
            return output

        with patch("land_github_replay._https_git", side_effect=fetch), patch.object(worker, "publish_replay") as publish:
            with self.assertRaises(worker.Held):
                worker.replay_source(self.lab, trial)
            publish.assert_not_called()
        self.assertEqual((local.tip(ci.PULL.ref), local.tip("main")), (head, base))
        self.writes.assert_not_called()

    def test_success_for_a_different_candidate_checkout_pr_base_or_head_cannot_advance(self):
        trial, published = self.published_replay()
        success = worker.Checks(PR, ci.BASE, ci.HEAD, ci.HEAD, "success")
        for changes in ({"checkout": trial.head}, {"pr": PR + 1}, {"base": trial.head}, {"head": trial.head}):
            with self.subTest(changes=changes), patch.object(worker, "read_checks", return_value=replace(success, **changes)):
                with self.assertRaises(Refused) as refusal:
                    worker.await_replay(self.lab, trial, published)
                self.assertNotIsInstance(refusal.exception, worker.Pending)
        self.writes.assert_not_called()

    def test_marker_response_must_confirm_creation_exact_ref_type_and_candidate(self):
        trial = self.arm("green")
        marker = MARKED[1]
        responses = [(200, marker), (201, {**marker, "ref": TAG + "-other"}),
                     (201, {**marker, "object": {"type": "tag", "sha": ci.HEAD}}),
                     (201, {**marker, "object": {"type": "commit", "sha": ci.BASE}})]
        for status, response in responses:
            with self.subTest(status=status, response=response):
                self.writes.reset_mock()
                self.writes.return_value = status, response
                with self.assertRaises(worker.Uncertain):
                    worker.submit(self.lab, trial)
                self.assertEqual(self.writes.call_args_list, [MARK])

    def test_source_or_exact_ci_changed_after_marker_never_submits(self):
        trial = self.arm("green")
        for change in ("source", "ci"):
            with self.subTest(change=change), patch.dict(self.pull["head"]), patch.dict(self.reads):
                def mark(*args):
                    if change == "source":
                        moved = "a" * 40
                        self.pull["head"]["sha"] = moved
                        self.reads["git/ref/heads/" + ci.PULL.ref] = branch(ci.PULL.ref, moved)
                    else:
                        self.reads.update(ci.evidence("failure"))
                    return MARKED

                self.writes.reset_mock()
                self.writes.side_effect = mark
                with self.assertRaises(Refused):
                    worker.submit(self.lab, trial)
                self.assertEqual(self.writes.call_args_list, [MARK])

    def test_native_receipt_observes_real_local_replay_and_hold_skips_git(self):
        local, head, base = self.local_source()
        env, event = self.native_event()
        path = self.root / "original.json"

        def fetch(directory, operation, options, *refspecs):
            self.assertEqual(operation, "fetch")
            return git(directory, "fetch", *options, local.path.as_uri(), *refspecs)

        with patch("land_github_replay._https_git", side_effect=fetch) as remote:
            path.write_text(json.dumps(receive(env, event)))
            result = worker.observe(self.lab, path)
            self.assertEqual((result["result"], result["head_at_creation"], result["observed_head"],
                              result["observed_main"]), ("replay prepared locally", None, head, base))
            self.assertNotEqual(result["candidate"], head)
            event["comment"] = self.notes.add(ID + 1, "/hold", notes.T2)
            path.write_text(json.dumps(receive(env, event)))
            self.assertEqual(worker.observe(self.lab, path), {"result": "withdrawal received", "comment_id": ID + 1})
            self.assertEqual(remote.call_count, 1)
        self.assertEqual((local.tip(ci.PULL.ref), local.tip("main")), (head, base))
        self.writes.assert_not_called()


    def cli(self, action):
        with patch.object(sys, "argv", ["land_github_lab.py", action]), redirect_stdout(io.StringIO()) as output:
            worker.main()
            return json.loads(output.getvalue())

    def test_original_native_land_runs_arm_publish_ci_and_submit_without_a_dispatch(self):
        local, original, base = self.local_source()
        env, event = self.native_event()
        self.event.write_text(json.dumps(event))
        self.enterContext(patch.dict(os.environ, env))
        trial = self.cli("arm-native")
        self.assertEqual((trial["pr"], trial["comment"], trial["case"], trial["head"], trial["base"]),
                         (PR, ID, "replay", original, base))
        self.enterContext(patch.dict(os.environ, {"LAND_ARMED_TRIAL": json.dumps(trial)}))

        def file_remote(directory, operation, options, *refspecs):
            return git(directory, operation, *options, local.path.as_uri(), *refspecs)

        with patch("land_github_replay._https_git", side_effect=file_remote) as remote:
            published = self.cli("publish")
            self.assertEqual([c.args[1] for c in remote.call_args_list], ["fetch", "push"])
        candidate = local.tip(ci.PULL.ref)
        self.assertNotEqual(candidate, original)
        self.assertEqual(published, {"before": original, "candidate": candidate, "prepared_on": base,
                                     "result": "source updated"})
        self.enterContext(patch.dict(os.environ, {"LAND_PUBLISHED_REPLAY": json.dumps(published)}))
        self.pull["head"]["sha"] = candidate
        self.reads["git/ref/heads/" + ci.PULL.ref] = branch(ci.PULL.ref, candidate)
        tree = git(local.path, "rev-parse", candidate + "^{tree}")
        sample = json.dumps(ci.evidence()).replace(ci.HEAD, candidate).replace(ci.BASE, base)
        sample = sample.replace(ci.HEAD_TREE, tree).replace(ci.BASE_TREE, git(local.path, "rev-parse", base + "^{tree}"))
        self.reads.update(json.loads(sample))
        runs = self.reads[ci.RUNS.replace(ci.HEAD, candidate)]["workflow_runs"]
        with patch.dict(runs[0], {"status": "in_progress", "conclusion": None}), redirect_stderr(io.StringIO()):
            with self.assertRaises(SystemExit) as pending:
                self.cli("await-replay")
            self.assertEqual(pending.exception.code, 75)
        self.writes.assert_not_called()
        self.assertEqual(self.cli("await-replay")["head"], candidate)

        merged = git(local.path, "-c", "user.name=Lab", "-c", "user.email=lab@example.invalid",
                     "commit-tree", tree, "-p", base, "-m", "provider rebase fixture")
        for tip in (merged, candidate):
            self.reads[f"compare/{base}...{tip}?per_page=100"] = {
                "status": "ahead", "merge_base_commit": {"sha": base}, "total_commits": 1, "commits": [
                    {"sha": tip, "parents": [{"sha": base}], "commit": {"tree": {"sha": tree}}}]}

        def submit(method, endpoint, payload):
            if method == "POST":
                return 201, {"ref": TAG, "object": {"type": "commit", "sha": candidate}}
            self.pull.update(state="closed", merged=True, merge_commit_sha=merged)
            self.reads["git/ref/heads/main"] = branch("main", merged)
            return 200, {"merged": True, "sha": merged}

        self.writes.side_effect = submit
        self.assertEqual(self.cli("submit")["new_main"], merged)
        self.assertEqual(self.writes.call_args_list, [
            call("POST", ROOT + "/git/refs", {"ref": TAG, "sha": candidate}),
            call("PUT", f"{ROOT}/pulls/{PR}/merge", {"sha": candidate, "merge_method": "rebase"})])
        self.assertEqual(local.tip("main"), base)
        self.assertEqual([(c.args[1].base, c.args[1].head, c.kwargs["on_base"])
                          for c in self.fixture_check.call_args_list], [(base, original, False), (base, candidate, True)])

    def test_fixture_refusal_stops_arming_and_independently_stops_exact_submit(self):
        self.fixture_check.side_effect = GitError("unapproved tree")
        with self.assertRaises(GitError):
            self.arm("green")
        self.fixture_check.side_effect = None
        trial = self.arm("green")
        self.fixture_check.side_effect = GitError("unreadable fixture objects")
        with self.assertRaises(GitError):
            worker.submit(self.lab, trial)
        self.fixture_check.assert_called_with(self.lab, ci.PULL, "green", on_base=True)
        self.writes.assert_not_called()

    def test_native_trigger_requires_exact_owner_event_and_prearmed_pr_head_and_base(self):
        env, event = self.native_event()
        self.enterContext(patch.dict(os.environ, env))
        self.event.write_text(json.dumps(event))
        changes = ({"GITHUB_ACTOR_ID": "7"}, {"LAND_NATIVE_HEAD": "a" * 40},
                   {"LAND_NATIVE_BASE": "b" * 40}, {"LAND_NATIVE_PR": str(PR + 1)},
                   {"LAND_ACTIVATED_AT": notes.T1})
        for values in changes:
            with self.subTest(values=values), patch.dict(os.environ, values), redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as refused:
                    self.cli("arm-native")
                self.assertEqual(refused.exception.code, 1)
        for key in ("LAND_NATIVE_PR", "LAND_NATIVE_HEAD", "LAND_NATIVE_BASE"):
            with self.subTest(missing=key), patch.dict(os.environ), redirect_stderr(io.StringIO()):
                del os.environ[key]
                with self.assertRaises(SystemExit) as refused:
                    self.cli("arm-native")
                self.assertEqual(refused.exception.code, 1)
        for changes in ({"body": "/hold"}, {"performed_via_github_app": {"id": 99}}, {"id": ID + 2}):
            changed = dict(event, comment={**event["comment"], **changes})
            self.event.write_text(json.dumps(changed))
            with self.subTest(comment=changes), redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as refused:
                self.cli("arm-native")
            self.assertEqual(refused.exception.code, 1)
        self.writes.assert_not_called()


if __name__ == "__main__":
    unittest.main()
