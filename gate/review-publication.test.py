import copy
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
GATE = ROOT / ".lake/build/bin/mitos-gate"
REPO = "example/mitos"
PR = 17
BOT_ID = 99
OLDER = "a" * 40
HEAD = "b" * 40
PRIOR = "c" * 40
T10 = "2026-12-01T10:00:10Z"
T20 = "2026-12-01T10:00:20Z"
T30 = "2026-12-01T10:00:30Z"
T40 = "2026-12-01T10:00:40Z"


def pull(head=HEAD, repo=REPO):
    repository = {"full_name": repo}
    return {"number": PR, "base": {"repo": repository},
            "head": {"repo": repository, "sha": head, "ref": "topic"}}


def publication(result="pass", head=HEAD, reviewer="reviewer-a"):
    return dict(v=1, repo=REPO, pr=PR, head=head, reviewer=reviewer, result=result,
                findings="One fixture finding.\nSecond line with Unicode Ω and ~~~.",
                evidence="Local fixture suite passed.")


def activity(at, before, after):
    return {"timestamp": at, "ref": "refs/heads/topic", "activity_type": "push",
            "actor": {"login": "fixture-user"}, "before": before, "after": after}


def status(plan, status_id, repo=REPO):
    return dict(plan, id=status_id,
                url=f"https://api.github.com/repos/{repo}/statuses/{plan['sha']}",
                creator={"login": "mitos-pr-updater[bot]", "id": BOT_ID})


class ReviewContract(unittest.TestCase):
    def run_gate(self, data, *args, expected=None):
        with tempfile.TemporaryDirectory() as scratch:
            fixture = Path(scratch) / "input.json"
            fixture.write_text(json.dumps(data), encoding="utf-8")
            result = subprocess.run([GATE, *args, fixture], cwd=ROOT, capture_output=True,
                                    text=True, timeout=20)
        if expected is not None:
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn(expected, result.stderr)
            self.assertEqual(result.stdout, "")
        else:
            self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout

    def posted(self, ident, at, r, app="fixture-app"):
        repo = r["repo"]
        body = self.run_gate({"pull": pull(r["head"], repo), "publication": r}, "review", "render")
        comment = dict(id=ident, body=body, created_at=at, updated_at=at,
                       issue_url=f"https://api.github.com/repos/{repo}/issues/{PR}",
                       user={"id": 4, "login": "fixture-user"},
                       performed_via_github_app={"slug": app} if app else None)
        owner = {"login": repo.split("/")[0], "id": 12}
        return {"event": {"action": "created", "repository": {"full_name": repo, "owner": owner},
                "issue": {"number": PR, "pull_request": {}}, "comment": comment},
                "pull": pull(repo=repo),
                "activity": [activity(T30, OLDER, HEAD), activity(T10, PRIOR, OLDER)]}

    def witness(self, posted):
        return json.loads(self.run_gate(posted, "review", "witness"))

    def fold(self, data, expected=None, *, repo=REPO):
        out = self.run_gate(data, "review", "fold", repo, str(PR), str(BOT_ID), expected=expected)
        return json.loads(out) if expected is None else None

    def test_render_binds_pull_head_and_requires_review_evidence(self):
        r = publication()
        for change in [{"repo": "elsewhere/mitos"}, {"pr": 18}, {"head": OLDER},
                       {"head": HEAD[:8]}, {"result": "pending"}, {"findings": " \t\r\n"},
                       {"evidence": ""}, {"evidence": " \t\r\n"}, {"v": 2}, {"reviewer": ""}, {"model": "any"}]:
            with self.subTest(change=change):
                fixture = {"pull": pull(), "publication": dict(r, **change)}
                why = "does not match" if change in [{"repo": "elsewhere/mitos"}, {"pr": 18},
                                                     {"head": OLDER}] else "invalid publication"
                self.run_gate(fixture, "review", "render", expected=why)

    def test_round_trip_with_pull_in_repository_coordinates(self):
        for repo in ("pull/mitos", "example/pull", "pull/pull"):
            with self.subTest(repo=repo):
                review = dict(publication(), repo=repo)
                saved = self.posted(20, T40, review)
                plan = self.witness(saved)
                history = {"heads": [{"head": HEAD, "statuses": [status(plan, 81, repo)]}],
                           "comments": [saved["event"]["comment"]]}
                [record] = self.fold(history, repo=repo)["reviews"]
                self.assertEqual(record["url"], f"https://github.com/{repo}/pull/{PR}#issuecomment-20")
                self.assertEqual(record["publication"], review)

    def test_creation_stamp_matches_utc_calendar(self):
        saved = self.posted(20, "2024-02-29T23:59:59Z", publication())
        saved["activity"] = [activity("2024-02-29T12:00:00Z", OLDER, HEAD)]
        plan = self.witness(saved)
        description = json.loads(plan["description"])
        history = {"heads": [{"head": HEAD, "statuses": [status(plan, 81)]}],
                   "comments": [saved["event"]["comment"]]}
        [record] = self.fold(history)["reviews"]
        self.assertEqual(record["created"], 20240229235959)
        self.assertEqual(record["publication"], publication())

        for stamp in (20240229, 20230229235959, 20240001235959, 20241301235959, 20240200235959,
                      20240229240000, 20240229236000, 20240229235960, 120240229235959):
            with self.subTest(stamp=stamp):
                desc = json.dumps(dict(description, t=stamp), sort_keys=True, separators=(",", ":"))
                history["heads"][0]["statuses"] = [status(dict(plan, description=desc), 81)]
                self.fold(history, expected="invalid receipt")

        invalid_day = "2024-02-30T12:00:00Z"
        saved["event"]["comment"].update(created_at=invalid_day, updated_at=invalid_day)
        self.run_gate(saved, "review", "witness", expected="invalid creation evidence")

    def test_witness_requires_creation_event_and_matching_branch_history(self):
        original = self.posted(21, T40, publication())
        cases = [
            ("another PR", lambda j: j["event"]["issue"].update(number=18), "belong to the pull"),
            ("another branch", lambda j: j["activity"][0].update(ref="refs/heads/other"), "activity"),
            ("no activity", lambda j: j.update(activity=[]), "saved pull head"),
            ("changed pull tip", lambda j: j.update(pull=pull(OLDER)), "saved pull head"),
            ("edit", lambda j: j["event"]["comment"].update(updated_at=T30), "creation evidence"),
            ("same-second push", lambda j: j["activity"][0].update(timestamp=T40), "unresolved"),
            ("reviewed head not at creation", lambda j: j["event"]["comment"].update(
                created_at=T20, updated_at=T20), "unresolved"),
        ]
        for name, change, why in cases:
            with self.subTest(name=name):
                fixture = copy.deepcopy(original)
                change(fixture)
                self.run_gate(fixture, "review", "witness", expected=why)
        other_pr = copy.deepcopy(original)
        other_pr["event"]["issue"]["number"] = PR + 1
        other_pr["event"]["comment"]["issue_url"] = f"https://api.github.com/repos/{REPO}/issues/{PR + 1}"
        self.run_gate(other_pr, "review", "witness", expected="invalid creation evidence")
        other_repo = copy.deepcopy(original)
        other_repo["event"]["repository"]["full_name"] = "example/other"
        other_repo["event"]["comment"]["issue_url"] = f"https://api.github.com/repos/example/other/issues/{PR}"
        self.run_gate(other_repo, "review", "witness", expected="invalid creation evidence")
        historical = self.posted(22, T20, publication("hold", OLDER))
        historical["activity"][0]["before"] = PRIOR
        self.run_gate(historical, "review", "witness", expected="inconsistent pull activity")

    def test_fold_preserves_all_results_and_attaches_only_original_evidence(self):
        fail = self.posted(31, T20, publication("fail", OLDER))
        hold = self.posted(32, T40, publication("hold", reviewer="reviewer-b"))
        following = self.posted(33, T40, publication(), app=None)
        del following["event"]["comment"]["performed_via_github_app"]
        unwitnessed = self.posted(34, T40, publication())
        fail_plan, hold_plan, pass_plan = [self.witness(j) for j in (fail, hold, following)]
        self.assertEqual([p["state"] for p in (fail_plan, hold_plan, pass_plan)],
                         ["failure", "error", "success"])
        changed = self.posted(32, T40, dict(publication("hold", reviewer="reviewer-b"),
                                          findings="An amended finding."))
        pass_comment = following["event"]["comment"]
        unrelated = dict(status(pass_plan, 88), target_url=pass_plan["target_url"].replace(
            f"/pull/{PR}#", f"/pull/{PR + 1}#"))
        foreign = dict(status(self.witness(unwitnessed), 91),
                       creator={"login": "mitos-pr-updater[bot]", "id": BOT_ID + 1})
        history = {"heads": [
            {"head": HEAD, "statuses": [unrelated, status(pass_plan, 90), foreign,
                                        status(hold_plan, 89), status(hold_plan, 87)]},
            {"head": OLDER, "statuses": [status(fail_plan, 86)]}],
            "comments": [pass_comment, unwitnessed["event"]["comment"], changed["event"]["comment"]]}
        folded = self.fold(history)
        self.assertEqual((folded["v"], folded["repo"], folded["pr"], folded["heads"]),
                         (1, REPO, PR, [HEAD, OLDER]))
        self.assertEqual(folded["unreceipted"], [34])
        reviews = folded["reviews"]
        self.assertEqual([(r["review_id"], r["order"], r["head"], r["result"], r["reviewer"])
                          for r in reviews],
                         [(31, 31, OLDER, "fail", "reviewer-a"),
                          (32, 32, HEAD, "hold", "reviewer-b"),
                          (33, 33, HEAD, "pass", "reviewer-a")])
        self.assertTrue(all(r["publisher_id"] == 4 for r in reviews))
        self.assertEqual([r["publication"] for r in reviews], [None, None, publication()])
        self.assertEqual(reviews[2]["body_sha256"],
                         hashlib.sha256(pass_comment["body"].encode()).hexdigest())
        self.assertEqual(reviews[2]["created"], 20261201100040)
        self.assertEqual(reviews[2]["url"], pass_plan["target_url"])

        different_account = dict(pass_comment, user={"id": 5, "login": "second-account"})
        history["comments"] = [different_account]
        self.assertIsNone(self.fold(history)["reviews"][2]["publication"])
        history["comments"] = []
        self.assertEqual([r["publication"] for r in self.fold(history)["reviews"]], [None] * 3)

        same_coord = copy.deepcopy(history)
        new_hold = self.posted(32, T40, publication("hold", reviewer="reviewer-c"))
        same_coord["heads"][0]["statuses"].append(status(self.witness(new_hold), 93))
        self.fold(same_coord, expected="conflicting receipts")

        wrong_head = copy.deepcopy(history)
        wrong_head["heads"][0]["statuses"].append(status(fail_plan, 94))
        self.fold(wrong_head, expected="invalid receipt")

    def test_missing_or_incoherent_history_refuses(self):
        self.fold({"heads": [], "comments": []}, expected="missing status history")
        self.fold({"heads": [{"head": HEAD}], "comments": []}, expected="statuses")
        self.fold({"heads": [{"head": HEAD, "statuses": []}]}, expected="comments")
        a = self.witness(self.posted(40, T40, publication()))
        b = self.witness(self.posted(41, T20, publication("hold", OLDER)))
        self.fold({"heads": [{"head": HEAD, "statuses": [status(a, 11)]},
                             {"head": OLDER, "statuses": [status(b, 12)]}], "comments": []},
                  expected="inconsistent receipt order")

    def test_existing_writer_refuses_new_wire_offline(self):
        saved = self.posted(51, T40, publication("hold"), app="claude")
        saved["event"]["comment"]["user"] = {"id": 12, "login": "example"}
        plan = self.witness(saved)
        self.assertEqual(json.loads(self.run_gate(saved["event"], "record", "witness")), None)
        self.run_gate(plan, "record", "check-write", REPO, str(PR), "51", expected="input refused")
        with tempfile.TemporaryDirectory() as scratch:
            stub = Path(scratch) / "gh"
            called = Path(scratch) / "called"
            stub.write_text(f'#!/bin/sh\ntouch "{called}"\nexit 1\n', encoding="utf-8")
            stub.chmod(0o700)
            env = {"PATH": f"{scratch}:/usr/bin:/bin", "GITHUB_REF": "refs/heads/main",
                   "GITHUB_RUN_ATTEMPT": "1", "GITHUB_REPOSITORY": REPO,
                   "RECORD_APP_TOKEN": "offline-fixture", "RECORD_PLAN": json.dumps([plan])}
            result = subprocess.run([ROOT / ".github/scripts/record-write.sh"], cwd=ROOT,
                                    env=env, capture_output=True, text=True, timeout=20)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("word context", result.stderr)
            self.assertFalse(called.exists())


if __name__ == "__main__":
    unittest.main()
