import hashlib
import io
import json
import os
from pathlib import Path
import signal
import subprocess
import tempfile
import sys
import unittest
import zipfile
from contextlib import redirect_stderr, redirect_stdout
from unittest.mock import patch
from urllib.parse import parse_qs, urlsplit

import land_current_review
from land_capture import Runner, owner_capture, publication_capture
from review_receipts import GATE, EvidenceUnavailable, Response, ReviewReceipts
from test_land_capture import OWNER_APP, REVISION, WORKFLOW, owner_event
from test_opening_fixture import SIGNATURE, issue_fixture, mock_verifier, producer_files
from test_review_receipts import (BOT_USER, HEAD, OLD, PREFIX, PR, REPO, REPO_ID, REPOSITORY,
                                  FixtureGitHub, publication)


def capture_archive(name, member, trigger, saved, *, ident, run, registry, revision=REVISION):
    stream = io.BytesIO()
    branch, event_sha = "main", revision
    subject = json.dumps(dict(saved, source={"run_id": run, "revision": revision})).encode()
    with zipfile.ZipFile(stream, "w") as bundle:
        bundle.writestr(member, subject)
        if member == "opening.json":
            head = saved["event"]["pull_request"]["head"]
            branch, event_sha = head["ref"], head["sha"]
            bundle.writestr(SIGNATURE, issue_fixture(registry, subject, REPO, REPO_ID,
                                                     REPOSITORY["owner"]["id"], run, revision))
    archive = stream.getvalue()
    artifact = {"id": ident, "name": name, "expired": False, "size_in_bytes": len(archive),
                "digest": "sha256:" + hashlib.sha256(archive).hexdigest(), "workflow_run": {
                    "id": run, "head_branch": branch, "head_sha": event_sha,
                    "repository_id": REPO_ID, "head_repository_id": REPO_ID}}
    source = dict(id=run, head_branch=branch, head_sha=event_sha, path=WORKFLOW, event=trigger,
                  status="completed", conclusion="success", run_attempt=1, repository=REPOSITORY,
                  head_repository=REPOSITORY)
    return archive, artifact, source


class CurrentReview(unittest.TestCase):
    def setUp(self):
        self.api = FixtureGitHub()
        self.api.current["base"]["sha"] = REVISION
        self.receipts = ReviewReceipts(REPO, REPO_ID, BOT_USER["id"], self.api.get)
        self.archives = {}
        self.registry = {}
        self.gets = {PREFIX: REPOSITORY, f"{PREFIX}/branches/main": {"commit": {"sha": REVISION}}}
        self.gets.update(producer_files(REPO, REVISION))
        self.list_override = None
        self.opening = self.archive(f"land-opening-{PR}", "opening.json", "pull_request_target",
                                    {"event": self.api.opened})

    def archive(self, name, member, trigger, saved):
        ident = len(self.archives) + 50
        run = ident + 60
        archive, artifact, source = capture_archive(name, member, trigger, saved, ident=ident, run=run, registry=self.registry)
        self.archives[ident] = archive
        self.gets[f"{PREFIX}/actions/artifacts/{ident}"] = artifact
        self.gets[f"{PREFIX}/actions/runs/{run}"] = source
        self.gets[name] = artifact
        return ident

    def get(self, route, token):
        self.assertIsNone(token)
        url = urlsplit(route)
        if url.path == f"{PREFIX}/actions/artifacts":
            params = parse_qs(url.query)
            if "name" in params:
                artifact = self.gets.get(params["name"][0])
                rows = [artifact] if artifact is not None else []
                return Response(200, {"total_count": len(rows), "artifacts": rows})
            if self.list_override:
                return self.list_override(params)
            rows = [self.gets[f"{PREFIX}/actions/artifacts/{ident}"] for ident in self.archives]
            return Response(200, {"total_count": len(rows), "artifacts": rows})
        if route in self.gets:
            return Response(200, self.gets[route])
        return self.api.get(route)

    def read(self, *, head=HEAD, base=REVISION, success=True, budget_ms=45_000):
        env = {"LAND_RECEIPT_BOT_ID": str(BOT_USER["id"]), "LAND_OWNER_APP_SLUG": OWNER_APP["slug"],
               "LAND_OWNER_APP_ID": str(OWNER_APP["id"])}
        output = io.BytesIO()
        with (patch.object(sys, "argv", ["land_current_review.py", REPO, str(PR), head, base,
                                         "--archive-budget-ms", str(budget_ms)]),
              patch.dict(os.environ, env, clear=True), mock_verifier(self.registry),
              patch.object(land_current_review, "read_request", self.get),
              patch.object(land_current_review, "download_zip",
                           lambda receipts, ident, limit, token: self.archives[ident]),
              redirect_stdout(io.TextIOWrapper(output, write_through=True)) as out,
              redirect_stderr(io.StringIO()) as err):
            code = land_current_review.main()
            data = out.buffer.getvalue()
        self.assertEqual(code, 0 if success else 1, err.getvalue())
        if success:
            return json.loads(data)
        self.assertEqual(data, b"")

    def assert_consumers_hold(self, expected):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            env = {"PATH": os.environ["PATH"], "HOME": tmp, "GIT_CONFIG_NOSYSTEM": "1",
                   "GIT_ALLOW_PROTOCOL": "file"}

            def run(*args):
                result = subprocess.run(args, cwd=directory, env=env, text=True,
                                        capture_output=True, timeout=10)
                self.assertEqual(result.returncode, 0, result.stderr)
                return result.stdout

            def save(name, value):
                (directory / (name + ".json")).write_text(json.dumps(value))

            run("git", "init", "-q", "-b", "main")
            run("git", "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                "commit", "-qm", "Main", "--allow-empty")
            main = run("git", "rev-parse", "HEAD").strip()
            with (patch.dict(self.api.current["base"], sha=main),
                  patch.dict(self.gets[f"{PREFIX}/branches/main"]["commit"], sha=main)):
                observed = self.read(base=main)
                pull = dict(self.api.current, changed_files=1, body="Review this file.", labels=[],
                            draft=False, merged=False, user={"login": "fixture-builder"})
                save(f"review-before-{PR}", pull)
                save(f"review-after-{PR}", pull)
            files = [{"filename": "ordinary.txt", "status": "modified"}]
            save(f"review-files-{PR}", [files])
            save(f"review-compare-{PR}", {
                "url": f"https://api.github.com/repos/{REPO}/compare/{main}...{HEAD}",
                "base_commit": {"sha": main}, "commits": [{"sha": HEAD}], "files": files,
            })
            save(f"review-observed-{PR}", observed)
            save("main", {"commit": {"sha": main}})
            save("repo", REPOSITORY)
            save("open", [[pull]])
            snapshot = json.loads(run(GATE, "snapshot", tmp))
            self.assertIn(expected, snapshot["notes"][0]["unmet"])
            self.assertFalse(snapshot["prs"][0]["rest"])
            self.assertEqual(snapshot["prs"][0]["words"], [])
            save("open", [pull])
            hook = json.loads(run(GATE, "provenance", "hook", tmp, REPO, "example", main))[str(PR)]
            self.assertEqual(hook["reason"], expected)
            self.assertFalse(hook["eligible"])

    def test_reader_keeps_deleted_adverse_receipt_and_missing_owner_artifact(self):
        event = publication(22, 40, HEAD, "fail")
        self.api.comments = [event["comment"]]
        self.receipts.record(self.api.opened, event, self.api.post)
        self.api.comments = [owner_event(second=45)["comment"]]
        observed = self.read()
        self.assertEqual((observed["pr"], observed["head"], observed["base"]), (PR, HEAD, REVISION))
        self.assertIsNone(observed["owner"])
        fold = self.receipts.fold(self.receipts.opening(self.api.opened), observed["evidence"])
        row, = fold["reviews"]
        self.assertEqual((row["result"], row["review_id"], row["publication"]), ("fail", 22, None))
        self.assertEqual(len(self.api.writes), 1)
        self.assert_consumers_hold("adverse-fail-unresolved")

    def test_current_only_result_survives_final_reread_failure_and_compaction(self):
        for source, result, expected in (("v1", "fail", "fail"), ("v1", "pass", "unknown"),
                                         ("legacy", "hold", "hold")):
            with self.subTest(source=source, result=result):
                self.api.transform_get = lambda route, response: response
                self.api.statuses[HEAD].clear()
                event = publication(22, 40, HEAD, result)
                self.api.comments = [event["comment"]]
                if source == "v1":
                    self.receipts.record(self.api.opened, event, self.api.post)
                else:
                    description = {"a": "fixture-reviewer", "e": "low", "m": "claude-opus-4-6", "r": result}
                    self.api.statuses[HEAD].append({"id": 80, "creator": BOT_USER, "state": "error",
                        "context": "mitos/verdict/claude/fixture-reviewer",
                        "description": json.dumps(description, sort_keys=True, separators=(",", ":")),
                        "url": f"https://api.github.com{PREFIX}/statuses/{HEAD}",
                        "target_url": f"https://github.com/{REPO}/pull/{PR}#issuecomment-22"})
                reads = 0

                def final_read(route, response):
                    nonlocal reads
                    if route == f"{PREFIX}/pulls/{PR}":
                        reads += 1
                        if reads == 3:
                            return Response(503, {})
                    return response

                self.api.transform_get = final_read
                observed = self.read()
                self.assertIsNone(observed["evidence"])
                self.assertIsNone(observed["owner"])
                self.assertEqual(observed["archive_retention"], expected)
                self.api.transform_get = lambda route, response: response
                observed = self.read_compacted()
                self.assertEqual(observed["archive_retention"], expected)
                self.assertIsNone(observed["evidence"])
                self.assertIsNone(observed["owner"])

    def test_publication_archive_requires_original_event_and_authenticated_raw_receipt(self):
        event = publication(22, 40, HEAD, "fail")
        self.api.comments = [event["comment"]]
        acct = REPOSITORY["owner"]
        runner = Runner(REPO, REPO_ID, (acct["login"], acct["id"]), 111, REVISION)
        saved = publication_capture(self.receipts, runner, self.api.opened, self.opening, event, self.api.post)
        self.api.statuses[HEAD].clear()
        self.api.comments.clear()
        status = saved["receipt_status"]
        for change, expected in (({}, "fail"), ({"receipt_status": None}, "unknown"),
                                 ({"receipt_status": dict(status, creator=dict(BOT_USER, id=1))}, "unknown"),
                                 ({"event": publication(22, 40, HEAD, "hold")}, "unknown")):
            with self.subTest(expected=expected, fields=list(change)):
                ident = self.archive(f"land-capture-{PR}-22", "capture.json", "issue_comment", dict(saved, **change))
                observed = self.read()
                self.assertEqual(observed["archive_retention"], expected)
                self.assertIsNone(observed["owner"])
                del self.archives[ident]

    def test_reader_names_original_opening_and_publication_only_with_exact_current_status(self):
        event = publication(22, 40, HEAD, "pass")
        self.api.comments = [event["comment"]]
        acct = REPOSITORY["owner"]
        runner = Runner(REPO, REPO_ID, (acct["login"], acct["id"]), 111, REVISION)
        saved = publication_capture(self.receipts, runner, self.api.opened, self.opening, event, self.api.post)
        ident = self.archive(f"land-capture-{PR}-22", "capture.json", "issue_comment", saved)
        observed = self.read()
        opened = self.api.opened["pull_request"]
        self.assertEqual(observed["opening"], {
            "repository_id": REPO_ID, "pull_id": opened["id"], "artifact_id": self.opening,
            "digest": "sha256:" + hashlib.sha256(self.archives[self.opening]).hexdigest(),
            "created_at": opened["created_at"], "head": OLD})
        status_id = saved["receipt_status"]["id"]
        self.assertEqual(observed["publications"], [{"review_id": 22, "artifact_id": ident,
            "digest": "sha256:" + hashlib.sha256(self.archives[ident]).hexdigest(), "status_id": status_id}])
        self.assertIsNone(observed["owner"])
        self.api.statuses[HEAD][0]["id"] += 1
        observed = self.read()
        self.assertEqual(observed["publications"], [])
        self.assertEqual(observed["archive_retention"], "unknown")
        self.api.statuses[HEAD][0]["id"] = status_id
        self.api.comments.clear()
        self.assertEqual(self.read()["publications"], [])

    def test_later_pass_is_insufficient_to_release_a_retained_hold(self):
        for number, second, outcome in [(22, 40, "hold"), (23, 41, "pass")]:
            event = publication(number, second, HEAD, outcome)
            self.api.comments.append(event["comment"])
            self.receipts.record(self.api.opened, event, self.api.post)
        self.api.comments.pop(0)
        self.assert_consumers_hold("adverse-hold-unresolved")

    def test_ambiguous_publication_status_keeps_the_archived_fail(self):
        event = publication(22, 40, HEAD, "fail")
        self.api.comments = [event["comment"]]
        acct = REPOSITORY["owner"]
        runner = Runner(REPO, REPO_ID, (acct["login"], acct["id"]), 111, REVISION)
        saved = publication_capture(self.receipts, runner, self.api.opened, self.opening, event, self.api.post)
        self.archive(f"land-capture-{PR}-22", "capture.json", "issue_comment", saved)
        self.api.statuses[HEAD].append(dict(self.api.statuses[HEAD][0], id=700))
        observed = self.read()
        self.assertEqual(observed["publications"], [])
        self.assertEqual(observed["archive_retention"], "fail")
        self.api.comments.clear()
        self.assert_consumers_hold("adverse-fail-unresolved")

    def owner_archive(self, event):
        acct = REPOSITORY["owner"]
        runner = Runner(REPO, REPO_ID, (acct["login"], acct["id"]), 111, REVISION)
        return owner_capture(self.receipts, runner, self.api.opened, self.opening, event,
                             (OWNER_APP["slug"], OWNER_APP["id"]))

    def test_hold_with_unknown_head_keeps_the_archived_adverse_receipt(self):
        fail = publication(21, 20, OLD, "fail")
        hold = owner_event("/hold", second=30)
        self.api.comments = [fail["comment"], hold["comment"]]
        self.receipts.record(self.api.opened, fail, self.api.post)
        saved = self.owner_archive(hold)
        self.assertIsNone(saved["head_at_creation"])
        self.archive(f"land-capture-{PR}-23", "capture.json", "issue_comment", saved)
        self.api.statuses[OLD].clear()
        self.api.comments.clear()
        self.assert_consumers_hold("adverse-fail-unresolved")

    def test_capture_requires_a_working_resolver_and_an_observed_fold(self):
        event = owner_event(second=30)
        self.api.comments = [event["comment"]]
        with patch("land_capture.run_gate", side_effect=OSError("resolver unavailable")):
            with self.assertRaises(OSError):
                self.owner_archive(event)
        with patch.object(ReviewReceipts, "fold", side_effect=EvidenceUnavailable("fold unavailable")):
            with self.assertRaisesRegex(EvidenceUnavailable, "fold unavailable"):
                self.owner_archive(event)

    def test_unbound_command_allows_a_later_owner_observation_and_retains_adverse_receipts(self):
        first = owner_event("/land", second=30)
        fail = publication(21, 20, OLD, "fail")
        self.api.comments = [fail["comment"], first["comment"]]
        self.receipts.record(self.api.opened, fail, self.api.post)
        self.archive(f"land-capture-{PR}-23", "capture.json", "issue_comment", self.owner_archive(first))
        self.api.statuses[OLD].clear()
        later = owner_event(second=45)
        later["comment"]["id"] = 24
        self.api.comments = [later["comment"]]
        self.archive(f"land-capture-{PR}-24", "capture.json", "issue_comment", self.owner_archive(later))
        observed = self.read()
        self.assertEqual(observed["owner"]["id"], 24)
        self.assertEqual(observed["archive_retention"], "fail")
        self.assert_consumers_hold("adverse-fail-unresolved")

    def test_only_well_formed_supersession_records_allow_later_commands(self):
        first = owner_event(second=30)
        self.api.comments = [first["comment"]]
        saved = self.owner_archive(first)
        later = owner_event(second=45)
        later["comment"]["id"] = 24
        self.api.comments = [later["comment"]]
        self.archive(f"land-capture-{PR}-24", "capture.json", "issue_comment", self.owner_archive(later))
        unmarked = dict(saved)
        del unmarked["supersession_only"]
        hold = owner_event("/hold", second=30)
        for record, floor in ((saved, "matched"), (unmarked, "unknown"),
                              (dict(saved, head_at_creation=HEAD), "unknown"),
                              (dict(saved, head_at_creation=HEAD, supersession_only=False), "unknown"),
                              (dict(saved, head_at_creation=HEAD, supersession_only=None), "unknown"),
                              (dict(saved, supersession_only=1), "unknown"), (dict(saved, event=hold), "unknown")):
            with self.subTest(head=record["head_at_creation"], marker=repr(record.get("supersession_only")),
                              body=record["event"]["comment"]["body"]):
                ident = self.archive(f"land-capture-{PR}-23", "capture.json", "issue_comment", record)
                observed = self.read()
                self.assertEqual(observed["owner"]["id"], 24)
                self.assertEqual(observed["archive_retention"], floor)
                del self.archives[ident]

    def test_prior_snapshot_retains_original_order_giver_source_and_missing_adverse(self):
        earlier = publication(21, 40, HEAD, "fail")
        same_second = publication(22, 45, HEAD, "pass")
        owner = owner_event(second=45)
        later = publication(24, 45, HEAD, "pass")
        self.api.comments = [x["comment"] for x in (earlier, same_second, owner, later)]
        for review in (later, earlier, same_second):
            self.receipts.record(self.api.opened, review, self.api.post)
        saved = self.owner_archive(owner)
        self.archive(f"land-capture-{PR}-23", "capture.json", "issue_comment", saved)
        self.api.comments.remove(earlier["comment"])
        observed = self.read()["owner"]
        self.assertEqual(observed["receipt_retention"], "matched")
        rows = observed["observed_prior_receipts"]
        self.assertEqual([(row["order"], row["result"]) for row in rows], [(21, "fail"), (22, "pass")])
        self.assertEqual(rows[0]["publisher_id"], earlier["comment"]["user"]["id"])
        self.assertEqual(rows[0]["declared_reviewer"], "reviewer-a")
        self.assertNotIn("reviewer", rows[0])
        self.assertEqual(rows[0]["url"], f"https://github.com/{REPO}/pull/{PR}#issuecomment-21")
        self.assertEqual(rows[0]["head"], HEAD)
        self.assertEqual(rows[0]["body_sha256"], hashlib.sha256(earlier["comment"]["body"].encode()).hexdigest())

        delayed = publication(20, 39, HEAD, "hold")
        self.api.comments.append(delayed["comment"])
        self.receipts.record(self.api.opened, delayed, self.api.post)
        self.assertEqual(self.read()["owner"]["observed_prior_receipts"], rows)
        self.api.statuses[HEAD] = [r for r in self.api.statuses[HEAD] if r["target_url"] != rows[0]["url"]]
        observed = self.read()["owner"]
        self.assertEqual(observed["receipt_retention"], "fail")
        self.assertEqual(observed["observed_prior_receipts"], rows)
        self.assert_consumers_hold("adverse-fail-unresolved")

    def test_unresolved_publication_disappearing_after_owner_capture_keeps_unknown_retention(self):
        pending = publication(21, 40, HEAD, "hold")["comment"]
        owner = owner_event(second=45)
        self.api.comments = [pending, owner["comment"]]
        self.archive(f"land-capture-{PR}-23", "capture.json", "issue_comment", self.owner_archive(owner))
        self.api.comments.remove(pending)
        observed = self.read()["owner"]
        self.assertEqual(observed["receipt_retention"], "unknown")
        self.assertEqual(observed["observed_prior_receipts"], [])
        self.assert_consumers_hold("review-history-unavailable")

    def test_only_the_observed_unchanged_original_owner_command_is_named(self):
        event = owner_event()
        self.api.comments = [event["comment"]]
        name = f"land-capture-{PR}-{event['comment']['id']}"
        saved = self.owner_archive(event)
        ident = self.archive(name, "capture.json", "issue_comment", saved)
        self.assertEqual(self.read()["owner"], {"id": event["comment"]["id"], "body": "/land",
                         "created_at": event["comment"]["created_at"], "head_at_creation": HEAD,
                         "artifact_id": ident, "digest": "sha256:" + hashlib.sha256(self.archives[ident]).hexdigest(),
                         "observed_prior_receipts": [], "receipt_retention": "matched", "observed_tip": HEAD,
                         "observed_legacy_heads": [{"head": HEAD, "statuses": []}, {"head": OLD, "statuses": []}]})
        self.assert_consumers_hold("creation-history-unavailable")
        self.api.comments = [dict(event["comment"], body="/hold")]
        self.assertIsNone(self.read()["owner"])
        self.assert_consumers_hold("review-history-unavailable")
        self.api.comments = [event["comment"]]
        self.archives[ident] += b"changed archive"
        self.assertIsNone(self.read()["owner"])
        self.assertEqual(self.api.writes, [])

    def test_owner_original_without_a_saved_receipt_fold_retains_only_the_owner_evidence(self):
        event = owner_event()
        self.api.comments = [event["comment"]]
        saved = self.owner_archive(event)
        del saved["observed_receipts"]
        self.archive(f"land-capture-{PR}-23", "capture.json", "issue_comment", saved)
        observed = self.read()["owner"]
        self.assertEqual((observed["body"], observed["head_at_creation"]), ("/land", HEAD))
        self.assertIsNone(observed["observed_prior_receipts"])
        self.assertEqual(observed["receipt_retention"], "unknown")
        self.assert_consumers_hold("review-history-unavailable")

    def test_archived_owner_failure_survives_a_newer_command_deletion_and_current_read_failure(self):
        fail = publication(21, 39, HEAD, "fail")
        first = owner_event(second=40)
        self.api.comments = [fail["comment"], first["comment"]]
        self.receipts.record(self.api.opened, fail, self.api.post)
        self.archive(f"land-capture-{PR}-23", "capture.json", "issue_comment", self.owner_archive(first))
        self.api.statuses[HEAD].clear()
        second = owner_event(second=45)
        second["comment"]["id"] = 26
        self.api.comments = [second["comment"]]
        ident = self.archive(f"land-capture-{PR}-26", "capture.json", "issue_comment", self.owner_archive(second))
        self.assertEqual(self.read()["archive_retention"], "fail")
        self.assertEqual(self.read()["owner"]["id"], 26)
        compact = self.read_compacted()
        self.assertEqual(compact["archive_retention"], "fail")
        self.assertIsNone(compact["evidence"])
        self.assertIsNone(compact["owner"])
        self.gets[f"{PREFIX}/actions/artifacts/{ident}"]["expired"] = True
        self.api.transform_get = lambda route, response: Response(503, {}) if "/statuses?" in route else response
        observed = self.read()
        self.assertIsNone(observed["owner"])
        self.assertIsNone(observed["evidence"])
        self.assertEqual(observed["archive_retention"], "fail")
        self.assert_consumers_hold("adverse-fail-unresolved")

    def read_compacted(self):
        encoder = land_current_review.encode

        class Oversized:
            def __len__(self):
                return land_current_review.INPUT_LIMIT + 1

        with patch.object(land_current_review, "encode", lambda data: (
                Oversized() if data["evidence"] is not None else encoder(data))):
            return self.read()

    def test_later_page_and_failed_page_keep_partial_adverse_evidence(self):
        owner = owner_event(second=45)
        fail = publication(22, 40, HEAD, "hold")
        self.api.comments = [fail["comment"], owner["comment"]]
        self.receipts.record(self.api.opened, fail, self.api.post)
        ident = self.archive(f"land-capture-{PR}-23", "capture.json", "issue_comment", self.owner_archive(owner))
        self.api.comments.clear()
        self.api.statuses[HEAD].clear()
        row = self.gets[f"{PREFIX}/actions/artifacts/{ident}"]
        next_link = f'<https://api.github.com{PREFIX}/actions/artifacts?per_page=100&page=2>; rel="next"'
        other = {"id": 300, "name": "unrelated", "expired": False}
        for starting, following, expected in (([other], [row], "hold"), ([row], None, "hold"), ([other], None, "unknown")):
            with self.subTest(expected=expected, name=starting[0]["name"]):
                def listing(params):
                    if params.get("page") == ["2"]:
                        return Response(200, {"total_count": 2, "artifacts": following}) if following else Response(503, {})
                    return Response(200, {"total_count": 2, "artifacts": starting}, next_link)
                self.list_override = listing
                self.assertEqual(self.read()["archive_retention"], expected)

    def test_archive_deadline_keeps_only_the_adverse_already_read(self):
        owner = owner_event(second=45)
        fail = publication(22, 40, HEAD, "fail")
        self.api.comments = [fail["comment"], owner["comment"]]
        self.receipts.record(self.api.opened, fail, self.api.post)
        ident = self.archive(f"land-capture-{PR}-23", "capture.json", "issue_comment", self.owner_archive(owner))
        self.api.comments.clear()
        self.api.statuses[HEAD].clear()
        row = self.gets[f"{PREFIX}/actions/artifacts/{ident}"]
        next_link = f'<https://api.github.com{PREFIX}/actions/artifacts?per_page=100&page=2>; rel="next"'
        for prior, expected in ((False, "unknown"), (True, "fail")):
            with self.subTest(prior=prior):
                def listing(params):
                    if not prior or params.get("page") == ["2"]:
                        signal.raise_signal(signal.SIGALRM)
                    return Response(200, {"total_count": 2, "artifacts": [row]}, next_link)
                self.list_override = listing
                self.assertEqual(self.read(budget_ms=2000)["archive_retention"], expected)

    def test_legacy_archive_needs_the_original_writer_and_exact_observed_head_scope(self):
        event = owner_event()
        self.api.comments = [event["comment"]]
        saved = self.owner_archive(event)
        for index, (label, changed) in enumerate((("old capture", {"observed_legacy_heads": None}),
                               ("other writer", {"receipt_bot_id": BOT_USER["id"] + 1}),
                               ("missing head", {"observed_legacy_heads": saved["observed_legacy_heads"][:1]}))):
            with self.subTest(label=label):
                comment_id = 23 + index
                event["comment"]["id"] = comment_id
                self.archive(f"land-capture-{PR}-{comment_id}", "capture.json", "issue_comment", dict(saved, **changed))
                self.assertIsNone(self.read()["owner"]["observed_legacy_heads"])

    def test_owner_capture_requires_its_opening_and_supported_history(self):
        other = FixtureGitHub(pr=PR + 1)
        other_opening = self.archive(f"land-opening-{PR + 1}", "opening.json", "pull_request_target",
                                     {"event": other.opened})
        for comment_id, opening_id, history, head in [
                (41, other_opening, None, HEAD), (42, self.opening, [], HEAD), (43, self.opening, None, None)]:
            with self.subTest(opening_id=opening_id, history=history, head=head):
                event = owner_event(second=comment_id)
                event["comment"]["id"] = comment_id
                self.api.comments.append(event["comment"])
                self.archive(f"land-capture-{PR}-{comment_id}", "capture.json", "issue_comment",
                             {"version": 1, "opening_artifact_id": opening_id, "event": event,
                              "head_at_creation": head, "review_history_at_creation": history})
                self.assertIsNone(self.read()["owner"])
                self.assert_consumers_hold("review-history-unavailable")
        self.assertEqual(self.api.writes, [])

    def test_owner_hold_and_new_explicit_command_retain_original_coordinates(self):
        passed = publication(22, 40, HEAD, "pass")
        self.api.comments = [passed["comment"]]
        self.receipts.record(self.api.opened, passed, self.api.post)
        for comment_id, second, body, expected in [
            (23, 41, "/hold", "owner-hold"),
            (24, 42, f"/land {HEAD} 22", "creation-history-unavailable"),
            (25, 43, "/land", "creation-history-unavailable"),
            (26, 44, f"/land {OLD} 22", "owner-command-stale-head"),
        ]:
            with self.subTest(comment_id=comment_id):
                event = owner_event(body=body, second=second)
                event["comment"]["id"] = comment_id
                self.api.comments.append(event["comment"])
                self.archive(f"land-capture-{PR}-{comment_id}", "capture.json", "issue_comment",
                             self.owner_archive(event))
                observed = self.read()["owner"]
                self.assertEqual((observed["id"], observed["body"], observed["created_at"], observed["head_at_creation"]),
                                 (comment_id, body, event["comment"]["created_at"], HEAD))
                self.assertEqual(observed["receipt_retention"], "matched")
                self.assertEqual([row["review_id"] for row in observed["observed_prior_receipts"]], [22])
                self.assert_consumers_hold(expected)

    def test_requires_available_opening_and_exact_current_head_and_base(self):
        self.read(head=OLD, success=False)
        self.read(base=OLD, success=False)
        self.api.current["base"]["ref"] = "next"
        self.read(success=False)
        self.api.current["base"]["ref"] = "main"
        self.gets[f"land-opening-{PR}"]["expired"] = True
        self.read(success=False)
        self.assertEqual(self.api.writes, [])

    def test_reported_base_must_be_a_well_formed_stable_sha_during_receipt_reads(self):
        for sha in (None, "", "a" * 7, "g" * 40, "0" * 40):
            with self.subTest(sha=sha), patch.dict(self.api.current["base"], sha=sha):
                self.read(success=False)
        self.api.current["base"]["sha"] = OLD
        for key, changed in (("sha", REVISION), ("ref", "next")):
            reads = 0

            def change_middle_read(route, response):
                nonlocal reads
                if route == f"{PREFIX}/pulls/{PR}":
                    reads += 1
                    if reads == 2:
                        response.body["base"][key] = changed
                return response

            with self.subTest(key=key):
                self.api.transform_get = change_middle_read
                self.read(success=False)

    def test_delayed_receipt_and_base_movement_during_collection(self):
        self.api.comments = [publication(22, 40, HEAD, "hold")["comment"]]
        observed = self.read()
        fold = self.receipts.fold(self.receipts.opening(self.api.opened), observed["evidence"])
        self.assertEqual((fold["reviews"], fold["unreceipted"]), ([], [22]))
        self.assert_consumers_hold("review-receipt-pending")

        def move_base(route, response):
            if route == f"{PREFIX}/pulls/{PR}":
                self.api.current["base"]["sha"] = OLD
            return response

        self.api.transform_get = move_base
        self.read(success=False)
        self.assertEqual(self.api.writes, [])


if __name__ == "__main__":
    unittest.main()
