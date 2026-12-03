import base64
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
import zipfile
from contextlib import nullcontext
from pathlib import Path
from unittest.mock import patch

from test_opening_fixture import PRODUCER, SIGNATURE, issue_fixture, producer_files
from test_review_receipts import (API, BOT_USER, HEAD, OLD, PREFIX, PR, REPO, REPO_ID, REPOSITORY,
                                  FixtureGitHub, Response, at, publication, push)


ENTRY = Path(__file__).with_name("land_capture.py")
WORKFLOW = ".github/workflows/record.yml"
REVISION = "d" * 40
OWNER = dict(REPOSITORY["owner"], type="User")
OWNER_APP = {"slug": "owner-channel-fixture", "id": 72}
ARTIFACT = 91
OPEN_RUN = 90
OPENING_LIMIT = 2 * 1024 * 1024
READ = "fixture-read"
WRITE = "fixture-status-write"


def fixture_gh(directory):
    state_path = directory / "state.json"
    state = json.loads(state_path.read_bytes())
    api = FixtureGitHub()
    api.activity = state["activity"]
    api.comments = state["comments"]
    api.statuses = state["statuses"]
    method = sys.argv[sys.argv.index("--method") + 1]
    route = "/" + sys.argv[sys.argv.index("Cache-Control: no-cache") + 1]
    assert sys.argv[sys.argv.index("--hostname") + 1] == "github.com"
    assert os.environ["GH_TOKEN"] == {"GET": READ, "POST": WRITE}[method]
    assert "RECORD_APP_TOKEN" not in os.environ
    with (directory / "calls.jsonl").open("a") as stream:
        print(json.dumps([method, route]), file=stream)
    if route == f"{PREFIX}/actions/artifacts/{ARTIFACT}/zip":
        assert "--include" not in sys.argv
        sys.stdout.buffer.write((directory / "opening.zip").read_bytes())
        return
    if method == "POST":
        response = api.post(route, json.load(sys.stdin))
        if not state.get("hide_receipt"):
            state["statuses"] = api.statuses
            state_path.write_text(json.dumps(state))
    elif route == f"{PREFIX}/actions/artifacts?name=land-opening-{PR}&per_page=2":
        rows = state.get("listing", [state["artifact"]])
        response = Response(200, {"total_count": len(rows), "artifacts": rows})
    elif route == f"{PREFIX}/actions/artifacts/{ARTIFACT}":
        response = Response(200, state["artifact"])
    elif route == f"{PREFIX}/actions/runs/{OPEN_RUN}":
        response = Response(200, state["run"])
    elif route in state["producer_files"]:
        response = Response(200, state["producer_files"][route])
    elif state.get("unread_comment_page") and "page=2" in route and "/comments?" in route:
        response = Response(503, {})
    else:
        response = api.get(route)

    lines = [f"HTTP/2.0 {response.status} Fixture", "Content-Type: application/json"]
    if response.link:
        lines.append(f"Link: {response.link}")
    sys.stdout.buffer.write(("\r\n".join(lines) + "\r\n\r\n").encode() +
                            json.dumps(response.body).encode())


def owner_event(body="/land", second=40):
    comment = {"id": 23, "body": body, "user": OWNER, "created_at": at(second), "updated_at": at(second),
               "issue_url": f"{API}{PREFIX}/issues/{PR}", "performed_via_github_app": OWNER_APP}
    return {"action": "created", "issue": {"number": PR, "pull_request": {"url": f"{API}{PREFIX}/pulls/{PR}"}},
            "repository": REPOSITORY, "sender": OWNER, "comment": comment}


class WorkflowCapture(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.directory = Path(temp.name)
        self.event = self.directory / "event.json"
        self.opening = self.directory / "opening.json"
        self.archive = self.directory / "opening.zip"
        self.output = self.directory / "capture.json"
        self.state_path = self.directory / "state.json"
        gh = self.directory / "gh"
        gh.write_text(f"#!{sys.executable} -B\nimport sys\nfrom pathlib import Path\n"
                      f"sys.path.insert(0, {str(ENTRY.parent)!r})\n"
                      "from test_land_capture import fixture_gh\nfixture_gh(Path(__file__).parent)\n")
        gh.chmod(0o700)
        self.env = {
            "PATH": str(self.directory), "GITHUB_REPOSITORY": REPO, "GITHUB_REPOSITORY_ID": str(REPO_ID),
            "GITHUB_REPOSITORY_OWNER": OWNER["login"], "GITHUB_REPOSITORY_OWNER_ID": str(OWNER["id"]),
            "GITHUB_SHA": REVISION, "GITHUB_WORKFLOW_SHA": REVISION, "GITHUB_REF": "refs/heads/main",
            "GITHUB_WORKFLOW_REF": f"{REPO}/{WORKFLOW}@refs/heads/main",
            "GITHUB_RUN_ATTEMPT": "1", "GITHUB_EVENT_PATH": str(self.event),
            "LAND_RECEIPT_BOT_ID": str(BOT_USER["id"]), "GH_TOKEN": READ, "RECORD_APP_TOKEN": WRITE,
            "LAND_OWNER_APP_SLUG": OWNER_APP["slug"], "LAND_OWNER_APP_ID": str(OWNER_APP["id"]),
        }
        self.registry = {}
        self.registry_path = self.directory / "verified.json"
        self.github = FixtureGitHub()
        head = self.github.opened["pull_request"]["head"]
        self.assert_success(self.invoke("opening", self.github.opened, producer=True))
        self.state = {
            "artifact": {"id": ARTIFACT, "name": f"land-opening-{PR}", "expired": False,
                         "workflow_run": {"id": OPEN_RUN, "repository_id": REPO_ID, "head_repository_id": REPO_ID,
                                          "head_branch": head["ref"], "head_sha": head["sha"]}},
            "run": {"id": OPEN_RUN, "run_attempt": 1, "path": WORKFLOW, "event": "pull_request_target",
                    "head_branch": head["ref"], "head_sha": head["sha"], "status": "completed", "conclusion": "success",
                    "repository": REPOSITORY, "head_repository": REPOSITORY},
            "producer_files": producer_files(REPO, REVISION),
            "activity": self.github.activity, "statuses": self.github.statuses, "comments": [],
        }

        self.package_opening()

    def package_opening(self, *, unsigned=False, signed_bytes=None):
        with zipfile.ZipFile(self.archive, "w") as bundle:
            bundle.write(self.opening, self.opening.name)
            if not unsigned:
                subject = self.opening.read_bytes() if signed_bytes is None else signed_bytes
                signature = issue_fixture(self.registry, subject, REPO, REPO_ID, OWNER["id"], OPEN_RUN, REVISION)
                bundle.writestr(SIGNATURE, signature)
        self.registry_path.write_text(json.dumps(self.registry))
        self.state["artifact"]["size_in_bytes"] = self.archive.stat().st_size
        self.state["artifact"]["digest"] = "sha256:" + hashlib.sha256(self.archive.read_bytes()).hexdigest()

    def invoke(self, mode, event, *, artifact_id=ARTIFACT, producer=False, **overrides):
        self.event.write_text(json.dumps(event))
        env = dict(self.env, GITHUB_EVENT_NAME="pull_request_target" if mode == "opening" else "issue_comment",
                   GITHUB_RUN_ID=str(OPEN_RUN if mode == "opening" else 92))
        env.update(overrides)
        args = [self.opening] if mode == "opening" else [str(artifact_id), self.archive, self.output]
        if mode == "created":
            args = [self.output]
        if producer:
            command = [ENTRY.with_name("record_opening.py"), *args]
        elif mode == "opening":
            command = [ENTRY, mode, *args]
        else:
            command = [ENTRY.with_name("test_opening_fixture.py"), self.registry_path, ENTRY, mode, *args]
        return subprocess.run([sys.executable, "-IB", *command], env=env,
                              text=True, capture_output=True, timeout=30)

    def assert_success(self, result):
        self.assertEqual(result.returncode, 0, result.stderr)

    def assert_refused(self, result, reason):
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn(reason, result.stderr)

    def save_state(self):
        self.state_path.write_text(json.dumps(self.state))

    def calls(self):
        path = self.directory / "calls.jsonl"
        return [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []

    def capture_review(self, event):
        self.state["comments"] = [event["comment"]]
        self.save_state()
        self.assert_success(self.invoke("review", event))
        return json.loads(self.output.read_bytes())

    def test_original_opening_only_and_immutable(self):
        original = self.opening.read_bytes()
        self.assert_success(self.invoke("opening", self.github.opened))
        for override in ({"GITHUB_RUN_ATTEMPT": "2"}, {"GITHUB_WORKFLOW_SHA": HEAD},
                         {"GITHUB_WORKFLOW_REF": f"{REPO}/{WORKFLOW}@refs/heads/other"}):
            with self.subTest(override=override):
                self.assert_refused(self.invoke("opening", self.github.opened, **override),
                                    "unexpected workflow provenance")
        self.assert_refused(self.invoke("opening", self.github.opened, GITHUB_REPOSITORY_ID="43"),
                            "unexpected event repository or owner")
        self.assert_refused(self.invoke("opening", dict(self.github.opened, action="reopened")),
                            "wrong PR opening event")
        self.assert_refused(self.invoke("opening", self.github.opened, GITHUB_RUN_ID="105"),
                            "capture already exists")
        self.assertEqual(self.opening.read_bytes(), original)
        self.assertEqual(self.calls(), [])

    def test_opening_producer_requires_the_original_runner_and_pull_coordinates(self):
        opened = json.loads(self.opening.read_bytes())["event"]
        self.opening.unlink()
        for key, value in (("GITHUB_EVENT_NAME", "pull_request"), ("GITHUB_REF", "refs/heads/topic"),
                           ("GITHUB_REPOSITORY_OWNER", "other-owner")):
            with self.subTest(key=key):
                self.assert_refused(self.invoke("opening", opened, producer=True, **{key: value}),
                                    "unexpected workflow provenance")
                self.assertFalse(self.opening.exists())
        pull = opened["pull_request"]
        other_repo = dict(REPOSITORY, id=REPO_ID + 1)
        for label, fields, changes, reason in (
                ("owner login", opened["repository"]["owner"], {"login": "other-owner"}, "event repository or owner"),
                ("number", opened, {"number": PR + 1}, "wrong PR opening coordinates"),
                ("base repo", pull["base"], {"repo": other_repo}, "wrong PR opening coordinates"),
                ("head repo", pull["head"], {"repo": other_repo}, "wrong PR opening coordinates"),
                ("zero head", pull["head"], {"sha": "0" * 40}, "wrong PR opening coordinates")):
            with self.subTest(field=label), patch.dict(fields, changes):
                self.assert_refused(self.invoke("opening", opened, producer=True), reason)
                self.assertFalse(self.opening.exists())
        self.assertEqual(self.calls(), [])

    def test_opening_archive_round_trip_at_serialized_limit(self):
        opening = dict(self.github.opened, pull_request=dict(self.github.opened["pull_request"], body=""))
        self.opening.unlink()
        self.assert_success(self.invoke("opening", opening))
        extra = OPENING_LIMIT - self.opening.stat().st_size
        self.opening.unlink()
        opening["pull_request"]["body"] = "x" * extra
        self.assert_success(self.invoke("opening", opening))
        self.assertEqual(self.opening.stat().st_size, OPENING_LIMIT)
        self.package_opening()
        event = owner_event()
        self.state["comments"] = [event["comment"]]
        self.save_state()
        self.assert_success(self.invoke("owner", event))
        self.assertEqual(json.loads(self.output.read_bytes())["head_at_creation"], HEAD)

        self.opening.unlink()
        opening["pull_request"]["body"] += "x"
        self.assert_refused(self.invoke("opening", opening), "capture output exceeds size bound")
        self.assertFalse(self.opening.exists())

    def test_owner_resolves_supported_creation_and_merge_activity(self):
        self.state["activity"] = [push(6, 30, OLD, HEAD, "pr_merge"),
                                  push(5, 2, "0" * 40, OLD, "branch_creation")]
        for second, head in ((25, OLD), (40, HEAD)):
            with self.subTest(second=second):
                event = owner_event(second=second)
                self.state["comments"] = [event["comment"]]
                self.save_state()
                self.assert_success(self.invoke("owner", event))
                self.assertEqual(json.loads(self.output.read_bytes())["head_at_creation"], head)
                self.output.unlink()

    def test_exact_review_receipt_is_read_back_before_output(self):
        event = publication(20, 20, OLD, "fail")
        result = self.capture_review(event)
        row, = result["reviews"]
        self.assertEqual((row["review_id"], row["head"], row["result"]), (20, OLD, "fail"))
        calls = self.calls()
        post = ["POST", f"{PREFIX}/statuses/{OLD}"]
        self.assertEqual(calls.count(post), 1)
        self.assertTrue(any(method == "GET" and f"/commits/{OLD}/statuses?" in route
                            for method, route in calls[calls.index(post) + 1:]))
        self.assert_success(self.invoke("review", event))
        self.assertEqual(self.calls().count(post), 1)

    def test_created_uses_original_archive_and_preserves_original_review(self):
        event = publication(20, 20, OLD, "hold")
        self.state["comments"] = [event["comment"]]
        self.save_state()
        self.assert_success(self.invoke("created", event))
        saved = json.loads(self.output.read_bytes())
        self.assertEqual(saved["event"], event)
        self.assertEqual(saved["opening_artifact_id"], ARTIFACT)
        self.assertEqual(saved["observed_receipts"]["reviews"][0]["result"], "hold")
        status = saved["receipt_status"]
        self.assertEqual(status["creator"], {"login": BOT_USER["login"], "id": BOT_USER["id"]})
        self.assertGreater(status["id"], 0)
        self.assertEqual(status["target_url"], f"https://github.com/{REPO}/pull/{PR}#issuecomment-20")
        self.assertIn(["GET", f"{PREFIX}/actions/artifacts/{ARTIFACT}/zip"], self.calls())
        self.assert_success(self.invoke("created", event))
        self.assertEqual(sum(method == "POST" for method, _ in self.calls()), 1)

    def test_created_owner_and_ambiguous_or_late_opening(self):
        event = owner_event()
        self.state["comments"] = [event["comment"]]
        for rows in ([], [self.state["artifact"]] * 2):
            with self.subTest(count=len(rows)):
                self.state["listing"] = rows
                self.save_state()
                self.assert_refused(self.invoke("created", event), "missing or ambiguous capture artifact")
                self.assertFalse(self.output.exists())
        del self.state["listing"]
        self.save_state()
        self.assert_success(self.invoke("created", event))
        saved = json.loads(self.output.read_bytes())
        self.assertEqual(saved["event"], event)
        self.assertIsNone(saved["review_history_at_creation"])
        self.assertFalse(any(method == "POST" for method, _ in self.calls()))

    def test_explicit_archive_must_be_the_unique_opening_for_the_pr(self):
        original = self.state["artifact"]
        other = dict(original, id=ARTIFACT + 1)
        for mode, event in (("owner", owner_event("/hold")), ("review", publication(20, 20, OLD, "hold"))):
            self.state["comments"] = [event["comment"]]
            for rows, supplied_id, reason in (
                    ([], ARTIFACT, "missing or ambiguous capture artifact"),
                    ([original, other], ARTIFACT, "missing or ambiguous capture artifact"),
                    ([other], ARTIFACT, "opening artifact ID differs from listing"),
                    ([original], other["id"], "opening artifact ID differs from listing")):
                with self.subTest(mode=mode, listed=[row["id"] for row in rows], supplied=supplied_id):
                    self.state["listing"] = rows
                    self.save_state()
                    self.assert_refused(self.invoke(mode, event, artifact_id=supplied_id), reason)
                    self.assertFalse(self.output.exists())
        self.assertFalse(any(method == "POST" for method, _ in self.calls()))

    def test_pr_head_metadata_without_workflow_revision_proof_holds(self):
        event = publication(20, 20, OLD, "hold")
        self.package_opening(unsigned=True)
        self.state["comments"] = [event["comment"]]
        self.save_state()
        result = self.invoke("created", event)
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn("Land capture refused:", result.stderr)
        self.assertIn(["GET", f"{PREFIX}/actions/runs/{OPEN_RUN}"], self.calls())
        self.assertFalse(self.output.exists())
        self.assertFalse(any(method == "POST" for method, _ in self.calls()))

    def test_signed_bytes_must_match_even_when_zip_and_opening_metadata_agree(self):
        event = owner_event("/hold")
        self.state["comments"] = [event["comment"]]
        original = self.opening.read_bytes()
        self.opening.write_bytes(original + b" ")
        self.package_opening(signed_bytes=original)
        self.save_state()
        self.assert_refused(self.invoke("created", event), "unverified fixture opening")
        self.assertFalse(self.output.exists())

    def test_producer_files_at_the_signed_revision_must_match_the_reviewed_bytes(self):
        event = publication(20, 20, OLD, "hold")
        self.state["comments"] = [event["comment"]]
        for path in (WORKFLOW, PRODUCER):
            with self.subTest(path=path):
                route = f"{PREFIX}/contents/{path}?ref={REVISION}"
                file = self.state["producer_files"][route]
                data = base64.b64decode(file["content"])
                changed = base64.b64encode(b" " + data[1:]).decode()
                original = file["content"]
                file["content"] = changed
                self.save_state()
                self.assert_refused(self.invoke("created", event), "opening producer differs")
                self.assertIn(["GET", route], self.calls())
                self.assertFalse(self.output.exists())
                file["content"] = original
        self.assertFalse(any(method == "POST" for method, _ in self.calls()))

    def test_signed_opening_and_rest_run_must_name_the_same_pr_head_and_branch(self):
        event = owner_event("/hold")
        self.state["comments"] = [event["comment"]]
        run, artifact = self.state["run"], self.state["artifact"]["workflow_run"]
        for key, other in (("head_branch", "fixture/other"), ("head_sha", HEAD)):
            with self.subTest(key=key):
                original = run[key]
                run[key] = artifact[key] = other
                self.save_state()
                self.assert_refused(self.invoke("created", event), "untrusted original pull coordinates")
                self.assertFalse(self.output.exists())
                run[key] = artifact[key] = original

    def assert_opening_holds(self, event, reason):
        self.state["comments"] = [event["comment"]]
        self.save_state()
        self.assert_refused(self.invoke("created", event), reason)
        self.assertFalse(self.output.exists())
        self.assertFalse(any(method == "POST" for method, _ in self.calls()))

    def test_artifact_run_branch_and_producer_file_metadata_are_independently_checked(self):
        event = publication(20, 20, OLD, "hold")
        for name, source in (("run", self.state["run"]), ("artifact", self.state["artifact"]["workflow_run"])):
            with self.subTest(source=name), patch.dict(source, head_branch="fixture/other"):
                self.assert_opening_holds(event, "untrusted capture artifact source")
        file = self.state["producer_files"][f"{PREFIX}/contents/{PRODUCER}?ref={REVISION}"]
        for key, wrong in (("path", WORKFLOW), ("type", "dir"), ("size", file["size"] + 1),
                           ("size", float(file["size"])), ("encoding", "utf-8")):
            with self.subTest(key=key, value=wrong), patch.dict(file, {key: wrong}):
                self.assert_opening_holds(event, "opening producer differs from audited code")

    def test_opening_zip_requires_unique_members_within_their_limits(self):
        event = publication(20, 20, OLD, "hold")
        with zipfile.ZipFile(self.archive) as archive:
            members = [(name, archive.read(name)) for name in (self.opening.name, SIGNATURE)]
        oversized = [members[0], (SIGNATURE, b"x" * (256 * 1024 + 1))]
        for label, entries, compression in (("duplicate", members + [members[1]], zipfile.ZIP_STORED),
                                            ("oversize", oversized, zipfile.ZIP_STORED),
                                            ("compression", members, zipfile.ZIP_BZIP2)):
            with self.subTest(archive=label):
                warning = self.assertWarnsRegex(UserWarning, "Duplicate name") if label == "duplicate" else nullcontext()
                with warning, zipfile.ZipFile(self.archive, "w", compression) as archive:
                    for name, value in entries:
                        archive.writestr(name, value)
                data = self.archive.read_bytes()
                self.state["artifact"].update(size_in_bytes=len(data), digest="sha256:" + hashlib.sha256(data).hexdigest())
                self.assert_opening_holds(event, "invalid capture artifact contents")

    def test_signed_opening_matches_the_requested_pr_owner_and_current_pull_identity(self):
        saved = json.loads(self.opening.read_bytes())
        opening = saved["event"]
        pull = opening["pull_request"]
        owner = opening["repository"]["owner"]
        event = publication(20, 20, OLD, "hold")
        for field, record, change, event_change, reason in (
                ("number", pull, {"number": PR + 1}, {"number": PR + 1}, "untrusted original pull coordinates"),
                ("owner", owner, {"id": OWNER["id"] + 1}, {}, "untrusted original pull coordinates"),
                ("id", pull, {"id": pull["id"] + 1}, {}, "PR opening binding changed"),
                ("created_at", pull, {"created_at": at(9)}, {}, "PR opening binding changed")):
            with self.subTest(field=field), patch.dict(opening, event_change), patch.dict(record, change):
                self.opening.write_text(json.dumps(saved))
                self.package_opening()
                self.assert_opening_holds(event, reason)

    def test_non_main_original_remains_ineligible_after_retarget(self):
        original = json.loads(self.opening.read_bytes())
        original["event"]["pull_request"]["base"]["ref"] = "release"
        self.assert_refused(self.invoke("opening", original["event"]), "wrong PR opening coordinates")
        self.opening.write_text(json.dumps(original))
        self.package_opening()
        event = owner_event("/hold")
        self.state["comments"] = [event["comment"]]
        self.save_state()
        self.assert_refused(self.invoke("created", event), "untrusted original pull coordinates")
        self.assertFalse(self.output.exists())

    def test_created_rejects_wrong_archived_revision_and_reopened_event(self):
        event = publication(20, 20, OLD, "hold")
        self.state["comments"] = [event["comment"]]
        original = self.opening.read_bytes()
        for section, key, value, reason in (
                ("source", "revision", OLD, "capture source mismatch"),
                ("event", "action", "reopened", "wrong PR opening event")):
            with self.subTest(section=section):
                saved = json.loads(original)
                saved[section][key] = value
                self.opening.write_text(json.dumps(saved))
                self.package_opening()
                self.save_state()
                self.assert_refused(self.invoke("created", event), reason)
                self.assertFalse(self.output.exists())
        self.assertFalse(any(method == "POST" for method, _ in self.calls()))

    def test_created_rejects_repacked_opening_and_retains_exact_owner_hold(self):
        event = owner_event("/hold")
        self.state["comments"] = [event["comment"]]
        self.save_state()
        original = self.archive.read_bytes()
        with zipfile.ZipFile(self.archive, "w", compression=zipfile.ZIP_DEFLATED) as rebuilt:
            rebuilt.write(self.opening, self.opening.name)
        self.assert_refused(self.invoke("created", event), "capture artifact size mismatch")
        self.state["artifact"]["size_in_bytes"] = self.archive.stat().st_size
        self.save_state()
        self.assert_refused(self.invoke("created", event), "capture artifact digest mismatch")
        self.assertFalse(self.output.exists())
        self.archive.write_bytes(original)
        self.state["artifact"]["size_in_bytes"] = len(original)
        self.save_state()
        self.assert_success(self.invoke("created", event))
        self.assertEqual(json.loads(self.output.read_bytes())["event"], event)
        self.assertFalse(any(method == "POST" for method, _ in self.calls()))

    def test_missing_readback_does_not_release_receipt_evidence(self):
        event = publication(20, 20, OLD, "hold")
        self.state.update(comments=[event["comment"]], hide_receipt=True)
        self.save_state()
        self.assert_refused(self.invoke("review", event), "receipt absent from status readback")
        self.assertFalse(self.output.exists())

    def test_artifact_digest_and_run_provenance_checked_before_write(self):
        event = publication(20, 20, OLD, "hold")
        self.state["listing"] = [dict(self.state["artifact"])]
        for obj, key, invalid in ((self.state["run"], "event", "issue_comment"),
                                  (self.state["run"], "path", ".github/workflows/ci.yml"),
                                  (self.state["run"], "run_attempt", 2),
                                  (self.state["artifact"], "expired", True),
                                  (self.state["artifact"]["workflow_run"], "head_sha", HEAD)):
            with self.subTest(key=key, invalid=invalid):
                original = obj[key]
                obj[key] = invalid
                self.save_state()
                self.assert_refused(self.invoke("review", event), "untrusted capture artifact source")
                obj[key] = original
        self.state["artifact"]["size_in_bytes"] = self.archive.stat().st_size
        self.state["artifact"]["digest"] = "sha256:" + "e" * 64
        self.save_state()
        self.assert_refused(self.invoke("review", event), "capture artifact digest mismatch")
        self.assertFalse(self.output.exists())
        self.assertFalse(any(method == "POST" for method, _ in self.calls()))

    def test_owner_evidence_survives_retry_without_claiming_creation_history(self):
        prior = publication(20, 20, OLD, "hold")
        legacy = {"context": "mitos/word/hold", "state": "error", "description": "{}", "id": 15,
                  "creator": {"id": BOT_USER["id"], "login": BOT_USER["login"]},
                  "url": f"{API}{PREFIX}/statuses/{OLD}",
                  "target_url": f"https://github.com/{REPO}/pull/{PR}#issuecomment-18"}
        self.state["statuses"][OLD] = [legacy, dict(legacy, context="unrelated", id=14)]
        self.capture_review(prior)
        self.state = json.loads(self.state_path.read_bytes())
        self.output.unlink()
        event = owner_event(f"/land {OLD} 20", second=25)
        self.state["comments"] += [event["comment"]]
        self.save_state()
        self.assert_success(self.invoke("owner", event))
        first = self.output.read_bytes()
        saved = json.loads(first)
        self.assertEqual(saved["event"], event)
        self.assertEqual((saved["opening_artifact_id"], saved["head_at_creation"], saved["observed_tip"]),
                         (ARTIFACT, OLD, HEAD))
        self.assertEqual(saved["observed_activity"], self.state["activity"])
        self.assertEqual(saved["receipt_bot_id"], BOT_USER["id"])
        self.assertEqual(saved["observed_legacy_heads"],
                         [{"head": HEAD, "statuses": []}, {"head": OLD, "statuses": [legacy]}])
        row, = saved["observed_receipts"]["reviews"]
        self.assertEqual((row["review_id"], row["order"], row["head"], row["result"]), (20, 20, OLD, "hold"))
        self.assertEqual(row["publisher_id"], prior["comment"]["user"]["id"])
        self.assertEqual(row["body_sha256"], hashlib.sha256(prior["comment"]["body"].encode()).hexdigest())
        self.assertIsNone(saved["review_history_at_creation"])
        self.assert_success(self.invoke("owner", event))
        self.state["comments"].remove(prior["comment"])
        self.save_state()
        self.assert_refused(self.invoke("owner", event), "capture already exists")
        self.assertEqual(self.output.read_bytes(), first)
        self.assertEqual(sum(method == "POST" for method, _ in self.calls()), 1)

    def test_owner_channel_and_complete_observation_required(self):
        event = owner_event()
        self.state["comments"] = [publication(20, 20, OLD, "pass")["comment"], event["comment"]]
        self.save_state()
        self.assert_refused(self.invoke("owner", event, LAND_OWNER_APP_ID="199"),
                            "unverified original owner command")
        changed = dict(event, comment=dict(event["comment"], performed_via_github_app=None))
        self.assert_refused(self.invoke("owner", changed), "unverified original owner command")
        del changed["comment"]["performed_via_github_app"]
        self.assert_refused(self.invoke("owner", changed), "unverified original owner command")
        changed = dict(event, sender=dict(OWNER, id=OWNER["id"] + 1))
        self.assert_refused(self.invoke("owner", changed), "wrong review creation event")
        changed = dict(event, comment=dict(event["comment"], body=f"/land {HEAD} 11"))
        self.assert_refused(self.invoke("owner", changed), "original owner command changed")
        self.state["comments"][-1] = dict(event["comment"], performed_via_github_app=dict(OWNER_APP, id=73))
        self.save_state()
        self.assert_refused(self.invoke("owner", event), "original owner command changed")
        self.state["comments"][-1] = dict(event["comment"], user=dict(OWNER, type="Bot"))
        self.save_state()
        self.assert_refused(self.invoke("owner", event), "original owner command changed")
        self.state["comments"][-1] = event["comment"]
        self.state["unread_comment_page"] = True
        self.save_state()
        self.assert_refused(self.invoke("owner", event), "unread GitHub listing page")
        self.assertFalse(self.output.exists())

    def test_unresolved_activity_order_only_records_supersession(self):
        event = owner_event()
        self.state["comments"] = [event["comment"]]
        self.state["activity"].append(push(4, 35, HEAD, OLD))
        self.save_state()
        self.assert_success(self.invoke("owner", event))
        saved = json.loads(self.output.read_bytes())
        self.assertIsNone(saved["head_at_creation"])
        self.assertIs(saved["supersession_only"], True)

    def test_same_second_push_keeps_the_original_command_without_a_binding_head(self):
        for body in ("/land", f"/land {HEAD} 22", "/hold"):
            with self.subTest(body=body):
                event = owner_event(body, second=30)
                self.state["comments"] = [event["comment"]]
                self.save_state()
                self.assert_refused(self.invoke("created", event, LAND_OWNER_APP_ID="199"), "unverified original owner")
                self.assertFalse(self.output.exists())
                self.assert_success(self.invoke("created", event))
                saved = json.loads(self.output.read_bytes())
                self.assertEqual(saved["event"], event)
                self.assertIsNone(saved["head_at_creation"])
                self.assertIsNone(saved["review_history_at_creation"])
                if body == "/hold":
                    self.assertNotIn("supersession_only", saved)
                else:
                    self.assertIs(saved["supersession_only"], True)
                self.output.unlink()
        self.assertFalse(any(method == "POST" for method, _ in self.calls()))


if __name__ == "__main__":
    unittest.main()
