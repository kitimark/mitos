import json
import os
import sqlite3
import subprocess
import sys
import tempfile
import unittest
from contextlib import closing
from pathlib import Path
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from land_github_events import receive, current_comment


OWNER = "octocat"
REPO = "octocat/private-land-lab"
API = f"https://api.github.com/repos/{REPO}"
WEB = f"https://github.com/{REPO}"
CREATED = "2026-12-04T13:00:01Z"
OWNER_ACCOUNT = {"login": OWNER, "id": 17, "type": "User"}
SCRIPT = Path(__file__).with_name("land_github_events.py")


def original():
    return {
        "action": "created", "sender": OWNER_ACCOUNT.copy(),
        "repository": {"id": 42, "private": True, "visibility": "private", "owner": OWNER_ACCOUNT.copy(),
                       "name": "private-land-lab", "full_name": REPO, "url": API, "html_url": WEB},
        "issue": {"id": 99, "number": 7, "url": API + "/issues/7", "html_url": WEB + "/pull/7",
                  "repository_url": API, "pull_request": {"url": API + "/pulls/7", "html_url": WEB + "/pull/7"}},
        "comment": {"id": 123, "url": API + "/issues/comments/123", "issue_url": API + "/issues/7",
                    "html_url": WEB + "/pull/7#issuecomment-123", "user": OWNER_ACCOUNT.copy(),
                    "body": "/land", "created_at": CREATED, "updated_at": CREATED,
                    "performed_via_github_app": None},
    }


def environment():
    return {"GITHUB_API_URL": "https://api.github.com", "GITHUB_SERVER_URL": "https://github.com",
            "GITHUB_EVENT_NAME": "issue_comment", "GITHUB_REPOSITORY": REPO, "GITHUB_REPOSITORY_ID": "42",
            "GITHUB_REPOSITORY_OWNER": OWNER, "GITHUB_REPOSITORY_OWNER_ID": "17",
            "GITHUB_ACTOR": OWNER, "GITHUB_ACTOR_ID": "17", "LAND_OWNER_ID": "17",
            "LAND_REPOSITORY_ID": "42", "LAND_ACTIVATED_AT": "2026-12-04T13:00:00Z"}


class OriginalCommand(unittest.TestCase):
    def test_cli_retains_originals_idempotently_and_refuses_conflicting_delivery(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "event.json"
            db = Path(temp) / "commands.sqlite"
            env = dict(environment(), GITHUB_EVENT_PATH=str(path), PATH=os.defpath)
            args = [sys.executable, "-IB", str(SCRIPT), "--db", str(db)]
            event = original()
            path.write_text(json.dumps(event))
            received = subprocess.check_output(args, env=env, text=True)
            self.assertEqual(subprocess.check_output(args, env=env, text=True), received)
            self.assertEqual(json.loads(received), {"repository": REPO, "repository_id": 42, "owner_id": 17,
                             "pull_number": 7, "issue_id": 99, "comment_id": 123, "command": "/land",
                             "created_at": CREATED, "comment_url": WEB + "/pull/7#issuecomment-123",
                             "source_head": None})
            event["comment"]["body"] = "/hold"
            path.write_text(json.dumps(event))
            refused = subprocess.run(args, env=env, text=True, capture_output=True)
            self.assertNotEqual(refused.returncode, 0)
            self.assertFalse(refused.stdout)
            with closing(sqlite3.connect(db)) as journal:
                self.assertEqual(journal.execute("SELECT receipt FROM commands").fetchall(), [(received.strip(),)])

    def test_only_original_fresh_exact_post_on_a_pr_qualifies(self):
        for key, values in (("action", ("edited", "deleted")), ("body", ("/LAND", "/land\n", " /hold", "quote /land")),
                            ("created_at", ("2026-12-04T13:00:00Z", "2026-12-04T12:59:59Z"))):
            for value in values:
                with self.subTest(key=key, value=value):
                    event = original()
                    (event if key == "action" else event["comment"])[key] = value
                    self.assertIsNone(receive(environment(), event))
        event = original()
        del event["issue"]["pull_request"]
        self.assertIsNone(receive(environment(), event))

    def test_checks_private_personal_lab_owner_sender_and_immutable_links(self):
        for path, wrong in [(("repository", "private"), False), (("repository", "id"), 1448527965),
                            (("repository", "owner", "type"), "Organization"), (("repository", "id"), True),
                            (("repository", "url"), WEB), (("repository", "full_name"), "octocat/elsewhere"),
                            (("comment", "updated_at"), "2026-12-04T13:00:06Z"), (("comment", "body"), None),
                            (("sender", "id"), 1), (("comment", "user", "type"), "Bot"),
                            (("comment", "id"), True), (("issue", "number"), True), (("issue", "id"), False),
                            (("issue", "url"), API + "/issues/5"), (("issue", "repository_url"), API + "2"),
                            (("issue", "pull_request", "url"), API + "/pulls/9"),
                            (("comment", "issue_url"), API + "/issues/5"), (("comment", "html_url"), WEB + "/pull/7"),
                            (("comment", "url"), API + "/issues/comments/555")]:
            with self.subTest(path=path):
                event = original()
                parent = event
                for field in path[:-1]:
                    parent = parent[field]
                parent[path[-1]] = wrong
                with self.assertRaises(ValueError):
                    receive(environment(), event)
        for key in ("GITHUB_EVENT_NAME", "GITHUB_ACTOR_ID", "LAND_REPOSITORY_ID", "LAND_OWNER_ID",
                    "GITHUB_REPOSITORY_OWNER_ID", "LAND_ACTIVATED_AT", "GITHUB_API_URL"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                receive(dict(environment(), **{key: "unrelated"}), original())

    def test_external_actor_and_native_account_using_an_app_are_ignored(self):
        event = original()
        event["comment"]["user"]["id"] = 29
        self.assertIsNone(receive(environment(), event))
        event = original()
        event["comment"]["performed_via_github_app"] = {"id": 9, "slug": "helper"}
        self.assertIsNone(receive(environment(), event))

    def test_only_transport_is_a_get_of_the_single_identified_comment(self):
        with patch("land_github_events.subprocess.run") as gh:
            gh.return_value.stdout = b'{"id": 123}'
            self.assertEqual(current_comment(REPO, 123), {"id": 123})
            self.assertEqual(gh.call_args.args[0], ["gh", "api", "--hostname", "github.com", "--method",
                                                    "GET", f"repos/{REPO}/issues/comments/123"])
            self.assertTrue(gh.call_args.kwargs["check"])

    def test_get_can_supply_app_attribution_but_cannot_change_the_original_command(self):
        event = original()
        event["comment"]["body"] = "/hold"
        del event["comment"]["performed_via_github_app"]
        current = dict(event["comment"], body="/land", updated_at="2026-12-04T13:00:05Z",
                       performed_via_github_app=None)
        lookup = Mock(return_value=current)
        self.assertEqual(receive(environment(), event, lookup)["command"], "/hold")
        lookup.assert_called_once_with(REPO, 123)
        for changes in ({"id": 999}, {"issue_url": API + "/issues/8"}, {"user": dict(OWNER_ACCOUNT, id=23)},
                        {"created_at": "2026-12-04T13:00:02Z"}, {"html_url": WEB + "/pull/8#issuecomment-123"}):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                receive(environment(), event, Mock(return_value=dict(current, **changes)))
        self.assertIsNone(receive(environment(), event, Mock(return_value=dict(current, performed_via_github_app={"id": 9}))))
        unresolved = current.copy()
        del unresolved["performed_via_github_app"]
        with self.assertRaises(KeyError):
            receive(environment(), event, Mock(return_value=unresolved))


if __name__ == "__main__":
    unittest.main()
