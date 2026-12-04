import copy
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from land_github_api import LAB_REPO, MITOS_ID, OWNER_ID, Refused
from land_github_veto import Held, check_command


API = f"https://api.github.com/repos/{LAB_REPO}"
WEB = f"https://github.com/{LAB_REPO}/pull/7"
START = "2026-12-04T12:00:00Z"
T1 = "2026-12-04T12:00:01Z"
T2 = "2026-12-04T12:00:02Z"


class Lab:
    id = 29
    repo = LAB_REPO
    owner_id = OWNER_ID

    def __init__(self):
        self.rows = []
        self.issue = {"id": 11, "number": 7, "comments": 0, "url": API + "/issues/7",
                      "repository_url": API, "html_url": WEB,
                      "pull_request": {"url": API + "/pulls/7", "html_url": WEB}}
        self.checked = 0
        self.requested = []

    def identify(self):
        self.checked += 1

    def get(self, path):
        self.requested.append(path)
        if path == "issues/7":
            return copy.deepcopy(self.issue)
        if path == "issues/7/comments?per_page=100":
            return copy.deepcopy(self.rows)
        raise AssertionError(path)

    def add(self, ident, body, said):
        row = {"id": ident, "body": body, "created_at": said, "updated_at": said,
               "url": f"{API}/issues/comments/{ident}", "issue_url": API + "/issues/7",
               "html_url": f"{WEB}#issuecomment-{ident}", "performed_via_github_app": None,
               "user": {"id": OWNER_ID, "type": "User", "login": "kitimark"}}
        self.rows.append(row)
        self.issue["comments"] = len(self.rows)
        return row


class VisibleVeto(unittest.TestCase):
    def setUp(self):
        self.lab = Lab()
        self.selected = self.lab.add(81, "/land", T1)

    def verify(self):
        return check_command(self.lab, 7, 81, START)

    def refused(self):
        with self.assertRaises(Refused) as problem:
            self.verify()
        self.assertNotIsInstance(problem.exception, Held)

    def test_requires_the_selected_fresh_native_comment(self):
        self.lab.add(75, "/hold", START)
        self.lab.add(83, "/land", T2)
        self.lab.rows.reverse()
        self.assertEqual(self.verify(), self.selected["html_url"])
        self.assertEqual(self.lab.checked, 1)
        self.assertEqual(self.lab.requested, ["issues/7", "issues/7/comments?per_page=100"] * 2)
        for changes in ({"body": "/land\n"}, {"body": "/hold"}, {"created_at": START, "updated_at": START},
                        {"updated_at": T2}, {"performed_via_github_app": {"id": 12}},
                        {"html_url": WEB}, {"issue_url": API + "/issues/3"}, {"url": API + "/issues/comments/83"}):
            with self.subTest(changes=changes), patch.dict(self.selected, changes):
                self.refused()
        self.lab.rows.remove(self.selected)
        self.lab.issue["comments"] -= 1
        self.refused()

    def test_only_a_later_visible_original_hold_is_typed_held(self):
        self.lab.add(82, "/hold", T1)
        self.lab.add(85, "/land", T2)
        with self.assertRaises(Held) as held:
            self.verify()
        self.assertIn("#issuecomment-82", str(held.exception))
        with patch.dict(self.lab.rows[1], {"updated_at": T2}):
            self.refused()

    def test_later_foreign_app_and_pristine_ordinary_comments_are_irrelevant(self):
        self.lab.add(82, "/hold", T1)["user"] = {"id": 900, "login": "other", "type": "User"}
        self.lab.add(83, "/hold", T1)["performed_via_github_app"] = {"id": 321}
        self.lab.add(84, "discussion", T2).pop("user")
        self.assertEqual(self.verify(), self.selected["html_url"])

    def test_ambiguous_later_authority_and_edited_prose_wait(self):
        later = self.lab.add(82, "/hold", T1)
        for changes in ({"body": None}, {"body": "plain", "updated_at": T2}, {"user": None},
                        {"performed_via_github_app": {}}, {"updated_at": None},
                        {"user": {"id": OWNER_ID, "login": "someone", "type": "User"}},
                        {"user": {"id": 125, "login": "kitimark", "type": "User"}},
                        {"user": {"id": OWNER_ID, "login": "kitimark", "type": "Bot"}}):
            with self.subTest(changes=changes), patch.dict(later, changes):
                self.refused()
        del later["performed_via_github_app"]
        self.refused()

    def test_wrong_identity_and_incomplete_unordered_or_unstable_reads_refuse(self):
        for changes in ({"number": True}, {"number": 8}, {"comments": True}, {"comments": 100},
                        {"comments": 5}, {"pull_request": None}, {"repository_url": API + "2"},
                        {"html_url": WEB + "/files"}, {"id": 0}, {"url": API + "/issues/5"}):
            with self.subTest(changes=changes), patch.dict(self.lab.issue, changes):
                self.refused()
        for field, value in (("repo", "not/lab"), ("owner_id", 2), ("id", MITOS_ID)):
            with self.subTest(field=field), patch.object(self.lab, field, value):
                self.refused()
        for pr, ident in ((True, 81), (7, None), (7, 0)):
            with self.assertRaises(Refused):
                check_command(self.lab, pr, ident, START)
        for malformed in ({"id": True}, {"id": 81}, {"created_at": START}):
            late = self.lab.add(82, "/hold", T2)
            with self.subTest(row=malformed), patch.dict(late, malformed):
                self.refused()
            self.lab.rows.pop()
            self.lab.issue["comments"] -= 1
        first = self.lab.get("issues/7/comments?per_page=100")
        changed = [{**self.selected, "body": "/hold"}]
        with patch.object(self.lab, "get", side_effect=[self.lab.issue, first, self.lab.issue, changed]):
            self.refused()


if __name__ == "__main__":
    unittest.main()
