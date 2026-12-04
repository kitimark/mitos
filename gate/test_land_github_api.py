import json
import subprocess
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from land_github_api import LAB_REPO, MITOS_ID, OWNER_ID, Lab, PullTarget, Refused, request


class PrivateLabTest(unittest.TestCase):
    def setUp(self):
        self.lab = Lab(42)
        self.repository = {"id": 42, "full_name": LAB_REPO, "fork": False, "archived": False,
                           "default_branch": "main", "private": True, "visibility": "private",
                           "owner": {"id": OWNER_ID, "login": "kitimark", "type": "User"}}
        self.old = "a" * 40
        self.main = "b" * 40
        self.head = "c" * 40
        self.pr = {"number": 7, "state": "open", "draft": False, "merged": False,
                   "head": {"ref": "land-lab/example", "sha": self.head, "repo": self.repository},
                   "base": {"ref": "main", "sha": self.old, "repo": self.repository}}
        self.data = {"": self.repository, "pulls/7": self.pr, "stacks?per_page=100": []}
        for branch, sha in (("main", self.main), ("land-lab/example", self.head)):
            self.data[f"git/ref/heads/{branch}"] = {"ref": f"refs/heads/{branch}", "object": {"type": "commit", "sha": sha}}
        self.enterContext(patch.object(Lab, "get", side_effect=self.data.__getitem__))

    def test_observe_main_directly_when_pr_record_contains_older_base(self):
        self.assertEqual(Lab.open(42).pull(7), PullTarget(7, "land-lab/example", self.head, self.main))
        self.data["git/ref/heads/land-lab/example"]["object"]["sha"] = self.old
        with self.assertRaises(Refused):
            self.lab.pull(7)

    def test_private_personal_nonproduction_identity_is_mandatory(self):
        for ident in (0, True, MITOS_ID, 32):
            with self.subTest(ident=ident), self.assertRaises(Refused):
                Lab.open(ident)
        for field, value in (("visibility", "public"), ("private", False), ("fork", True), ("full_name", "kitimark/mitos"),
                             ("default_branch", "staging"), ("owner", {"id": 1, "login": "kitimark", "type": "User"})):
            with self.subTest(field=field), patch.dict(self.repository, {field: value}), self.assertRaises(Refused):
                self.lab.pull(7)

    def test_stack_fork_target_main_as_source_and_changed_refs_refused(self):
        for field, changes in (("head", {"ref": "main"}), ("base", {"ref": "elsewhere"}),
                               ("head", {"repo": dict(self.repository, id=17)})):
            with self.subTest(changes=changes), patch.dict(self.pr[field], changes), self.assertRaises(Refused):
                self.lab.pull(7)
        self.data["stacks?per_page=100"] = [{"pull_requests": [{"number": 7}]}]
        with self.assertRaises(Refused):
            self.lab.pull(7)

    def test_effect_requires_installation_token_limited_to_exactly_the_private_lab(self):
        with patch("land_github_api.request") as http:
            for count, names, success in ((1, [self.repository], True), (2, [self.repository] * 2, False),
                                           (1, [dict(self.repository, id=MITOS_ID)], False)):
                http.return_value = (200, {"total_count": count, "repositories": names})
                if success:
                    self.lab.installation()
                else:
                    with self.assertRaises(Refused):
                        self.lab.installation()
                http.assert_called_with("GET", "installation/repositories?per_page=2")

    def test_transport_distinguishes_rejection_and_unknown_response_without_retry(self):
        with patch("land_github_api.subprocess.run") as gh:
            for code, status, body in ((0, 200, {"merged": True}), (1, 405, {"message": "rejected"})):
                gh.return_value = subprocess.CompletedProcess([], code, f"HTTP/2.0 {status}\nDate: test\n\n{json.dumps(body)}")
                self.assertEqual(request("PUT", "repos/test/lab/pulls/7/merge", {"merge_method": "rebase"}), (status, body))
                self.assertEqual(json.loads(gh.call_args.kwargs["input"]), {"merge_method": "rebase"})
            for code, content in ((0, "bad"), (1, "HTTP/2.0 200\n\n{}"), (0, "HTTP/2.0 200\n\n{")):
                gh.return_value = subprocess.CompletedProcess([], code, content)
                with self.assertRaises(Refused):
                    request("PUT", "repos/test/lab/pulls/7/merge")
            gh.reset_mock()
            gh.side_effect = subprocess.TimeoutExpired("gh", 60)
            with self.assertRaises(Refused):
                request("PUT", "repos/test/lab/pulls/7/merge")
            gh.assert_called_once()


class LabWorkflowTest(unittest.TestCase):
    def test_published_candidate_and_audit_reach_the_merge_job(self):
        text = (Path(__file__).resolve().parents[1] / "labs/land/exercise.yml").read_text()
        arm, rest = text.split("\n  source:\n")
        source, submit = rest.split("\n  submit:\n")
        self.assertIn("LAND_OWNER_ID: ${{ vars.LAND_OWNER_ID }}", arm)
        self.assertIn("trial: ${{ steps.arm.outputs.trial }}", arm)
        self.assertIn("gate/land_github_lab.py arm-native", arm)
        self.assertIn("environment: land-lab-source", source)
        self.assertIn("published: ${{ steps.publish.outputs.published }}", source)
        self.assertIn("needs: [arm, source]", submit)
        self.assertIn("environment: land-lab-submit", submit)
        self.assertIn("LAND_ARMED_TRIAL: ${{ needs.arm.outputs.trial }}", submit)
        self.assertIn("LAND_PUBLISHED_REPLAY: ${{ needs.source.outputs.published }}", submit)
        for block, effects in ((source, ["&mint_auditor", "&audit_rules", "gate/land_github_lab.py audit",
                                         "id: source", "gate/land_github_lab.py publish"]),
                               (submit, ["gate/land_github_lab.py await-replay", "*mint_auditor", "*audit_rules",
                                         "id: merge", "gate/land_github_lab.py submit"])):
            order = [block.index(effect) for effect in effects]
            self.assertEqual(order, sorted(order))


if __name__ == "__main__":
    unittest.main()
