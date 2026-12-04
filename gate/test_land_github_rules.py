import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from land_github_api import LAB_REPO, Refused
from land_github_rules import verify_rules


SOURCE_APP = 991
MERGE_APP = 992
INVENTORY = "rulesets?includes_parents=true&per_page=100"


class RulesLab:
    id = 42
    owner_id = 31
    repo = LAB_REPO

    def __init__(self):
        self.calls = []
        self.data = {
            "": {"id": 42, "owner": {"id": 31, "type": "User"}, "full_name": LAB_REPO, "private": True,
                 "default_branch": "main", "allow_rebase_merge": True},
            INVENTORY: [],
        }
        self.add(10, "branch", ["refs/heads/main"], [], [], [
            {"type": "pull_request", "parameters": {"allowed_merge_methods": ["rebase"], "required_approving_review_count": 0}},
            {"type": "required_status_checks", "parameters": {
                "strict_required_status_checks_policy": True,
                "required_status_checks": [{"context": "land-lab-gate", "integration_id": 15368}],
            }},
        ])
        self.add(20, "branch", ["~ALL"], ["refs/heads/main"], [
            {"actor_id": SOURCE_APP, "actor_type": "Integration", "bypass_mode": "always"},
        ], [{"type": "update", "parameters": {"update_allows_fetch_and_merge": False}}])
        self.add(30, "tag", ["refs/tags/land-lab-attempt/*"], [], [],
                 [{"type": "deletion"}, {"type": "update"}])

    def add(self, ident, target, include, exclude, bypass, rules):
        summary = {"id": ident, "source_type": "Repository", "source": LAB_REPO, "enforcement": "active"}
        self.data[INVENTORY].append(summary.copy())
        self.data[f"rulesets/{ident}"] = dict(summary, target=target, bypass_actors=bypass,
            conditions={"ref_name": {"include": include, "exclude": exclude}}, rules=rules)

    def get(self, path):
        self.calls.append(path)
        return self.data[path]


class RulesTest(unittest.TestCase):
    def setUp(self):
        self.lab = RulesLab()

    def verify(self):
        return verify_rules(self.lab, SOURCE_APP, MERGE_APP)

    def test_matching_lab_manifest_reports_pinned_ruleset_ids(self):
        result = self.verify()
        self.assertEqual(result, {"main": 10, "non_main": 20, "marker_tags": 30})
        self.assertEqual(self.lab.calls, ["", INVENTORY, "rulesets/10", "rulesets/20", "rulesets/30"])
        self.lab.data["rulesets/30"]["conditions"]["ref_name"]["include"] = ["~ALL"]
        self.assertEqual(self.verify(), result)

    def test_repository_and_app_identity(self):
        for source, merge in ((0, 3), (True, 22), (12, 12), (15368, 12), (12, 15368)):
            with self.subTest(source=source, merge=merge), self.assertRaises(Refused):
                verify_rules(self.lab, source, merge)
        for field, value in (("id", 5), ("private", False), ("owner", {"id": 32, "type": "User"}),
                             ("full_name", "owner/another"), ("default_branch", "trunk"),
                             ("allow_rebase_merge", False), ("owner", {"id": 31, "type": "Organization"})):
            with self.subTest(field=field), self.assertRaises(Refused):
                self.lab = RulesLab()
                self.lab.data[""][field] = value
                self.verify()

    def test_incomplete_foreign_and_overlong_inventory(self):
        rows = self.lab.data[INVENTORY]
        for replacement in (None, rows[:2], rows + rows, rows[:2] + [rows[0]], [*rows] * 34):
            with self.subTest(count=len(replacement or [])), self.assertRaises(Refused):
                self.lab.data[INVENTORY] = replacement
                self.verify()
        for path, field, value in (("rulesets/10", "enforcement", "evaluate"),
                                   ("rulesets/20", "source_type", "Organization"),
                                   ("rulesets/30", "id", 10), ("rulesets/20", "source", "other/repo")):
            with self.subTest(path=path, field=field), self.assertRaises(Refused):
                self.lab = RulesLab()
                self.lab.data[path][field] = value
                self.verify()

    def test_holes_in_ref_coverage_and_extra_conditions_refuse(self):
        for ident, key, value in ((10, "include", ["~DEFAULT_BRANCH"]), (10, "exclude", ["refs/heads/main"]),
                                  (20, "include", ["refs/heads/*"]), (20, "exclude", ["refs/heads/m*"]),
                                  (20, "exclude", ["refs/heads/main", "refs/heads/release"]),
                                  (30, "include", ["refs/tags/land-lab-attempt/1*"]), (30, "exclude", ["x"])):
            with self.subTest(ident=ident, key=key, value=value), self.assertRaises(Refused):
                self.lab = RulesLab()
                self.lab.data[f"rulesets/{ident}"]["conditions"]["ref_name"][key] = value
                self.verify()
        self.lab = RulesLab()
        self.lab.data["rulesets/20"]["conditions"]["repository_name"] = {"include": []}
        with self.assertRaises(Refused):
            self.verify()

    def test_missing_or_additional_bypass_actors_refuse(self):
        for ident in (10, 20, 30):
            for field, actor in ((None, None), ("bypass_actors", None),
                                 ("bypass_actors", [{"actor_type": "RepositoryRole", "actor_id": 5}])):
                with self.subTest(ident=ident, actor=actor), self.assertRaises(Refused):
                    self.lab = RulesLab()
                    rule = self.lab.data[f"rulesets/{ident}"]
                    if field:
                        rule[field] = actor
                    else:
                        del rule["bypass_actors"]
                    self.verify()
        for field, val in (("actor_id", MERGE_APP), ("actor_type", "User"),
                           ("bypass_mode", "exempt"), ("actor_id", float(SOURCE_APP))):
            with self.subTest(field=field, val=val), self.assertRaises(Refused):
                self.lab = RulesLab()
                self.lab.data["rulesets/20"]["bypass_actors"][0][field] = val
                self.verify()

    def test_main_must_require_bound_strict_checks_and_rebase_pr(self):
        for field, value in (("required_status_checks", []),
                             ("required_status_checks", [{"context": "land-lab-gate"}]),
                             ("required_status_checks", [{"context": "land-lab-gate", "integration_id": 1}]),
                             ("required_status_checks", [{"context": "other", "integration_id": 15368}]),
                             ("strict_required_status_checks_policy", 1), ("do_not_enforce_on_create", True)):
            with self.subTest(field=field, value=value), self.assertRaises(Refused):
                self.lab = RulesLab()
                self.lab.data["rulesets/10"]["rules"][1]["parameters"][field] = value
                self.verify()
        for rules in ([], [{"type": "pull_request"}], [self.lab.data["rulesets/10"]["rules"][1]]):
            with self.subTest(rules=rules), self.assertRaises(Refused):
                self.lab.data["rulesets/10"]["rules"] = rules
                self.verify()
        self.lab = RulesLab()
        self.lab.data["rulesets/10"]["rules"][0]["parameters"]["allowed_merge_methods"] = ["merge"]
        with self.assertRaises(Refused):
            self.verify()

    def test_marker_is_creatable_once_and_other_branches_restrict_updates(self):
        update = {"type": "update"}
        deletion = {"type": "deletion"}
        for ident, rules in ((20, [deletion]), (20, [update, update]), (20, [{"type": "update",
                             "parameters": {"update_allows_fetch_and_merge": True}}]), (30, [deletion]),
                             (30, [update]), (30, [update, deletion, {"type": "creation"}])):
            with self.subTest(ident=ident, rules=rules), self.assertRaises(Refused):
                self.lab = RulesLab()
                self.lab.data[f"rulesets/{ident}"]["rules"] = rules
                self.verify()

    def test_approval_count_is_present_and_integer_zero(self):
        params = self.lab.data["rulesets/10"]["rules"][0]["parameters"]
        del params["required_approving_review_count"]
        with self.assertRaises(Refused):
            self.verify()
        for value in (1, -1, False, True, 0.0, None, "0", []):
            with self.subTest(value=value), self.assertRaises(Refused):
                params["required_approving_review_count"] = value
                self.verify()


if __name__ == "__main__":
    unittest.main()
