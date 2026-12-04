from copy import deepcopy
from pathlib import Path
import os
import subprocess
import sys
import tempfile
import textwrap
import unittest
from unittest.mock import Mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
from land_github_api import LAB_REPO, PullTarget, Refused
from land_github_checks import GATE, TEMPLATE, WORKFLOW, read_checks, workflow_blob


HEAD, BASE, MERGE, HEAD_TREE, BASE_TREE = (str(i) * 40 for i in range(1, 6))
PULL = PullTarget(7, "land-lab/sample", HEAD, BASE)
RUNS = f"actions/workflows/31/runs?event=pull_request&head_sha={HEAD}&per_page=1"
JOBS = "actions/runs/37/attempts/2/jobs?per_page=2"
CHECKS = f"commits/{HEAD}/check-runs?check_name={GATE}&filter=latest&per_page=2"


def evidence(result="success"):
    refs = [{"number": 7, "head": {"sha": HEAD, "repo": {"id": 42}, "ref": PULL.ref},
             "base": {"sha": BASE, "ref": "main", "repo": {"id": 42}}}]
    completed = {"status": "completed", "conclusion": result}
    run = dict(completed, id=37, run_attempt=2, check_suite_id=39, repository={"id": 42},
               head_repository={"id": 42}, head_sha=HEAD, head_branch=PULL.ref, pull_requests=refs,
               workflow_id=31, path=WORKFLOW, event="pull_request")
    job = dict(completed, id=50, name=GATE, run_id=37, run_attempt=2, head_sha=HEAD, head_branch=PULL.ref,
               labels=["ubuntu-24.04"], runner_group_id=0, runner_group_name="GitHub Actions",
               steps=[{"name": "Check out the candidate", "number": 2, "status": "completed", "conclusion": "success"},
                      {"name": f"Bind 7 {BASE} {HEAD} {MERGE}", "number": 3, "status": "completed", "conclusion": "success"},
                      dict(completed, name="Test sample.txt", number=4)])
    check = dict(completed, id=50, name=GATE, head_sha=HEAD, app={"id": 15368, "slug": "github-actions"},
                 check_suite={"id": 39}, pull_requests=deepcopy(refs),
                 details_url=f"https://github.com/{LAB_REPO}/actions/runs/37/job/50")
    responses = {
        "actions/workflows/land-candidate.yml": {"id": 31, "path": WORKFLOW, "state": "active"},
        RUNS: {"total_count": 1, "workflow_runs": [run]},
        JOBS: {"total_count": 1, "jobs": [job]},
        CHECKS: {"total_count": 1, "check_runs": [check]},
        f"git/commits/{MERGE}": {"sha": MERGE, "tree": {"sha": HEAD_TREE}, "parents": [{"sha": BASE}, {"sha": HEAD}]},
        f"compare/{BASE}...{HEAD}?per_page=1": {"status": "ahead", "merge_base_commit": {"sha": BASE}},
    }
    for commit, tree in ((BASE, BASE_TREE), (HEAD, HEAD_TREE)):
        responses[f"git/commits/{commit}"] = {"sha": commit, "tree": {"sha": tree}}
        responses[f"git/trees/{tree}?recursive=1"] = {
            "sha": tree, "truncated": False,
            "tree": [{"path": WORKFLOW, "mode": "100644", "type": "blob", "sha": workflow_blob()}],
        }
    return responses


class CandidateChecks(unittest.TestCase):
    def read(self, responses):
        self.lab = Mock(id=42, repo=LAB_REPO)
        self.lab.get.side_effect = responses.__getitem__
        self.lab.pull.return_value = PULL
        return read_checks(self.lab, PULL)

    def test_exact_attempt_passes_or_fails_only_after_binding_checkout(self):
        for state in ("success", "failure"):
            check = self.read(evidence(state))
            self.assertEqual((check.pr, check.base, check.head, check.checkout, check.result),
                             (7, BASE, HEAD, HEAD, state))
        responses = evidence("failure")
        responses[JOBS]["jobs"][0]["steps"][1]["conclusion"] = "failure"
        self.assertEqual(self.read(responses).result, "pending")

    def test_filtered_workflow_and_checks_from_an_older_main_tip_wait(self):
        self.assertIn("    paths-ignore: ['lab-no-check/probe.txt']", TEMPLATE.read_text().split("permissions:", 1)[0])
        responses = evidence()
        responses[RUNS] = {"total_count": 0, "workflow_runs": []}
        missing = self.read(responses)
        self.assertEqual((missing.checkout, missing.result), ("", "pending"))

        self.assertEqual(self.read(evidence()).result, "success")
        advanced = PullTarget(PULL.pr, PULL.ref, PULL.head, MERGE)
        self.lab.pull.return_value = advanced
        stale = read_checks(self.lab, advanced)
        self.assertEqual((stale.base, stale.checkout, stale.result), (MERGE, "", "pending"))

    def test_mismatched_missing_or_ambiguous_hosted_evidence_waits(self):
        cases = (
            ("actions/workflows/land-candidate.yml", ("path",), ".github/workflows/ci.yml"),
            ("actions/workflows/land-candidate.yml", ("state",), "disabled_manually"),
            (RUNS, ("total_count",), 0), (RUNS, ("workflow_runs", 0, "event"), "push"),
            (RUNS, ("workflow_runs", 0, "path"), "elsewhere"), (RUNS, ("workflow_runs", 0, "workflow_id"), 50),
            (RUNS, ("workflow_runs", 0, "repository", "id"), 43), (RUNS, ("workflow_runs", 0, "head_repository", "id"), 43),
            (RUNS, ("workflow_runs", 0, "head_sha"), BASE), (RUNS, ("workflow_runs", 0, "status"), "in_progress"),
            (RUNS, ("workflow_runs", 0, "conclusion"), "cancelled"), (RUNS, ("workflow_runs", 0, "pull_requests"), []),
            (RUNS, ("workflow_runs", 0, "pull_requests", 0, "number"), 8),
            (RUNS, ("workflow_runs", 0, "pull_requests", 0, "head", "sha"), BASE),
            (RUNS, ("workflow_runs", 0, "pull_requests", 0, "head", "ref"), "land-lab/other"),
            (RUNS, ("workflow_runs", 0, "pull_requests", 0, "base", "ref"), "canary"),
            (RUNS, ("workflow_runs", 0, "pull_requests", 0, "base", "sha"), HEAD),
            (JOBS, ("jobs", 0, "id"), 99), (JOBS, ("jobs", 0, "run_attempt"), 1), (JOBS, ("jobs", 0, "run_id"), 18),
            (JOBS, ("jobs", 0, "head_branch"), "other"), (JOBS, ("jobs", 0, "head_sha"), BASE),
            (JOBS, ("jobs", 0, "steps", 1, "name"), f"Bind 7 {HEAD} {HEAD} {MERGE}"),
            (JOBS, ("jobs", 0, "steps", 1, "number"), 4), (JOBS, ("jobs", 0, "steps", 2, "conclusion"), "skipped"),
            (JOBS, ("jobs", 0, "steps", 0, "conclusion"), "skipped"),
            (JOBS, ("jobs", 0, "run_attempt"), 2.0), (CHECKS, ("check_runs", 0, "id"), 50.0),
            (JOBS, ("jobs", 0, "runner_group_id"), 8), (JOBS, ("jobs", 0, "runner_group_name"), "Self-hosted"),
            (JOBS, ("jobs", 0, "labels"), ["self-hosted"]), (CHECKS, ("check_runs", 0, "details_url"), "copied"),
            (CHECKS, ("total_count",), 2), (CHECKS, ("check_runs", 0, "check_suite", "id"), 80),
            (CHECKS, ("check_runs", 0, "app", "id"), 99), (CHECKS, ("check_runs", 0, "pull_requests"), []),
            (CHECKS, ("check_runs", 0, "name"), "copied"), (CHECKS, ("check_runs", 0, "head_sha"), BASE),
            (f"git/trees/{HEAD_TREE}?recursive=1", ("tree", 0, "sha"), BASE),
            (f"git/trees/{BASE_TREE}?recursive=1", ("tree", 0, "sha"), HEAD),
            (f"git/trees/{BASE_TREE}?recursive=1", ("tree", 0, "mode"), "120000"),
            (f"git/trees/{HEAD_TREE}?recursive=1", ("truncated",), True),
            (f"git/commits/{MERGE}", ("parents", 0, "sha"), MERGE),
            (f"git/commits/{MERGE}", ("tree", "sha"), BASE_TREE),
            (f"compare/{BASE}...{HEAD}?per_page=1", ("status",), "diverged"),
        )
        for path, location, replacement in cases:
            with self.subTest(path=path, location=location):
                responses = evidence()
                row = responses[path]
                for field in location[:-1]:
                    row = row[field]
                row[location[-1]] = replacement
                check = self.read(responses)
                self.assertEqual((check.result, check.checkout), ("pending", ""))

    def test_new_attempt_retarget_and_read_failure_wait(self):
        for change in ("run", "attempt", "pr", "unavailable"):
            with self.subTest(change=change):
                responses = evidence()
                self.read(responses)

                def get(path):
                    if change == "unavailable":
                        raise Refused("unavailable")
                    page = deepcopy(responses[path])
                    if path == RUNS and self.lab.pull.called:
                        if change == "run":
                            page["workflow_runs"][0]["id"] += 1
                        elif change == "attempt":
                            page["workflow_runs"][0]["run_attempt"] += 1
                    return page

                self.lab.reset_mock()
                self.lab.get.side_effect = get
                if change == "pr":
                    self.lab.pull.return_value = PullTarget(7, PULL.ref, HEAD, MERGE)
                self.assertEqual(read_checks(self.lab, PULL).result, "pending")

    def test_hosted_test_reads_only_exact_candidate_git_blob(self):
        expected = subprocess.check_output(["git", "hash-object", str(TEMPLATE)], text=True).strip()
        self.assertEqual(workflow_blob(), expected)
        text = TEMPLATE.read_text()
        block = text.split("      - name: Test sample.txt\n", 1)[1].split("        run: |\n", 1)[1]
        script = textwrap.dedent(block)
        with tempfile.TemporaryDirectory() as folder:
            def git(*args):
                return subprocess.check_output(["git", *args], cwd=folder, text=True).strip()
            git("init", "-q")
            git("config", "user.name", "Lab")
            git("config", "user.email", "lab@example.invalid")
            sample = Path(folder) / "sample.txt"
            for content, outcome in ((b"PASS\n", 0), (b"FAIL\n", 1), (b"PASS", 1), (b"PASS\nextra\n", 1)):
                sample.write_bytes(content)
                git("add", "sample.txt")
                git("commit", "-qm", "sample")
                sample.write_bytes(b"PASS\n")
                for revision, expected in ((git("rev-parse", "HEAD"), outcome), (HEAD, 1)):
                    ran = subprocess.run(["bash", "-eo", "pipefail", "-c", script],
                                         cwd=folder, env=dict(os.environ, CANDIDATE=revision))
                    self.assertEqual(ran.returncode, expected)


if __name__ == "__main__":
    unittest.main()
