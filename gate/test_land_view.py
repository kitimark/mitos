import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_review_receipts import REPO, REPOSITORY, at, publication, pull

ROOT = Path(__file__).resolve().parents[1]
API = f"repos/{REPO}"
OPEN = f"{API}/pulls?state=open&sort=created&direction=asc&per_page=100"
MAIN = f"{API}/branches/main"
BASE = "a" * 40
OWNER = dict(REPOSITORY["owner"], type="User")
BUILDER = {"id": 230, "login": "builder", "type": "User"}
REVIEWER = {"id": 231, "login": "reviewer", "type": "User"}

GH = r'''#!/usr/bin/env python3
import json, os, sys
from pathlib import Path

root = Path(os.environ["FIXTURE_DIR"])
args = sys.argv[1:]
try:
    assert args.pop(0) == "api"
    endpoints = []
    flags = set()
    while args:
        arg = args.pop(0)
        if arg in ("--hostname", "-H", "-X", "--method"):
            value = args.pop(0)
            allowed = {"--hostname": "github.com", "-H": "X-GitHub-Api-Version: 2026-03-10",
                       "-X": "GET", "--method": "GET"}
            assert value == allowed[arg]
            flags.add(arg)
        elif arg in ("--paginate", "--slurp"):
            flags.add(arg)
        else:
            endpoints.append(arg)
    assert len(endpoints) == 1
    route = endpoints[0]
    data = json.loads((root / "responses").read_text())[route]
    assert ("--paginate" in flags) == ("--slurp" in flags) == data["paged"]
    if "/stacks?" in route:
        assert "-H" in flags
    with (root / "calls").open("a") as calls:
        print(route, file=calls)
    reads = data["reads"]
    count = (root / "calls").read_text().splitlines().count(route)
    value = reads[min(count, len(reads)) - 1]
    if value is None:
        sys.exit(1)
    print(json.dumps(value))
except (IndexError, KeyError, AssertionError):
    with (root / "unexpected").open("a") as errors:
        print(sys.argv[1:], file=errors)
    sys.exit(64)
'''


def issue_comment(number, ident, second, body, *, updated=None):
    return {"id": ident, "body": body, "user": OWNER, "created_at": at(second),
            "updated_at": at(updated or second), "performed_via_github_app": None,
            "html_url": f"https://github.com/{REPO}/pull/{number}#issuecomment-{ident}",
            "issue_url": f"https://api.github.com/{API}/issues/{number}"}


def sha(number):
    return f"{number:040x}"


def review(number, state="APPROVED", head=None):
    ident = 1000 + number
    return {"id": ident, "user": REVIEWER, "state": state, "commit_id": head or sha(number),
            "submitted_at": at(2), "body": "", "author_association": "MEMBER",
            "html_url": f"https://github.com/{REPO}/pull/{number}#pullrequestreview-{ident}",
            "pull_request_url": f"https://api.github.com/{API}/pulls/{number}"}


class QueueView(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        fake = self.root / "bin"
        fake.mkdir()
        (fake / "gh").write_text(GH)
        (fake / "gh").chmod(0o755)
        self.repo = self.root / "repo"
        self.repo.mkdir()
        self.env = {"PATH": f"{fake}:/usr/bin:/bin", "HOME": temp.name, "FIXTURE_DIR": temp.name,
                    "CLAUDE_PROJECT_DIR": str(self.repo), "GIT_CONFIG_NOSYSTEM": "1",
                    "GIT_ALLOW_PROTOCOL": "file", "GIT_TERMINAL_PROMPT": "0"}
        self.run_process(["git", "init", "-q"]).check_returncode()
        self.run_process(["git", "remote", "add", "origin", f"https://github.com/{REPO}.git"]).check_returncode()
        self.responses = {}
        self.pulls = []
        self.branch = {"name": "main", "commit": {"sha": BASE}, "protected": True, "protection": {
            "enabled": True, "required_status_checks": {"enforcement_level": "everyone",
                "contexts": ["gate"], "checks": [{"context": "gate", "app_id": 990}]}}}
        self.response(MAIN, self.branch)
        self.response(f"{API}/stacks?per_page=100", [[]], paged=True)

    def response(self, path, *reads, paged=False):
        self.responses[path] = {"reads": reads, "paged": paged}

    def run_process(self, args):
        return subprocess.run(args, env=self.env, cwd=self.repo, text=True, input="",
                              capture_output=True, timeout=90, check=False)

    def add_pull(self, number, comments, *, files=None, reviews=None, ci="success", **changes):
        head = sha(number)
        p = pull(head, pr=number, ref=f"refs/heads/pr-{number}")
        p["base"]["sha"] = BASE
        paths = files if files is not None else [{"filename": "notes.md", "status": "modified"}]
        p.update(created_at=at(1), body="Change", draft=False, merged=False, merged_at=None, user=BUILDER, labels=[],
                 changed_files=len(paths), mergeable=True, rebaseable=True, mergeable_state="clean")
        p.update(changes)
        self.pulls.append(p)
        self.response(f"{API}/pulls/{number}", p)
        self.response(f"{API}/pulls/{number}/files?per_page=100", [paths], paged=True)
        compare = f"{API}/compare/{BASE}...{head}"
        self.response(compare, {"url": f"https://api.github.com/{compare}", "files": paths,
                                "base_commit": {"sha": BASE}, "commits": [{"sha": head}]})
        self.response(f"{API}/issues/{number}/comments?per_page=100", [comments], paged=True)
        self.response(f"{API}/pulls/{number}/reviews?per_page=100",
                      [reviews if reviews is not None else [review(number)]], paged=True)
        self.response(f"{API}/pulls/{number}/comments?per_page=100", [[]], paged=True)
        self.add_ci(number, ci)
        return p

    def add_ci(self, number, prove):
        head, run_id, job_id = sha(number), 4000 + number, 5000 + number
        run = {"id": run_id, "run_attempt": 1, "path": ".github/workflows/ci.yml",
               "event": "pull_request", "status": "completed", "conclusion": "success",
               "head_sha": head, "repository": REPOSITORY, "head_repository": REPOSITORY,
               "head_branch": f"pr-{number}", "pull_requests": [{"number": number, "head": {"sha": head},
                                                            "base": {"sha": BASE, "ref": "main"}}]}
        gate = {"id": job_id, "name": "gate", "run_attempt": 1, "run_id": run_id,
                "head_sha": head, "status": "completed", "conclusion": "success"}
        check = dict(gate, app={"id": 990, "slug": "github-actions"},
                     details_url=f"https://github.com/{REPO}/actions/runs/{run_id}/job/{job_id}")
        checks = {"total_count": 1, "check_runs": [check]} if prove else {"total_count": 0, "check_runs": []}
        self.response(f"{API}/commits/{head}/check-runs?check_name=gate&filter=all&per_page=100", [checks], paged=True)
        self.response(f"{API}/actions/runs/{run_id}", run)
        self.response(f"{API}/actions/workflows/ci.yml/runs?event=pull_request&head_sha={head}&per_page=1",
                      {"total_count": int(bool(prove)), "workflow_runs": [run] if prove else []})
        jobs = [gate, dict(gate, id=6000 + number, name="prove", conclusion=prove)]
        self.response(f"{API}/actions/runs/{run_id}/attempts/1/jobs?per_page=100",
                      [{"total_count": 2, "jobs": jobs}], paged=True)

    def collect(self, *args, success=True):
        if OPEN not in self.responses:
            self.response(OPEN, [self.pulls[:1], self.pulls[1:]], paged=True)
        (self.root / "responses").write_text(json.dumps(self.responses))
        (self.root / "calls").write_text("")
        completed = self.run_process([ROOT / ".claude/scripts/land.sh", "queue", *args])
        unexpected = self.root / "unexpected"
        self.assertFalse(unexpected.exists(), unexpected.read_text() if unexpected.exists() else "")
        if success:
            self.assertEqual(completed.returncode, 0, completed.stderr)
        else:
            self.assertNotEqual(completed.returncode, 0, completed.stdout)
        return completed.stdout + completed.stderr

    def row(self, output, number):
        found = re.findall(rf"^(?:request|manual) #{number}\b.*$", output, flags=re.MULTILINE)
        self.assertEqual(len(found), 1, output)
        return found[0]

    def test_order_and_limit_across_pages(self):
        earlier_base = self.add_pull(11, [issue_comment(11, 30, 30, "/land")])
        earlier_base["base"]["sha"] = sha(90)
        self.add_pull(12, [issue_comment(12, 10, 10, "/land"), issue_comment(12, 40, 40, "/land")], ci=None)
        self.add_pull(13, [issue_comment(13, 5, 5, "/land"), issue_comment(13, 6, 6, "/hold"),
                           issue_comment(13, 33, 33, "/land")])
        self.add_pull(14, [issue_comment(14, 14, 14, "/land"), issue_comment(14, 15, 15, "/hold")],
                      labels=[{"name": "land-ready"}])
        self.add_pull(15, [issue_comment(15, 9, 9, "/land"), issue_comment(15, 32, 32, "/land")],
                      reviews=[dict(review(15), submitted_at=at(31))])
        self.add_pull(16, [], labels=[{"name": "land-ready"}], draft=True)
        out = self.collect()
        self.assertNotRegex(out, r"(?m)^(?:request|manual) #16\b")
        self.assertEqual(re.findall(r"^request #(\d+)\b", out, re.MULTILINE), ["12", "11", "15", "13"], out)
        self.assertIn("issuecomment-10", self.row(out, 12))
        self.assertIn("issuecomment-33", self.row(out, 13))
        self.assertIn("issuecomment-32", self.row(out, 15))
        self.assertIn("hold", self.row(out, 14).lower())
        self.assertIn("pullrequestreview-1011", self.row(out, 11))
        self.assertIn("independen", self.row(out, 11).lower())
        self.assertIn(f"observed gate and prove success https://github.com/{REPO}/actions/runs/4011/attempts/1",
                      self.row(out, 11))
        self.assertIn("missing exact-head gate", self.row(out, 12))
        limited = self.collect("--limit", "1")
        self.assertEqual(re.findall(r"^(?:request|manual) #(\d+)\b", limited, re.MULTILINE), ["12"], limited)
        self.assertIn("4 omitted", limited)
        self.assertIn(f"{API}/issues/16/comments?per_page=100", (self.root / "calls").read_text())
        none_shown = self.collect("--limit", "0")
        self.assertIn("scanned 6 open PRs", none_shown)
        self.assertIn("shown 0 of 5 rows (5 omitted)", none_shown)
        self.assertNotRegex(none_shown, r"(?m)^(?:request|manual) #")
        self.assertIn(f"{API}/issues/16/comments?per_page=100", (self.root / "calls").read_text())

    def test_review_ci_owner_and_routing_reasons(self):
        def requested(number, **changes):
            return self.add_pull(number, [issue_comment(number, number, number, "/land")], **changes)

        requested(21, reviews=[review(21, "CHANGES_REQUESTED"), dict(review(21), id=2021, submitted_at=at(3))])
        requested(22, reviews=[review(22, head=sha(99))])
        requested(23, ci="skipped")
        requested(24, mergeable=None)
        requested(25, files=[{"filename": "a.md", "status": "renamed", "previous_filename": "AGENTS.md"}])
        requested(26, files=[{"filename": "statements.lock", "status": "modified"}])
        requested(27, changed_files=2)
        requested(28, reviews=[])
        requested(29, ci=None)
        self.add_pull(30, [issue_comment(30, 30, 30, "updated", updated=31)])
        self.add_pull(31, [], state="closed")
        self.add_pull(32, [], state="closed", merged=True, merged_at=at(32))
        requested(33, reviews=[dict(review(33), user=BUILDER)])
        self.add_pull(34, [issue_comment(34, 34, 34, "/land"), issue_comment(34, 35, 34, "/hold")])
        published = publication(1, 2, sha(35), "pass", reviewer="reviewer", user=REVIEWER, pr=35)["comment"]
        published["performed_via_github_app"] = None
        self.add_pull(35, [published, issue_comment(35, 36, 36, "/land")], reviews=[])
        self.add_pull(36, [issue_comment(36, 37, 37, "/land")])
        run = self.responses[f"{API}/actions/runs/4036"]["reads"][0]
        run["pull_requests"][0]["base"]["sha"] = sha(99)
        self.add_pull(37, [issue_comment(37, 38, 38, "/land")])
        newest = dict(self.responses[f"{API}/actions/runs/4037"]["reads"][0], id=9037)
        self.response(f"{API}/actions/workflows/ci.yml/runs?event=pull_request&head_sha={sha(37)}&per_page=1",
                      {"total_count": 2, "workflow_runs": [newest]})
        self.add_pull(38, [issue_comment(38, 39, 39, "/land")])
        changed_base = self.add_pull(39, [issue_comment(39, 40, 40, "/land")])
        self.response(f"{API}/pulls/39", dict(changed_base, base=dict(changed_base["base"], sha=sha(90))))
        self.add_pull(40, [issue_comment(40, 41, 41, "/land")])
        latest_attempt = dict(self.responses[f"{API}/actions/runs/4040"]["reads"][0], run_attempt=2)
        self.response(f"{API}/actions/workflows/ci.yml/runs?event=pull_request&head_sha={sha(40)}&per_page=1",
                      {"total_count": 1, "workflow_runs": [latest_attempt]})
        self.response(f"{API}/stacks?per_page=100", [[{"number": 4, "pull_requests": [{"number": 38}]}]],
                      paged=True)
        out = self.collect()
        self.assertIn(f"https://github.com/{REPO}/pull/35#issuecomment-1", self.row(out, 35))
        self.assertIn("published by @reviewer with declared reviewer reviewer", self.row(out, 35))
        self.assertEqual(re.findall(r"^request #(\d+)\b", out, re.MULTILINE), ["23", "24", "29", "35", "36", "37", "40"], out)
        reasons = {
            21: "CHANGES_REQUESTED", 22: "different head", 23: "prove job did not succeed",
            24: "mergeability unresolved", 25: "protected or spec", 26: "protected or spec",
            27: "unknown path route", 28: "no visible exact-head review", 29: "missing exact-head gate",
            30: "edited owner comment", 33: "opener", 34: "ambiguous", 36: "pending exact-head CI",
            37: "latest PR workflow", 38: "stack member", 39: "moved or unavailable", 40: "latest PR workflow",
        }
        for number, reason in reasons.items():
            with self.subTest(number=number):
                self.assertIn(reason, self.row(out, number))
        self.assertNotRegex(out, r"(?m)^(?:request|manual) #(?:31|32)\b")
        calls = (self.root / "calls").read_text()
        for n in (31, 32):
            self.assertNotIn(f"{API}/issues/{n}/comments?", calls)

    def test_standing_objections_and_unverified_identities(self):
        sources = {}
        for n, state in ((40, "CHANGES_REQUESTED"), (41, "DISMISSED")):
            old = review(n, state, head=sha(99))
            current = dict(review(n), id=2000 + n, user=dict(REVIEWER, id=901, login="second-reviewer"),
                           submitted_at=at(3))
            self.add_pull(n, [issue_comment(n, n, n, "/land")], reviews=[old, current])
            sources[n] = (f"pullrequestreview-{old['id']}", state)

        for n, result in ((42, "hold"), (43, "fail")):
            ident = n - 40
            note = publication(ident, 2, sha(99), result, reviewer="prior-reviewer",
                               user=dict(REVIEWER, id=902, login="prior-reviewer"), pr=n)["comment"]
            note["performed_via_github_app"] = None
            self.add_pull(n, [note, issue_comment(n, n, n, "/land")],
                          reviews=[dict(review(n), submitted_at=at(3))])
            sources[n] = (f"issuecomment-{ident}", result)

        same_account = dict(REVIEWER, id=BUILDER["id"])
        self.add_pull(44, [issue_comment(44, 44, 44, "/land")],
                      reviews=[dict(review(44), user=same_account)])
        sources[44] = ("pullrequestreview-1044", "opener")
        self.add_pull(45, [issue_comment(45, 45, 45, "/land")], user={"login": "builder", "type": "User"})
        self.add_pull(46, [dict(issue_comment(46, 46, 46, "/land"), user=BUILDER)])
        self.add_pull(47, [issue_comment(47, 47, 47, "/land")],
                      reviews=[dict(review(47), performed_via_github_app={"id": 5, "slug": "reviewer-app"})])
        sources[47] = ("pullrequestreview-1047", "app-attributed")
        self.add_pull(48, [issue_comment(48, 48, 48, "/land")],
                      reviews=[dict(review(48), submitted_at=at(48))])
        mismatched = publication(4, 2, sha(49), "pass", reviewer="declared-reviewer",
                                 user=REVIEWER, pr=49)["comment"]
        mismatched["performed_via_github_app"] = None
        self.add_pull(49, [mismatched, issue_comment(49, 50, 50, "/land")], reviews=[])
        sources[49] = ("issuecomment-4", "published by @reviewer with declared reviewer declared-reviewer")
        app_hold = dict(issue_comment(50, 52, 52, "/hold"), performed_via_github_app={"id": 5, "slug": "owner-app"})
        self.add_pull(50, [issue_comment(50, 51, 51, "/land"), app_hold])
        changed_owner = dict(issue_comment(51, 54, 54, "/land"), user=dict(OWNER, id=777))
        self.add_pull(51, [issue_comment(51, 53, 53, "/land"), changed_owner])

        out = self.collect()
        self.assertNotRegex(out, r"(?m)^request #")
        self.assertNotRegex(out, r"(?m)^manual #46\b")
        for number, (anchor, reason) in sources.items():
            with self.subTest(number=number):
                row = self.row(out, number)
                self.assertIn(f"https://github.com/{REPO}/pull/{number}#{anchor}", row)
                self.assertIn(reason.lower(), row.lower())
        self.assertIn("opener", self.row(out, 45))
        self.assertIn("ambiguous", self.row(out, 48))
        self.assertIn("cannot establish the actual reviewer", self.row(out, 49))
        self.assertIn("app-attributed owner command", self.row(out, 50))
        self.assertIn("ambiguous owner command order or identity", self.row(out, 51))

    def test_owner_speech_retires_the_place_and_a_fresh_request_rejoins_after_its_peer(self):
        def request(n, ident, second):
            return issue_comment(n, ident, second, "/land")

        def inline(n, review_id, authored, updated):
            return {"id": 8000 + n, "pull_request_review_id": review_id, "user": OWNER,
                    "body": "Please fix this before merging.", "created_at": at(authored),
                    "updated_at": at(updated), "pull_request_url": f"https://api.github.com/{API}/pulls/{n}"}

        self.add_pull(8, [request(8, 10, 10), issue_comment(8, 15, 15, "Do not merge this yet"),
                          request(8, 35, 35)])
        self.add_pull(9, [request(9, 20, 20)])
        self.add_pull(10, [request(10, 11, 11), issue_comment(10, 16, 16, "Do not merge this yet")])
        for n, fresh in [(11, False), (12, True)]:
            parent = dict(review(n, "COMMENTED"), user=OWNER, submitted_at=at(21), id=7000 + n)
            commands = [request(n, n + 1, n + 1)]
            if fresh:
                commands.append(request(n, 40, 40))
            self.add_pull(n, commands, reviews=[review(n), parent])
            self.response(f"{API}/pulls/{n}/comments?per_page=100", [[], [inline(n, parent["id"], 5, 7)]],
                          paged=True)
        summary = dict(review(13, "COMMENTED"), id=7013, user=OWNER, submitted_at=at(22),
                       body="Do not merge this yet")
        self.add_pull(13, [request(13, 14, 14)], reviews=[review(13), summary])
        self.add_pull(14, [request(14, 17, 17), request(14, 43, 43)],
                      reviews=[review(14), dict(summary, id=7014, updated_at=at(23),
                                                pull_request_url=review(14)["pull_request_url"])])
        self.add_pull(15, [request(15, 18, 18)], reviews=[review(15)])
        self.response(f"{API}/pulls/15/comments?per_page=100", [[inline(15, 9900, 5, 7)]], paged=True)
        self.add_pull(16, [request(16, 19, 19), request(16, 41, 41)],
                      reviews=[review(16), dict(review(16, "COMMENTED"), id=7016, user=OWNER,
                                                submitted_at=at(22), body="Wait")])
        out = self.collect()
        self.assertEqual(re.findall(r"^request #(\d+)\b", out, re.MULTILINE), ["9", "8", "12", "14"], out)
        for n, ident in [(8, 35), (12, 40), (14, 43)]:
            self.assertIn(f"issuecomment-{ident}", self.row(out, n))
        for n, reason in [(10, "later owner comment"), (11, "discussion_r8011"),
                          (13, "pullrequestreview-7013"), (15, "no visible parent review"),
                          (16, "unknown edit time")]:
            self.assertIn(reason, self.row(out, n))
        self.assertEqual((self.root / "calls").read_text().splitlines().count(
            f"{API}/pulls/11/comments?per_page=100"), 2)

    def test_positive_reviews_bind_at_the_request_and_later_objections_still_apply(self):
        external = dict(REVIEWER, login="second-reviewer", id=232)
        for n, second, state in [(8, 25, "APPROVED"), (9, 15, "APPROVED"), (10, 25, "CHANGES_REQUESTED")]:
            second_review = dict(review(n, state), user=external, id=2000 + n, submitted_at=at(second))
            self.add_pull(n, [issue_comment(n, 20 + n, 20, "/land")], reviews=[review(n), second_review])
        self.add_pull(11, [issue_comment(11, 9, 9, "/land")], reviews=[dict(review(11), user=OWNER)], user=OWNER)
        self.add_pull(12, [issue_comment(12, 10, 10, "/land")],
                      reviews=[dict(review(12, "COMMENTED"), user=OWNER, body="Reviewed")], user=OWNER)
        self.add_pull(13, [issue_comment(13, 11, 11, "/land")],
                      reviews=[dict(review(13), user=dict(REVIEWER, type="Bot"))], user=OWNER)
        later_shared = dict(review(14), id=2014, user=BUILDER, submitted_at=at(25))
        self.add_pull(14, [issue_comment(14, 12, 12, "/land")], reviews=[review(14), later_shared])
        self.add_pull(15, [issue_comment(15, 13, 13, "/land"), issue_comment(15, 45, 45, "/land")],
                      reviews=[review(15), dict(review(15), id=2015, user=external, submitted_at=at(25))])
        self.add_pull(16, [issue_comment(16, 14, 14, "/land"), issue_comment(16, 17, 17, "/land")],
                      reviews=[dict(review(16), submitted_at=at(14))])
        out = self.collect()
        self.assertEqual(re.findall(r"^request #(\d+)\b", out, re.MULTILINE), ["14", "16", "8"], out)
        self.assertIn("issuecomment-17", self.row(out, 16))
        self.assertIn("pullrequestreview-1008", self.row(out, 8))
        for n, reason in [(9, "multiple exact-head"), (10, "CHANGES_REQUESTED"), (11, "shared account"),
                          (12, "COMMENTED"), (13, "unknown or app reviewer"), (15, "multiple exact-head")]:
            self.assertIn(reason, self.row(out, n))
        self.assertIn("pullrequestreview-1009", self.row(out, 9))
        self.assertIn("pullrequestreview-2009", self.row(out, 9))
        self.assertIn("under the opener's login", self.row(out, 12))
        for n in (11, 12, 13):
            self.assertIn(f"https://github.com/{REPO}/pull/{n}#pullrequestreview-{1000 + n}", self.row(out, n))

    def fail_gate(self, n):
        run_id = 4000 + n
        run = self.responses[f"{API}/actions/runs/{run_id}"]["reads"][0]
        run["conclusion"] = "failure"
        checks = self.responses[f"{API}/commits/{sha(n)}/check-runs?check_name=gate&filter=all&per_page=100"]
        checks["reads"][0][0]["check_runs"][0]["conclusion"] = "failure"
        jobs = self.responses[f"{API}/actions/runs/{run_id}/attempts/1/jobs?per_page=100"]["reads"][0][0]["jobs"]
        for job in jobs:
            job["conclusion"] = "failure"
        return run

    def test_conflicts_and_current_failures_leave_the_line_but_pending_ci_stays(self):
        self.add_pull(8, [issue_comment(8, 8, 8, "/land")], mergeable=False, mergeable_state="dirty")
        self.add_pull(9, [issue_comment(9, 9, 9, "/land")])
        self.fail_gate(9)
        self.add_pull(10, [issue_comment(10, 10, 10, "/land")], ci=None)
        self.add_pull(11, [issue_comment(11, 11, 11, "/land")])
        out = self.collect()
        self.assertEqual(re.findall(r"^request #(\d+)\b", out, re.MULTILINE), ["10", "11"], out)
        self.assertIn("merge conflict", self.row(out, 8))
        self.assertIn("failed exact-head gate", self.row(out, 9))
        self.assertIn("/runs/4009/attempts/1", self.row(out, 9))
        self.assertIn("missing exact-head gate", self.row(out, 10))
        self.assertIn("request #10", self.collect("--limit", "1"))

    def test_a_pending_latest_run_or_attempt_suppresses_the_old_failure(self):
        for n in (8, 9, 10):
            self.add_pull(n, [issue_comment(n, n, n, "/land")])
            run = self.fail_gate(n)
            newer = dict(run, status="in_progress", conclusion=None,
                         id=run["id"] + int(n == 9), run_attempt=1 + int(n == 8))
            self.response(f"{API}/actions/workflows/ci.yml/runs?event=pull_request&head_sha={sha(n)}&per_page=1",
                          {"total_count": 1, "workflow_runs": [newer]})
        out = self.collect()
        self.assertEqual(re.findall(r"^request #(\d+)\b", out, re.MULTILINE), ["8", "9", "10"], out)
        for n in (8, 9, 10):
            self.assertIn("latest PR workflow", self.row(out, n))
            self.assertNotIn("failed", self.row(out, n))

    def test_spec_route_label_must_agree_across_open_list_and_detail(self):
        for n, listed, detail in [(8, True, False), (9, False, True), (10, True, True)]:
            label = [{"name": "spec-approved"}]
            p = self.add_pull(n, [issue_comment(n, n, n, "/land")], labels=label if listed else [])
            self.response(f"{API}/pulls/{n}", dict(p, labels=label if detail else []))
        out = self.collect()
        self.assertNotRegex(out, r"(?m)^request #")
        self.assertIn("spec-approved differs", self.row(out, 8))
        self.assertIn("spec-approved differs", self.row(out, 9))
        self.assertIn("protected or spec", self.row(out, 10))

    def test_unbound_required_gate_is_unknown(self):
        self.branch["protection"]["required_status_checks"]["checks"][0]["app_id"] = -1
        self.add_pull(8, [issue_comment(8, 8, 8, "/land")])
        row = self.row(self.collect(), 8)
        self.assertIn("required app-bound gate unavailable", row)
        self.assertNotIn("observed gate and prove success", row)

    def test_empty_or_incomplete_collection(self):
        self.response(OPEN, [[]], paged=True)
        self.assertIn("shown 0 of 0 rows", self.collect())
        p = self.add_pull(8, [])
        self.response(OPEN, [[p]], paged=True)
        no_requests = self.collect()
        self.assertIn("shown 0 of 0 rows", no_requests)
        self.assertNotRegex(no_requests, r"(?m)^(?:request|manual) #")
        self.assertIn(f"{API}/issues/8/comments?per_page=100", (self.root / "calls").read_text())
        self.response(f"{API}/issues/8/comments?per_page=100", None, paged=True)
        result = self.collect(success=False)
        self.assertIn("incomplete", result)
        self.assertNotRegex(result, r"(?m)^request #")

    def test_two_prs_with_tied_request_times_have_no_visible_front(self):
        for n in (8, 9):
            self.add_pull(n, [issue_comment(n, n, 10, "/land")])
        result = self.collect(success=False)
        self.assertIn("timestamp", result.lower())
        self.assertNotRegex(result, r"(?m)^request #")

    def test_changed_evidence_suppresses_order(self):
        p = self.add_pull(8, [issue_comment(8, 8, 8, "/land")])
        for endpoint, replacement in [
            (f"{API}/issues/8/comments?per_page=100", [[issue_comment(8, 9, 9, "/hold")]]),
            (f"{API}/pulls/8/reviews?per_page=100", [[review(8, "CHANGES_REQUESTED")]]),
            (f"{API}/pulls/8/comments?per_page=100", [[], [{"id": 201, "body": "Wait"}]]),
            (f"{API}/actions/workflows/ci.yml/runs?event=pull_request&head_sha={sha(8)}&per_page=1",
             {"total_count": 0, "workflow_runs": []}),
            (f"{API}/stacks?per_page=100", [[{"number": 5, "pull_requests": [{"number": p["number"]}]}]]),
        ]:
            with self.subTest(endpoint=endpoint):
                reply = self.responses[endpoint]
                before = reply["reads"]
                reply["reads"] = [before[0], replacement]
                try:
                    output = self.collect(success=False)
                    self.assertNotRegex(output, r"(?m)^request #")
                    self.assertIn("changed", output.lower())
                finally:
                    reply["reads"] = before

    def test_unstable_head_or_main_suppresses_order(self):
        p = self.add_pull(8, [issue_comment(8, 10, 10, "/land")])
        for change in ("head", "main"):
            with self.subTest(change=change):
                after = dict(p, head=dict(p["head"], sha=sha(99))) if change == "head" else p
                after_main = dict(self.branch, commit={"sha": sha(98)}) if change == "main" else self.branch
                self.response(OPEN, [[p]], [[after]], paged=True)
                self.response(MAIN, self.branch, after_main)
                result = self.collect(success=False)
                self.assertNotRegex(result, r"(?m)^request #")
                self.assertRegex(result, "(?i)changed|moved|incomplete|unstable")


if __name__ == "__main__":
    unittest.main()
