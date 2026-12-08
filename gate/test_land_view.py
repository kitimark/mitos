import json
from pathlib import Path
import re
import subprocess
import tempfile
import unittest
from urllib.parse import quote

REPO = "kitimark/mitos"
OWNER = {"id": 31288625, "login": "kitimark", "type": "User"}
REPOSITORY = {"id": 1448527965, "full_name": REPO, "owner": OWNER}

ROOT = Path(__file__).resolve().parents[1]
API = f"repos/{REPO}"
OPEN = f"{API}/pulls?state=open&sort=created&direction=asc&per_page=100"
MAIN = f"{API}/branches/main"
BASE = "a" * 40
BUILDER = {"id": 230, "login": "builder", "type": "User"}
BEFORE_PREVIEW = "2026-12-04T11:00:00Z"
LABEL = [{"name": "spec-approved"}]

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


def at(second):
    return second if isinstance(second, str) else f"2026-12-04T14:00:{second:02d}Z"


def issue_comment(number, ident, second, body, *, updated=None):
    return {"id": ident, "body": body, "user": OWNER, "created_at": at(second),
            "updated_at": at(second if updated is None else updated), "performed_via_github_app": None,
            "html_url": f"https://github.com/{REPO}/pull/{number}#issuecomment-{ident}",
            "issue_url": f"https://api.github.com/{API}/issues/{number}"}


def sha(number):
    return f"{number:040x}"


def activity_path(ref):
    return f"{API}/activity?ref={quote('refs/heads/' + ref, safe='')}&direction=desc&per_page=1"


def issue_event(ident, second, kind, **fields):
    return {"id": ident, "event": kind, "created_at": at(second), **fields}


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
                "contexts": ["gate"], "checks": [{"context": "gate", "app_id": 15368}]}}}
        self.response(API, REPOSITORY)
        self.response(MAIN, self.branch)
        self.response(f"{API}/stacks?per_page=100", [[]], paged=True)

    def response(self, path, *reads, paged=False):
        self.responses[path] = {"reads": reads, "paged": paged}

    def run_process(self, args):
        return subprocess.run(args, env=self.env, cwd=self.repo, text=True, input="",
                              capture_output=True, timeout=90, check=False)

    def add_pull(self, number, comments, *, events=(), ci="success", pushed=BEFORE_PREVIEW,
                 head=None, ref=None, **changes):
        head, ref = head or sha(number), ref or f"pr-{number}"
        p = {"number": number, "id": 64 + number, "state": "open", "created_at": "2026-12-01T00:06:09Z",
             "draft": False, "merged": False, "merged_at": None,
             "mergeable": True,
             "mergeable_state": "clean", "head": {"sha": head, "ref": ref, "repo": REPOSITORY},
             "base": {"ref": "main", "sha": BASE, "repo": REPOSITORY}}
        p.update(changes)
        self.response(f"{API}/issues/{number}/events?per_page=100", [list(events)], paged=True)
        self.response(activity_path(ref), [{"id": 3000 + number, "ref": f"refs/heads/{ref}",
                      "activity_type": "push", "timestamp": at(pushed), "before": sha(999),
                      "after": head, "actor": BUILDER}])
        self.pulls.append(p)
        self.response(f"{API}/pulls/{number}", p)
        self.response(f"{API}/issues/{number}/comments?per_page=100", [comments], paged=True)
        self.add_ci(number, head, ref, ci)
        return p

    def add_ci(self, number, head, ref, prove):
        run_id, job_id = 4000 + number, 5000 + number
        run = {"id": run_id, "run_attempt": 1, "path": ".github/workflows/ci.yml",
               "event": "pull_request", "status": "completed", "conclusion": "success",
               "head_sha": head, "repository": REPOSITORY, "head_repository": REPOSITORY,
               "head_branch": ref, "pull_requests": [{"number": number, "head": {"sha": head},
                                                            "base": {"sha": BASE, "ref": "main"}}]}
        gate = {"id": job_id, "name": "gate", "run_attempt": 1, "run_id": run_id,
                "head_sha": head, "status": "completed", "conclusion": "success"}
        check = dict(gate, app={"id": 15368, "slug": "github-actions"},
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

    def requested(self, number, **changes):
        return self.add_pull(number, [issue_comment(number, number, number, "/land")], **changes)

    def assert_requests(self, output, *numbers):
        self.assertEqual(re.findall(r"^request #(\d+)\b", output, re.MULTILINE),
                         [str(number) for number in numbers], output)

    def assert_absent(self, output, *numbers):
        for number in numbers:
            self.assertNotRegex(output, rf"(?m)^(?:request|manual) #{number}\b")

    def assert_manual(self, output, number, reason):
        row = self.row(output, number)
        self.assertTrue(row.startswith("manual "), row)
        self.assertIn(reason.lower(), row.lower())

    def test_preview_fence_excludes_real_804_and_otherwise_ready_historical_commands(self):
        original = issue_comment(804, 7411792440, "2026-12-04T12:41:34Z", "/land")
        ref = "spec/653-derivations-key-injon"
        head = "664e86d1d292e718231ae93e3fa72856e521c585"
        event = issue_event(38212299484, "2026-12-04T12:11:19Z", "head_ref_force_pushed", commit_id=head)
        self.add_pull(804, [original], ref=ref, head=head, pushed="2026-12-04T12:11:18Z", events=[event])
        activity = self.responses[activity_path(ref)]["reads"][0][0]
        activity.update(id=53138655395, before="993b7c79e24635ca4bf25126775e3220a47e5eae",
                        activity_type="force_push", actor=OWNER)
        self.add_pull(8, [issue_comment(8, 7, original["created_at"], "/land")])
        self.add_pull(9, [issue_comment(9, 8, 0, "/land")])
        self.add_pull(10, [issue_comment(10, 9, 0, "/hold")])
        self.add_pull(11, [issue_comment(11, 10, 1, "/land")])
        self.add_pull(12, [issue_comment(12, 11, 1, "/hold")])
        output = self.collect()
        self.assert_requests(output, 11)
        self.assert_absent(output, 804, 8, 9, 10)
        self.assert_manual(output, 12, "/hold")
        self.assertIn("observed required gate success", self.row(output, 11))
        replies = self.responses[f"{API}/issues/804/comments?per_page=100"]
        replies["reads"] = [[[original, issue_comment(804, 7416833021, "2026-12-04T16:03:46Z", "/land")]]]
        fresh = self.collect()
        self.assert_requests(fresh, 11, 804)
        self.assertIn("#issuecomment-7416833021", self.row(fresh, 804))
        self.assertIn("observed required gate success", self.row(fresh, 804))
        self.response(f"{API}/issues/804/events?per_page=100", [[dict(event, commit_id=activity["before"])]],
                      paged=True)
        contradicted = self.collect()
        self.assert_requests(contradicted, 11)
        self.assert_manual(contradicted, 804, "source activity")

    def test_first_current_request_wins_across_pages_holds_repeats_wakes_and_limit(self):
        late = self.add_pull(11, [issue_comment(11, 30, 30, "/land")])
        late["base"]["sha"] = sha(90)
        before = issue_comment(12, 10, 10, "/land")
        repeat = issue_comment(12, 40, 40, "/land")
        self.add_pull(12, [before, repeat], ci=None)
        self.response(f"{API}/issues/12/comments?per_page=100", [[before], [repeat]], paged=True)
        self.add_pull(13, [issue_comment(13, 5, 5, "/land"), issue_comment(13, 6, 6, "/hold"),
                           issue_comment(13, 31, 30, "/land")])
        self.add_pull(14, [issue_comment(14, 14, 14, "/land"), issue_comment(14, 15, 15, "/hold")],
                      labels=[{"name": "land-ready"}])
        self.add_pull(15, [issue_comment(15, 9, 9, "/land"),
                           issue_comment(15, 32, 32, "Please fix this first", updated=37),
                           issue_comment(15, 35, 35, "/land")])
        self.add_pull(16, [], labels=[{"name": "land-ready"}], draft=True)
        output = self.collect()
        self.assert_requests(output, 15, 12, 11, 13)
        self.assert_absent(output, 16)
        for n, ident in ((15, 9), (12, 10), (11, 30), (13, 31)):
            self.assertIn(f"#issuecomment-{ident}", self.row(output, n))
        self.assert_manual(output, 14, "#issuecomment-15")
        self.assertIn("missing exact-head gate", self.row(output, 12))
        self.assertIn("observed required gate success", self.row(output, 11))
        for limit in (0, 1):
            result = self.collect("--limit", str(limit))
            self.assert_requests(result, *([15] if limit else []))
            self.assertNotRegex(result, r"(?m)^manual #")
            self.assertIn(f"scanned 6 open PRs; shown {limit} of 5 rows ({5-limit} omitted)", result)
            self.assertIn(f"{API}/issues/16/comments?per_page=100", (self.root / "calls").read_text())

    def test_only_native_owner_commands_change_state(self):
        self.add_pull(8, [dict(issue_comment(8, 8, 8, "/land"), user=BUILDER, author_association="OWNER")])
        for n, body in ((9, "/land please"), (10, "please /land"), (11, "/LAND"), (12, "/land\n/hold")):
            self.add_pull(n, [issue_comment(n, n, n, body)])
        self.add_pull(13, [issue_comment(13, 13, 13, "/land", updated=15)])
        self.add_pull(14, [dict(issue_comment(14, 14, 14, "/land"), user=dict(OWNER, id=666))])
        self.add_pull(15, [dict(issue_comment(15, 15, 15, "/land"), user=dict(OWNER, login="pretender"))])
        command = issue_comment(16, 16, 16, "/land")
        del command["performed_via_github_app"]
        self.add_pull(16, [command])
        self.add_pull(17, [issue_comment(17, 17, 17, "/land"),
                           dict(issue_comment(17, 30, 30, "/hold"), performed_via_github_app={"id": 99, "slug": "connector"})])
        self.add_pull(18, [issue_comment(18, 18, 18, "/land"),
                           dict(issue_comment(18, 21, 21, "/hold"), user=BUILDER),
                           issue_comment(18, 22, 22, "hold off merging", updated=23)])
        self.add_pull(19, [dict(issue_comment(19, 19, 19, "/land"), user=dict(OWNER, type="Bot"))])
        self.add_pull(20, [dict(issue_comment(20, 20, 20, "/land"),
                                performed_via_github_app={"id": 99, "slug": "connector"})])
        self.add_pull(21, [dict(issue_comment(21, 21, 21, "/land"), performed_via_github_app={})])
        self.add_pull(22, [issue_comment(22, 22, 22, " /land\r\n")])
        self.add_pull(23, [issue_comment(23, 23, 23, "/land"), issue_comment(23, 24, 24, "/hold\r\n")])
        result = self.collect()
        self.assert_requests(result, 17, 18, 22)
        self.assertIn("#issuecomment-17", self.row(result, 17))
        self.assert_absent(result, 8, 9, 10, 11, 12, 20)
        for n, reason in ((13, "edited owner command"), (14, "owner identity"), (15, "owner identity"),
                          (16, "attribution"), (19, "native user"), (21, "attribution"), (23, "owner-account /hold")):
            self.assert_manual(result, n, reason)

    def test_edit_and_uncertainty_are_resolved_only_by_a_strictly_later_owner_command(self):
        for n, updated, later in ((8, 12, 13), (9, 13, 13), (10, 14, 13)):
            self.add_pull(n, [issue_comment(n, 1, 1, "/land"), issue_comment(n, 2, 2, "/hold", updated=updated),
                              issue_comment(n, 30 + n, later, "/land")])
        unknown = issue_comment(11, 3, 3, "/hold")
        del unknown["performed_via_github_app"]
        self.add_pull(11, [issue_comment(11, 2, 2, "/land"), unknown, issue_comment(11, 40, 14, "/hold")])
        self.requested(12)
        out = self.collect()
        self.assert_requests(out, 12, 8)
        self.assertIn("issuecomment-38", self.row(out, 8))
        for n in (9, 10):
            self.assert_manual(out, n, "edited")
        self.assert_manual(out, 11, "issuecomment-40")

    def test_head_activity_and_lifecycle_require_a_newer_command(self):
        self.requested(8, pushed=9)
        self.requested(9, pushed=9)
        self.add_pull(10, [issue_comment(10, 7, 7, "/land"), issue_comment(10, 20, 20, "/land")], pushed=10)
        self.requested(11)
        self.response(activity_path("pr-11"), [])
        self.requested(12)
        self.responses[activity_path("pr-12")]["reads"][0][0]["after"] = sha(99)
        self.requested(13, events=[issue_event(1, 13, "base_ref_changed")])
        self.add_pull(14, [issue_comment(14, 8, 8, "/land"), issue_comment(14, 22, 22, "/land")],
                      events=[issue_event(2, 11, "closed"), issue_event(3, 12, "reopened")])
        self.requested(15)
        self.response(f"{API}/issues/15/events?per_page=100", None, paged=True)
        self.requested(16)
        self.response(activity_path("pr-16"), None)
        self.requested(17)
        self.responses[activity_path("pr-17")]["reads"][0][0]["ref"] = "refs/heads/unrelated"
        resets = ["base_ref_changed", "automatic_base_change_succeeded", "closed", "reopened",
                  "convert_to_draft", "ready_for_review"]
        for n, kind in enumerate(resets, 18):
            self.add_pull(n, [issue_comment(n, 100 + n, 6, "/land")], events=[issue_event(n, 7, kind)])
        out = self.collect()
        self.assert_requests(out, 10, 14)
        for n in range(18, 18 + len(resets)):
            self.assert_manual(out, n, "fresh /land")
        for n, ident in ((10, 20), (14, 22)):
            self.assertIn(f"#issuecomment-{ident}", self.row(out, n))
        for n, reason in ((8, "fresh /land"), (9, "fresh /land"), (11, "source activity"),
                          (12, "source activity"), (13, "fresh /land"), (15, "event"),
                          (16, "source activity"), (17, "source activity")):
            self.assert_manual(out, n, reason)

    def test_visible_head_movements_require_newer_branch_activity_and_then_a_command(self):
        movements = ("head_ref_force_pushed", "head_ref_restored", "head_ref_deleted")
        for n, kind in enumerate(movements, 10):
            self.add_pull(n, [issue_comment(n, n, 8, "/land"), issue_comment(n, n + 20, 20, "/land")],
                          pushed=7, events=[issue_event(n, 9, kind, commit_id=sha(n))])
        self.requested(13, pushed=9, events=[issue_event(1, 9, "head_ref_force_pushed", commit_id=sha(99))])
        self.requested(14, pushed=12, events=[issue_event(1, 8, "head_ref_deleted"),
                                              issue_event(2, 9, "head_ref_restored")])
        self.requested(15, pushed=16, events=[issue_event(1, 9, "head_ref_force_pushed", commit_id=sha(99))])
        self.requested(16, events=[{"id": 1, "event": "head_ref_restored"}])
        self.requested(17, events=[issue_event(1, "invalid", "head_ref_force_pushed")])
        self.requested(18, pushed=10, events=[issue_event(1, 9, "head_ref_restored"),
                                               issue_event(2, 11, "head_ref_force_pushed", commit_id=sha(18))])
        out = self.collect()
        self.assert_requests(out, 14)
        for n in (10, 11, 12, 13, 18):
            self.assert_manual(out, n, "source activity")
        self.assert_manual(out, 15, "fresh /land")
        for n in (16, 17):
            self.assert_manual(out, n, "event history")

    def test_only_one_matching_force_push_can_corroborate_source_activity(self):
        kind = "head_ref_force_pushed"
        for n, command, events in (
            (7, 8, [issue_event(1, 7, kind, commit_id=sha(7))]),
            (8, 8, [issue_event(1, 8, kind, commit_id=sha(8))]),
            (9, 6, [issue_event(1, 7, kind, commit_id=sha(9))]),
            (10, 9, [issue_event(1, 7, kind, commit_id=sha(99))]),
            (11, 9, [issue_event(1, 6, kind, commit_id=sha(99)), issue_event(2, 7, kind, commit_id=sha(11))]),
            (12, 9, [issue_event(1, 6, kind, commit_id=sha(12)), issue_event(2, 7, kind, commit_id=sha(12))]),
            (13, 9, [issue_event(1, 6, "head_ref_deleted"), issue_event(2, 7, "head_ref_restored", commit_id=sha(13))]),
            (14, 9, [issue_event(1, 7, kind)]),
            (15, 9, [issue_event(1, 7, kind, commit_id="invalid")]),
            (16, 9, [issue_event(1, 7, kind, commit_id=sha(16))]),
            (17, 9, [issue_event(1, 7, kind, commit_id=sha(17))]),
            (18, 9, [issue_event(1, 7, kind, commit_id=sha(0))]),
            (19, 9, [issue_event(1, 4, kind, commit_id=sha(0))]),
        ):
            self.add_pull(n, [issue_comment(n, n, command, "/land")], pushed=5, events=events)
            activity = self.responses[activity_path(f"pr-{n}")]["reads"][0][0]
            if n != 16:
                activity["activity_type"] = "force_push"
            if n == 17:
                activity["after"] = sha(99)
        result = self.collect()
        self.assert_requests(result, 7)
        for n in (8, 9):
            self.assert_manual(result, n, "fresh /land")
        for n in (10, 11, 12, 13, 16, 17):
            self.assert_manual(result, n, "source activity")
        for n in (14, 15, 18, 19):
            self.assert_manual(result, n, "event history")

    def test_changed_force_push_identity_or_commit_suppresses_the_scan(self):
        event = issue_event(11, 7, "head_ref_force_pushed", commit_id=sha(8))
        self.requested(8, pushed=6, events=[event])
        self.responses[activity_path("pr-8")]["reads"][0][0]["activity_type"] = "force_push"
        for change in ({"id": 12}, {"commit_id": sha(99)}):
            self.response(f"{API}/issues/8/events?per_page=100", [[event]], [[dict(event, **change)]], paged=True)
            self.assertIn("issue events changed on #8", self.collect(success=False))

    def test_latest_source_activity_identifies_a_real_branch_update(self):
        zero = "0" * 40
        cases = [
            ("branch_creation", zero), ("force_push", sha(999)), ("push", sha(999)),
            ("pr_merge", sha(999)), ("branch_deletion", sha(999)), ("branch_creation", sha(999)),
            ("push", zero), ("force_push", zero), ("push", sha(16)), ("push", "unknown"),
        ]
        for n, (kind, before) in enumerate(cases, 8):
            self.requested(n)
            observed = self.responses[activity_path(f"pr-{n}")]["reads"][0][0]
            observed.update(activity_type=kind, before=before)
        out = self.collect()
        self.assert_requests(out, 8, 9, 10)
        for n in range(11, 8 + len(cases)):
            self.assert_manual(out, n, "source activity")

    def test_owner_requests_need_only_the_external_required_gate(self):
        first = self.requested(7, labels=LABEL)
        second = self.requested(8)
        self.response(f"{API}/pulls/7", dict(first, labels=[], updated_at=at(9)))
        self.response(OPEN, [[first, second]], [[dict(first, labels=None, updated_at=at(10)), second]], paged=True)
        self.response(f"{API}/issues/7/events?per_page=100", [[{"id": 1, "event": "labeled"}]],
                      [[{"id": 2, "event": "unlabeled"}]], paged=True)
        self.response(f"{API}/issues/7/comments?per_page=100",
                      [[issue_comment(7, 7, 7, "/land")]],
                      [[issue_comment(7, 7, 7, "/land"), issue_comment(7, 17, 17, "review")]], paged=True)
        self.assert_requests(self.collect(), 7, 8)
        self.fail_gate(7)
        result = self.collect()
        self.assert_requests(result, 8)
        self.assert_manual(result, 7, "failed exact-head gate")

    def test_closed_merged_and_unrequested_prs_are_absent(self):
        self.add_pull(12, [], labels=LABEL)
        self.add_pull(15, [issue_comment(15, 15, 15, "/land")], state="closed")
        self.add_pull(16, [issue_comment(16, 16, 16, "/land")], state="closed", merged=True, merged_at=at(17))
        out = self.collect()
        self.assert_absent(out, 12, 15, 16)
        calls = (self.root / "calls").read_text()
        for n in (15, 16):
            self.assertNotIn(f"{API}/issues/{n}/comments?", calls)

    def test_ci_and_mergeability_reads_are_exact(self):
        self.requested(8, ci="skipped", labels=LABEL, events=[issue_event(1, 7, "labeled")])
        self.requested(9, mergeable=None)
        self.requested(10)
        jobs = self.responses[f"{API}/actions/runs/4010/attempts/1/jobs?per_page=100"]["reads"][0][0]
        jobs["jobs"] = jobs["jobs"][:1]
        jobs["total_count"] = 1
        self.requested(11)
        run = self.responses[f"{API}/actions/runs/4011"]["reads"][0]
        run["pull_requests"][0]["base"]["sha"] = sha(99)
        for n, field, new in ((12, "id", 9012), (13, "run_attempt", 2)):
            self.requested(n)
            latest = dict(self.responses[f"{API}/actions/runs/{4000+n}"]["reads"][0], **{field: new})
            self.response(f"{API}/actions/workflows/ci.yml/runs?event=pull_request&head_sha={sha(n)}&per_page=1",
                          {"total_count": 2, "workflow_runs": [latest]})
        self.requested(14)
        self.response(f"{API}/stacks?per_page=100", [[{"number": 4, "pull_requests": [{"number": 14}]}]],
                      paged=True)
        p = self.requested(15)
        self.response(f"{API}/pulls/15", dict(p, base=dict(p["base"], sha=sha(90))))
        out = self.collect()
        self.assert_requests(out, 8, 9, 10, 11, 12, 13)
        skipped = self.row(out, 8)
        self.assertIn(f"observed required gate success https://github.com/{REPO}/actions/runs/4008/attempts/1", skipped)
        self.assertNotIn("wait:", skipped)
        for n, reason in ((9, "mergeability unresolved"), (11, "pending exact-head CI"),
                          (12, "latest PR workflow"), (13, "latest PR workflow")):
            self.assertIn(reason, self.row(out, n))
        self.assertIn("observed required gate success", self.row(out, 10))
        self.assert_manual(out, 14, "stack member")
        self.assert_manual(out, 15, "moved or unavailable")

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
        self.requested(12, mergeable=False, mergeable_state="unknown")
        self.requested(13, mergeable=None, mergeable_state="dirty")
        self.add_pull(10, [issue_comment(10, 10, 10, "/land")], ci=None)
        self.add_pull(11, [issue_comment(11, 11, 11, "/land")])
        out = self.collect()
        self.assertEqual(re.findall(r"^request #(\d+)\b", out, re.MULTILINE), ["10", "11"], out)
        for n in (8, 12, 13):
            self.assert_manual(out, n, "merge conflict")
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

    def test_latest_ci_fields_must_agree_before_reporting_success_or_failure(self):
        for n, field, replacement in ((8, "head_sha", sha(99)), (9, "total_count", 0),
                                      (10, "conclusion", "failure"), (11, "conclusion", "success")):
            self.requested(n)
            if n == 11:
                self.fail_gate(n)
            run = self.responses[f"{API}/actions/runs/{4000+n}"]["reads"][0]
            latest = {"total_count": 1, "workflow_runs": [dict(run)]}
            if field == "total_count":
                latest[field] = replacement
            else:
                latest["workflow_runs"][0][field] = replacement
            self.response(f"{API}/actions/workflows/ci.yml/runs?event=pull_request&head_sha={sha(n)}&per_page=1",
                          latest)
        out = self.collect()
        self.assert_requests(out, 8, 9, 10, 11)
        for n in range(8, 12):
            row = self.row(out, n)
            self.assertIn("wait: latest PR workflow", row)
            self.assertNotIn("observed required gate success", row)
            self.assertNotIn("failed exact-head", row)

    def test_unbound_required_gate_is_unknown(self):
        self.requested(8)
        for app_id in (-1, 990):
            with self.subTest(app_id=app_id):
                self.branch["protection"]["required_status_checks"]["checks"][0]["app_id"] = app_id
                row = self.row(self.collect(), 8)
                self.assertIn("required app-bound gate unavailable", row)
                self.assertNotIn("observed required gate success", row)

    def test_personal_repository_identity_is_required(self):
        self.requested(8)
        for owner in (dict(OWNER, type="Organization"), dict(OWNER, id=0), dict(OWNER, login="kitimark-other")):
            with self.subTest(owner=owner):
                self.response(API, dict(REPOSITORY, owner=owner))
                output = self.collect(success=False)
                self.assertIn("owner identity", output.lower())
                self.assertNotRegex(output, r"(?m)^request #")

    def test_incomplete_lifecycle_reads_cannot_leave_an_old_request_current(self):
        for n, event in enumerate((
            {"id": 1}, {"id": 1, "event": "reopened"},
            {"id": 1, "event": "reopened", "created_at": "yesterday"},
        ), 8):
            self.requested(n, events=[event])
        out = self.collect()
        self.assert_requests(out)
        for n in (8, 9, 10):
            self.assert_manual(out, n, "lifecycle event history")

    def test_draft_fork_retarget_and_changed_detail_are_blocked(self):
        self.requested(7, draft=True)
        fork = self.requested(8)
        fork["head"] = dict(fork["head"], repo=dict(REPOSITORY, full_name="other/mitos"))
        retarget = self.requested(9)
        retarget["base"] = dict(retarget["base"], ref="other")
        for n, patch in enumerate((
            {"draft": True}, {"merged": True}, {"number": 998}, {"state": "closed"},
        ), 10):
            detail = self.requested(n)
            self.response(f"{API}/pulls/{n}", dict(detail, **patch))
        for n, side, field, value in ((14, "head", "ref", "other"), (15, "head", "sha", sha(999)),
                                      (16, "base", "ref", "other"), (17, "base", "sha", "bad")):
            detail = self.requested(n)
            self.response(f"{API}/pulls/{n}", dict(detail, **{side: dict(detail[side], **{field: value})}))
        out = self.collect()
        self.assert_requests(out)
        for n, reason in ((7, "draft"), (8, "fork"), (9, "non-main")):
            self.assert_manual(out, n, reason)
        for n in range(10, 18):
            self.assert_manual(out, n, "moved or unavailable")

    def test_list_and_detail_source_and_target_must_identify_the_fetched_repository(self):
        for n, side, ident in ((8, "head", None), (9, "base", 42), (10, "head", 0), (11, "base", None)):
            p = self.requested(n)
            p[side] = dict(p[side], repo=dict(REPOSITORY, id=ident))
        self.requested(12)
        out = self.collect()
        self.assert_requests(out, 12)
        for n in range(8, 12):
            self.assert_manual(out, n, "moved or unavailable")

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

    def test_changed_evidence_suppresses_order(self):
        p = self.add_pull(8, [issue_comment(8, 8, 8, "/land")])
        for endpoint, replacement in [
            (f"{API}/issues/8/comments?per_page=100", [[issue_comment(8, 9, 9, "/hold")]]),
            (f"{API}/issues/8/events?per_page=100", [[issue_event(20, 20, "closed")]]),
            (activity_path("pr-8"), []),
            (API, dict(REPOSITORY, owner=dict(OWNER, id=333))),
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
