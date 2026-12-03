import copy
import hashlib
import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from urllib.parse import parse_qs, urlencode, urlsplit

from review_receipts import (API, BOT, GATE, MAX_STATUS_ID, EvidenceUnavailable, Response, ReviewReceipts,
                             run_gate)


REPO = "example/mitos"
REPO_ID = 41
PR = 17
HEAD = "b" * 40
OLD = "a" * 40
PRIOR = "c" * 40
REF = "refs/heads/review/topic"
PREFIX = f"/repos/{REPO}"
BOT_USER = {"login": BOT, "id": 99, "type": "Bot"}
USER = {"login": "fixture-publisher", "id": 101, "type": "User"}
REPOSITORY = {"full_name": REPO, "id": REPO_ID, "owner": {"login": "example", "id": 71}}


def at(second):
    return f"2026-12-01T10:00:{second:02d}Z"


def pull(sha, pr=PR, ref=REF):
    return {"number": pr, "id": 64 + pr, "created_at": at(10), "state": "open",
            "head": {"sha": sha, "ref": ref.removeprefix("refs/heads/"), "repo": REPOSITORY},
            "base": {"ref": "main", "repo": REPOSITORY}}


def push(ident, second, before, after, kind="push", ref=REF):
    return {"id": ident, "timestamp": at(second), "ref": ref, "activity_type": kind,
            "actor": USER, "before": before, "after": after}


def publication(ident, second, head, result, reviewer="reviewer-a", user=USER, pr=PR):
    body = {"v": 1, "repo": REPO, "pr": pr, "head": head, "reviewer": reviewer, "result": result,
            "findings": "Fixture review with a Unicode finding Ω.", "evidence": "Saved fixture evidence."}
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "review.json"
        path.write_text(json.dumps({"pull": pull(head, pr), "publication": body}))
        rendered = subprocess.check_output([GATE, "review", "render", path], text=True)
    comment = {"id": ident, "body": rendered, "user": user, "created_at": at(second),
               "updated_at": at(second), "issue_url": f"{API}{PREFIX}/issues/{pr}"}
    return {"action": "created", "issue": {"number": pr, "pull_request": {"url": f"{API}{PREFIX}/pulls/{pr}"}},
            "repository": REPOSITORY, "sender": user, "comment": comment}


def status(sha, ident, context="tests"):
    return {"id": ident, "context": context, "creator": USER, "url": f"{API}{PREFIX}/statuses/{sha}",
            "target_url": None, "description": "fixture status", "state": "success"}


class FixtureGitHub:
    def __init__(self, pr=PR, ref=REF):
        self.pr = pr
        self.ref = ref
        self.current = pull(HEAD, pr, ref)
        self.opened = {"action": "opened", "number": pr, "repository": REPOSITORY,
                       "pull_request": pull(OLD, pr, ref)}
        self.activity = [push(6, 30, OLD, HEAD, "force_push", ref), push(5, 2, PRIOR, OLD, ref=ref)]
        self.comments = []
        self.statuses = {HEAD: [], OLD: []}
        self.calls = []
        self.writes = []
        self.next_status_id = None
        self.transform_get = lambda route, response: response
        self.transform_post = lambda sha, response: response

    def page(self, path, query, values, size, cursor):
        token = query.pop(cursor, None)
        index = 0
        if token:
            index = int(token[0]) - 1 if cursor == "page" else int(token[0].removeprefix("opaque:"))
        start = index * size
        link = ""
        if start + size < len(values):
            query[cursor] = ["opaque:" + str(index + 1) if cursor == "after" else str(index + 2)]
            alias = path.replace(PREFIX, f"/repositories/{REPO_ID}")
            link = f'<{API}{alias}?{urlencode(query, doseq=True)}>; rel="next"'
        return Response(200, values[start : start + size], link)

    def get(self, route):
        self.calls.append(route)
        url = urlsplit(route)
        query = parse_qs(url.query)
        if url.path == "/users/mitos-pr-updater%5Bbot%5D":
            response = Response(200, BOT_USER)
        elif url.path == f"{PREFIX}/pulls/{self.pr}":
            response = Response(200, self.current)
        else:
            page_size = int(query["per_page"][0])
            if url.path == f"{PREFIX}/activity":
                assert query["ref"] == [self.ref] and query["direction"] == ["desc"]
                response = self.page(url.path, query, self.activity, 1, "after")
            elif url.path == f"{PREFIX}/issues/{self.pr}/comments":
                response = self.page(url.path, query, self.comments, 1, "page")
            else:
                assert url.path.startswith(f"{PREFIX}/commits/") and url.path.endswith("/statuses")
                response = self.page(url.path, query, self.statuses[url.path.split("/")[-2]], page_size, "page")
        return self.transform_get(route, copy.deepcopy(response))

    def post(self, route, payload):
        sha = route.rsplit("/", 1)[-1]
        assert route == f"{PREFIX}/statuses/{sha}"
        assert set(payload) == {"context", "description", "state", "target_url"}
        self.writes.append((sha, payload))
        ident = self.next_status_id or (1001 + len(self.writes))
        row = dict(payload, id=ident, creator=BOT_USER, url=f"{API}{route}")
        self.statuses[sha].insert(0, row)
        return self.transform_post(sha, Response(201, copy.deepcopy(row)))


class ReviewReceiptFlow(unittest.TestCase):
    def setUp(self):
        self.api = FixtureGitHub()
        self.receipts = ReviewReceipts(REPO, REPO_ID, BOT_USER["id"], self.api.get)

    def record(self, event):
        return self.receipts.record(self.api.opened, event, self.api.post)

    def read(self):
        return self.receipts.read(self.api.opened)

    def test_writes_reads_and_retains_adverse_reviews_in_original_order(self):
        fail = publication(20, 20, OLD, "fail")
        other = dict(USER, id=102, login="another-publisher")
        hold = publication(21, 20, OLD, "hold", "reviewer-b", other)
        passed = publication(22, 40, HEAD, "pass")
        waiting = publication(23, 41, HEAD, "pass")
        self.api.comments = [e["comment"] for e in (fail, hold, passed, waiting)]
        self.api.statuses[OLD] = [status(OLD, i) for i in range(101, 0, -1)]

        self.record(hold)
        self.record(fail)
        self.record(passed)
        live = self.read()
        self.assertEqual(live["heads"], [HEAD, OLD])
        self.assertEqual([r["result"] for r in live["reviews"]], ["fail", "hold", "pass"])
        self.assertEqual(live["unreceipted"], [23])
        self.assertTrue(all(r["publication"]["findings"].endswith("Ω.") for r in live["reviews"]))
        self.assertEqual([(head, row["state"]) for head, row in self.api.writes],
                         [(OLD, "error"), (OLD, "failure"), (HEAD, "success")])
        for route in ("/activity?", f"/commits/{OLD}/statuses?", f"/issues/{PR}/comments?"):
            self.assertTrue(any(route in c and ("after=" in c or "page=2" in c) for c in self.api.calls))
        self.assertTrue(any(f"/issues/{PR}/comments?" in c and "page=4" in c for c in self.api.calls))

        self.api.statuses[OLD][:0] = [status(OLD, ident) for ident in range(2200, 2100, -1)]
        edited = dict(hold["comment"], body="Edited for the fixture.", updated_at=at(45))
        self.api.comments = [edited, passed["comment"], waiting["comment"]]
        latest = self.read()
        for idx, event in enumerate((fail, hold)):
            review = latest["reviews"][idx]
            body = event["comment"]["body"].encode()
            self.assertIsNone(review["publication"])
            self.assertEqual(review["body_sha256"], hashlib.sha256(body).hexdigest())
            self.assertEqual((review["review_id"], review["order"], review["head"], review["publisher_id"]),
                             (20 + idx, 20 + idx, OLD, event["sender"]["id"]))
            self.assertEqual((review["reviewer"], review["result"]),
                             (("reviewer-a", "fail"), ("reviewer-b", "hold"))[idx])
        self.assertEqual(latest, self.record(fail))
        self.assertEqual(len(self.api.writes), 3)

    def test_requires_complete_history_and_a_stable_pull(self):
        event = publication(20, 20, OLD, "fail")
        self.api.transform_get = lambda route, response: Response(503, {}) if "after=" in route else response
        with self.assertRaisesRegex(EvidenceUnavailable, "unread GitHub listing page"):
            self.record(event)
        self.api.transform_get = lambda route, response: response
        anchor = self.api.activity.pop()
        with self.assertRaisesRegex(EvidenceUnavailable, "missing activity before PR opening"):
            self.record(event)
        self.api.activity.append(anchor)
        self.api.activity[0]["activity_type"] = "branch_creation"
        with self.assertRaisesRegex(EvidenceUnavailable, "lifetime changed"):
            self.read()
        self.api.activity[0]["activity_type"] = "force_push"
        self.api.transform_get = lambda route, response: (
            Response(200, pull(OLD)) if route.endswith(f"/pulls/{PR}") else response)
        with self.assertRaisesRegex(EvidenceUnavailable, "incomplete PR head history"):
            self.read()

        def advancing_pull(route, response):
            if route.endswith(f"/pulls/{PR}"):
                self.api.current = pull(OLD)
            return response

        self.api.transform_get = advancing_pull
        with self.assertRaisesRegex(EvidenceUnavailable, "PR moved during"):
            self.record(event)
        self.assertEqual(self.api.writes, [])

    def test_requires_github_account_and_creation_coordinates(self):
        event = publication(20, 20, OLD, "hold")
        self.api.transform_get = lambda route, response: (
            Response(200, dict(BOT_USER, id=103)) if route.startswith("/users/") else response)
        with self.assertRaisesRegex(EvidenceUnavailable, "unexpected receipt writer account"):
            self.record(event)
        self.api.transform_get = lambda route, response: response
        with self.assertRaisesRegex(EvidenceUnavailable, "wrong review creation event"):
            self.record(dict(event, sender={"login": "fixture-proxy", "id": 27}))
        with self.assertRaisesRegex(EvidenceUnavailable, "wrong PR opening event"):
            self.receipts.record(dict(self.api.opened, action="synchronize"), event, self.api.post)
        ambiguous = publication(20, 30, HEAD, "hold")
        with self.assertRaisesRegex(EvidenceUnavailable, "Lean review contract refused witness"):
            self.record(ambiguous)
        self.assertEqual(self.api.writes, [])

    def test_retries_uncertain_write_from_readback_without_appending_again(self):
        event = publication(20, 20, OLD, "fail")
        self.api.comments = [event["comment"]]
        self.api.transform_post = lambda sha, response: Response(503, {})
        with self.assertRaisesRegex(EvidenceUnavailable, "status write response mismatch"):
            self.record(event)
        self.api.transform_post = lambda sha, response: response
        self.assertEqual(self.record(event)["reviews"][0]["review_id"], 20)
        self.assertEqual(len(self.api.writes), 1)

    def test_requires_exact_post_and_readback_and_retains_previous_rows(self):
        old = publication(19, 20, OLD, "hold")
        new = publication(20, 40, HEAD, "fail")
        self.record(old)

        def hide_new(sha, response):
            self.api.statuses[sha].clear()
            return response

        self.api.transform_post = hide_new
        with self.assertRaisesRegex(EvidenceUnavailable, "receipt absent from status readback"):
            self.record(new)

        def hide_old(sha, response):
            self.api.statuses[OLD].clear()
            return response

        self.api.transform_post = hide_old
        with self.assertRaisesRegex(EvidenceUnavailable, "prior receipts absent"):
            self.record(new)

    def test_two_status_ids_hold_readback_and_retry_but_retain_the_adverse_result(self):
        event = publication(20, 20, OLD, "hold")
        self.api.comments = [event["comment"]]

        def duplicate_after_post(sha, response):
            duplicate = dict(response.body, id=700)
            self.api.statuses[sha].extend(status(sha, n) for n in range(1, 100))
            self.api.statuses[sha].append(duplicate)
            return response

        self.api.transform_post = duplicate_after_post
        with self.assertRaisesRegex(EvidenceUnavailable, "ambiguous receipt statuses"):
            self.record(event)
        self.api.comments.clear()
        with self.assertRaisesRegex(EvidenceUnavailable, "ambiguous receipt statuses"):
            self.record(event)
        self.assertEqual(len(self.api.writes), 1)
        row, = self.read()["reviews"]
        self.assertEqual((row["review_id"], row["head"], row["result"], row["publication"]),
                         (20, OLD, "hold", None))

    def test_only_the_same_publication_by_the_receipt_writer_counts_toward_uniqueness(self):
        event = publication(20, 20, OLD, "fail")
        self.api.comments = [event["comment"]]
        _, written = self.receipts.record_with_readback(self.api.opened, event, self.api.post)
        self.api.statuses[OLD].extend([
            dict(written, id=701, target_url=f"https://github.com/{REPO}/pull/{PR + 1}#issuecomment-20"),
            dict(written, id=702, creator=USER),
            dict(written, id=703, context="other/check"),
        ])
        self.api.comments = [dict(event["comment"], body="Edited fixture note.", updated_at=at(46))]
        folded, confirmed = self.receipts.record_with_readback(self.api.opened, event, self.api.post)
        self.assertEqual(confirmed, written)
        row, = folded["reviews"]
        self.assertEqual((row["review_id"], row["head"], row["result"], row["publication"]),
                         (20, OLD, "fail", None))
        self.assertEqual(len(self.api.writes), 1)

    def test_refuses_conflicting_receipt_or_full_context_before_write(self):
        event = publication(20, 20, OLD, "fail")
        self.api.statuses[OLD] = [status(OLD, n, "MITOS/REVIEW/V1/reviewer-a") for n in range(900, 0, -1)]
        with self.assertRaisesRegex(EvidenceUnavailable, "context is full"):
            self.record(event)
        self.api.statuses[OLD].pop()
        self.record(event)
        changed = publication(20, 20, OLD, "hold")
        with self.assertRaisesRegex(EvidenceUnavailable, "conflicting receipt"):
            self.record(changed)
        self.assertEqual(len(self.api.writes), 1)

    def test_refuses_inconsistent_order_before_append(self):
        self.record(publication(20, 40, HEAD, "pass"))
        with self.assertRaisesRegex(EvidenceUnavailable, "inconsistent receipt order"):
            self.record(publication(21, 20, OLD, "fail"))
        self.assertEqual(len(self.api.writes), 1)

    def test_refuses_unread_status_or_comment_page_before_append(self):
        event = publication(20, 20, OLD, "hold")
        self.api.statuses[OLD] = [status(OLD, n) for n in range(101, 0, -1)]
        self.api.comments = [event["comment"], publication(21, 40, HEAD, "pass")["comment"]]
        for unreachable in (f"/commits/{OLD}/statuses", f"/issues/{PR}/comments"):
            with self.subTest(listing=unreachable):
                self.api.transform_get = lambda route, response: (
                    Response(503, {}) if unreachable in route and "page=2" in route else response)
                with self.assertRaisesRegex(EvidenceUnavailable, "unread GitHub listing page"):
                    self.record(event)
        self.assertEqual(self.api.writes, [])

    def test_rejects_write_response_without_the_configured_bot_attribution(self):
        event = publication(20, 20, OLD, "hold")

        for account in (dict(BOT_USER, id=USER["id"]), dict(BOT_USER, login=USER["login"])):
            with self.subTest(writer=account):
                self.api.statuses[OLD].clear()
                self.api.transform_post = lambda sha, response: Response(201, dict(response.body, creator=account))
                with self.assertRaisesRegex(EvidenceUnavailable, "status write response mismatch"):
                    self.record(event)

    def test_refuses_a_continuation_for_a_different_listing(self):
        def wrong_link(route, response):
            if not response.link:
                return response
            return Response(response.status, response.body, response.link.replace("/activity?", "/issues?"))

        self.api.transform_get = wrong_link
        with self.assertRaisesRegex(EvidenceUnavailable, "wrong GitHub next page endpoint"):
            self.read()
        self.assertFalse(any(c.startswith(f"{PREFIX}/issues?") for c in self.api.calls))

    def test_requires_reported_status_id_to_be_visible(self):
        event = publication(20, 20, OLD, "hold")
        self.api.transform_post = lambda sha, response: Response(201, dict(response.body, id=9000))
        with self.assertRaisesRegex(EvidenceUnavailable, "receipt absent from status readback"):
            self.record(event)

    def test_refuses_a_changed_ref_or_ambiguous_opening_second(self):
        self.api.current["head"]["ref"] = "review/renamed-topic"
        with self.assertRaisesRegex(EvidenceUnavailable, "PR opening binding changed"):
            self.read()
        self.api.current["head"]["ref"] = "review/topic"
        self.api.activity[1]["timestamp"] = at(10)
        with self.assertRaisesRegex(EvidenceUnavailable, "ambiguous activity at PR opening"):
            self.read()

    def test_refuses_a_repeated_id_or_exhausted_activity_bound(self):
        first, second = self.api.activity
        self.api.activity[1] = dict(second, id=first["id"])
        with self.assertRaisesRegex(EvidenceUnavailable, "duplicate GitHub listing id"):
            self.read()
        self.api.activity[1:] = [dict(second, id=ident) for ident in range(40, 60)]
        with self.assertRaisesRegex(EvidenceUnavailable, "incomplete GitHub listing at page bound"):
            self.read()

    def test_readback_allows_the_prior_publication_to_change(self):
        old = publication(20, 20, OLD, "hold")
        new = publication(21, 40, HEAD, "pass")
        self.api.comments = [old["comment"], new["comment"]]
        self.record(old)

        def edit_old_comment(sha, response):
            self.api.comments[0] = dict(old["comment"], body="Updated fixture note.", updated_at=at(46))
            return response

        self.api.transform_post = edit_old_comment
        reviews = self.record(new)["reviews"]
        self.assertEqual([r["result"] for r in reviews], ["hold", "pass"])
        self.assertIsNone(reviews[0]["publication"])
        self.assertIsNotNone(reviews[1]["publication"])

    def test_reserves_a_slot_in_the_status_listing(self):
        prior = publication(20, 20, OLD, "fail")
        pending = publication(21, 21, OLD, "hold", "reviewer-b")
        self.api.comments = [prior["comment"], pending["comment"]]
        first = self.record(prior)
        self.api.statuses[OLD].append(status(OLD, 1))
        with patch("review_receipts.PAGE_SIZE", 2), patch("review_receipts.STATUS_PAGE_LIMIT", 1):
            original = copy.deepcopy(self.api.statuses)
            with self.assertRaisesRegex(EvidenceUnavailable, "receipt would exceed the status listing bound"):
                self.record(pending)
            self.assertEqual(self.api.statuses, original)
            self.assertEqual(len(self.api.writes), 1)
            self.assertEqual(self.read(), first)
            self.assertEqual(self.record(prior), first)
            self.api.statuses[OLD].pop()
            self.assertEqual([r["result"] for r in self.record(pending)["reviews"]], ["fail", "hold"])
            self.assertEqual(len(self.api.writes), 2)

    def test_counts_pages_when_an_earlier_status_page_is_short(self):
        prior = publication(20, 20, OLD, "fail")
        pending = publication(21, 21, OLD, "hold")
        first = self.record(prior)
        self.api.statuses[OLD].extend(status(OLD, ident) for ident in range(4, 0, -1))

        def short_first_page(route, response):
            if f"/commits/{OLD}/statuses?" not in route:
                return response
            if "page=2" in route:
                return Response(200, self.api.statuses[OLD][2:])
            return Response(200, response.body[:2], response.link)

        self.api.transform_get = short_first_page
        with patch("review_receipts.PAGE_SIZE", 3), patch("review_receipts.STATUS_PAGE_LIMIT", 2):
            with self.assertRaisesRegex(EvidenceUnavailable, "receipt would exceed the status listing bound"):
                self.record(pending)
            self.assertEqual(len(self.api.writes), 1)
            self.assertEqual(self.read(), first)

    def test_reserves_utf8_fold_bytes_for_the_projected_status(self):
        prior = publication(20, 20, OLD, "fail")
        pending = publication(21, 21, OLD, "hold", "reviewer-b")
        note = dict(pending["comment"], id=22, body="Fixture note Ω.\n" * 220)
        self.api.comments = [prior["comment"], pending["comment"], note]
        first = self.record(prior)
        opened = self.receipts.opening(self.api.opened)
        raw, activity, evidence, _ = self.receipts.collect(opened)
        plan = run_gate({"event": pending, "pull": raw, "activity": activity}, "witness")
        sha = plan.pop("sha")
        new_row = dict(plan, id=MAX_STATUS_ID, creator={"login": BOT, "id": BOT_USER["id"]},
                       url=f"{API}{PREFIX}/statuses/{sha}")
        projected = copy.deepcopy(evidence)
        next(bucket["statuses"] for bucket in projected["heads"] if bucket["head"] == sha).append(new_row)
        exact_limit = len(json.dumps(projected, ensure_ascii=False, separators=(",", ":")).encode("utf-8"))
        original = copy.deepcopy(self.api.statuses)
        with patch("review_receipts.FOLD_INPUT_LIMIT", exact_limit - 1):
            with self.assertRaisesRegex(EvidenceUnavailable, "receipt would exceed the fold input bound"):
                self.record(pending)
            self.assertEqual(self.api.statuses, original)
            self.assertEqual(len(self.api.writes), 1)
            self.assertEqual(self.read(), first)
            self.assertEqual(self.record(prior), first)

        def add_extra_metadata(sha, response):
            row = self.api.statuses[sha][0]
            row["creator"] = dict(row["creator"], avatar_url="https://example.test/avatar")
            row["node_id"] = "Fixture metadata outside the fold."
            return response

        self.api.transform_post = add_extra_metadata
        self.api.next_status_id = MAX_STATUS_ID
        with patch("review_receipts.FOLD_INPUT_LIMIT", exact_limit):
            result = self.record(pending)
            self.assertEqual([r["result"] for r in result["reviews"]], ["fail", "hold"])
            self.assertEqual(self.read(), result)
            self.assertEqual(len(self.api.writes), 2)

    def test_shared_commit_has_separate_fold_budgets_and_one_complete_listing(self):
        other_api = FixtureGitHub(PR + 1, "refs/heads/other/topic")
        other_api.statuses = self.api.statuses
        other_api.next_status_id = 2001
        other_receipts = ReviewReceipts(REPO, REPO_ID, BOT_USER["id"], other_api.get)

        first = publication(20, 20, OLD, "fail")
        pending = publication(21, 21, OLD, "hold", "reviewer-b")
        other = publication(31, 20, OLD, "hold", "reviewer-b", pr=other_api.pr)
        self.api.comments = [first["comment"], pending["comment"]]
        other_api.comments = [other["comment"]]
        self.record(first)
        opened = self.receipts.opening(self.api.opened)
        raw, activity, only_first, _ = self.receipts.collect(opened)
        other_receipts.record(other_api.opened, other, other_api.post)
        self.api.comments = [pending["comment"]]
        other_api.comments = []
        only_first["comments"] = self.api.comments

        def fold_size(data):
            return len(json.dumps(data, ensure_ascii=False, separators=(",", ":")).encode("utf-8"))

        _, _, unscoped, _ = self.receipts.collect(opened)
        read_limit = fold_size(only_first)
        self.assertGreater(fold_size(unscoped), read_limit)
        with patch("review_receipts.FOLD_INPUT_LIMIT", read_limit):
            first_read = self.read()
            other_read = other_receipts.read(other_api.opened)
        self.assertEqual([(r["review_id"], r["result"], r["publication"]) for r in first_read["reviews"]],
                         [(20, "fail", None)])
        self.assertEqual([(r["review_id"], r["result"], r["publication"]) for r in other_read["reviews"]],
                         [(31, "hold", None)])

        with patch("review_receipts.PAGE_SIZE", 1):
            self.assertEqual(self.read(), first_read)
            self.assertTrue(any(f"/commits/{OLD}/statuses?" in call and "page=2" in call
                                for call in self.api.calls))
        with patch("review_receipts.PAGE_SIZE", 2), patch("review_receipts.STATUS_PAGE_LIMIT", 1):
            with self.assertRaisesRegex(EvidenceUnavailable, "receipt would exceed the status listing bound"):
                self.record(pending)
        with patch("review_receipts.STATUS_CONTEXT_LIMIT", 1):
            with self.assertRaisesRegex(EvidenceUnavailable, "receipt status context is full"):
                self.record(pending)
        self.assertEqual(len(self.api.writes), 1)

        def incomplete_other_receipt(route, response):
            if f"/commits/{OLD}/statuses?" in route:
                for row in response.body:
                    if row["id"] == other_api.next_status_id:
                        row.pop("description")
            return response

        ordinary_get = self.api.transform_get
        self.api.transform_get = incomplete_other_receipt
        with self.assertRaisesRegex(EvidenceUnavailable, "Lean review contract refused other-pull-status-ids"):
            self.read()
        self.api.transform_get = ordinary_get

        plan = run_gate({"event": pending, "pull": raw, "activity": activity}, "witness")
        sha = plan.pop("sha")
        new_row = dict(plan, id=MAX_STATUS_ID, creator={"login": BOT, "id": BOT_USER["id"]},
                       url=f"{API}{PREFIX}/statuses/{sha}")
        next(bucket["statuses"] for bucket in only_first["heads"] if bucket["head"] == sha).append(new_row)
        self.api.next_status_id = MAX_STATUS_ID
        with patch("review_receipts.FOLD_INPUT_LIMIT", fold_size(only_first)):
            result = self.record(pending)
            self.assertEqual(self.read(), result)
        self.assertEqual([(r["review_id"], r["result"]) for r in result["reviews"]],
                         [(20, "fail"), (21, "hold")])
        with patch("review_receipts.FOLD_INPUT_LIMIT", read_limit):
            self.assertEqual(other_receipts.read(other_api.opened), other_read)

    def test_missing_receipt_target_keeps_pull_scope_unresolved(self):
        event = publication(20, 20, OLD, "fail")
        pending = publication(21, 21, OLD, "hold")
        self.record(event)

        def omit_target(route, response):
            if f"/commits/{OLD}/statuses?" in route:
                response.body[0].pop("target_url")
            return response

        self.api.transform_get = omit_target
        for action in (self.read, lambda: self.record(pending)):
            with self.assertRaisesRegex(EvidenceUnavailable, "Lean review contract refused other-pull-status-ids"):
                action()
        self.assertEqual(len(self.api.writes), 1)
