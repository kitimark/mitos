import json
import os
import re
import subprocess
import tempfile
from dataclasses import dataclass
from datetime import datetime
from pathlib import Path
from typing import Callable
from urllib.parse import parse_qsl, urlencode, urlsplit


API = "https://api.github.com"
BOT = "mitos-pr-updater[bot]"
GATE = Path(__file__).resolve().parents[1] / ".lake/build/bin/mitos-gate"
SHA = re.compile(r"[0-9a-f]{40}")
PUSH_TYPES = {"push", "force_push", "branch_creation", "pr_merge", "merge_queue_merge"}
STATUS_FIELDS = {"context", "description", "state", "target_url"}
PAGE_SIZE = 100
STATUS_PAGE_LIMIT = 100
STATUS_CONTEXT_LIMIT = 900
MAX_STATUS_ID = (1 << 64) - 1
INPUT_LIMIT = 16 * 1024 * 1024
FOLD_INPUT_LIMIT = INPUT_LIMIT


class EvidenceUnavailable(Exception):
    pass


class PullBaseChanged(EvidenceUnavailable):
    pass


def require(condition, reason):
    if not condition:
        raise EvidenceUnavailable(reason)


def positive_id(value):
    require(type(value) is int and value > 0, "invalid GitHub identifier")
    return value


def timestamp(text):
    require(re.fullmatch(r"[0-9]{4}(-[0-9]{2}){2}T[0-9]{2}(:[0-9]{2}){2}Z", text),
            "invalid GitHub timestamp")
    return datetime.fromisoformat(text[:-1])


@dataclass(frozen=True)
class Response:
    status: int
    body: object
    link: str = ""


def next_page(link, path, alias, query, cursor):
    if not link:
        return None
    next_query = None
    for item in link.split(","):
        parts = re.fullmatch(r'\s*<([^>]+)>;\s*rel="(next|prev|first|last)"\s*', item)
        require(parts, "invalid GitHub pagination link")
        if parts[2] != "next":
            continue
        require(next_query is None, "ambiguous GitHub next page")
        url = urlsplit(parts[1])
        require(url.scheme == "https" and url.netloc == "api.github.com" and not url.fragment
                and url.path in (path, alias), "wrong GitHub next page endpoint")
        pairs = parse_qsl(url.query, keep_blank_values=True, strict_parsing=True)
        values = dict(pairs)
        require(len(values) == len(pairs), "ambiguous GitHub next page parameters")
        token = values.pop(cursor, None)
        require(token and values == query, "wrong GitHub next page parameters")
        next_query = {**values, cursor: token}
    return next_query


def pages(get, path, alias, query, cursor, limit):
    original = {**query, "per_page": str(PAGE_SIZE)}
    query = original
    seen = set()
    ids = set()
    for _ in range(limit):
        token = query.get(cursor)
        require(token not in seen, "repeated GitHub page")
        seen.add(token)
        response = get(f"{path}?{urlencode(query)}")
        rows = response.body
        require(response.status == 200 and isinstance(rows, list) and len(rows) <= PAGE_SIZE,
                "unread GitHub listing page")
        for row in rows:
            key = positive_id(row["id"])
            require(key not in ids, "duplicate GitHub listing id")
            ids.add(key)
        yield rows
        next_query = next_page(response.link, path, alias, original, cursor)
        if next_query is None:
            return
        require(rows, "empty GitHub page with continuation")
        if cursor == "page":
            require(next_query[cursor] == str(int(query.get(cursor, "1")) + 1),
                    "nonconsecutive GitHub page")
        query = next_query
    raise EvidenceUnavailable("incomplete GitHub listing at page bound")


def repository_key(repository):
    return (repository["full_name"], positive_id(repository["id"]))


@dataclass(frozen=True)
class Pull:
    repository: tuple[str, int]
    number: int
    identity: int
    ref: str
    head: str
    opened: datetime

    @classmethod
    def read(cls, raw):
        repository = repository_key(raw["base"]["repo"])
        head = raw["head"]
        require(repository == repository_key(head["repo"]) and SHA.fullmatch(head["sha"])
                and head["sha"] != "0" * 40 and isinstance(head["ref"], str) and head["ref"],
                "unread same-repository pull")
        return cls(repository, positive_id(raw["number"]), positive_id(raw["id"]),
                   "refs/heads/" + head["ref"], head["sha"], timestamp(raw["created_at"]))

    def binding(self):
        return (self.repository, self.number, self.identity, self.ref, self.opened)


def history(opened, current, rows):
    heads = [current.head]
    expected = current.head
    last = None
    for row in rows:
        at = timestamp(row["timestamp"])
        require(row["ref"] == current.ref and (last is None or at <= last),
                "inconsistent GitHub activity order or ref")
        last = at
        before, after = row["before"], row["after"]
        require(SHA.fullmatch(before) and SHA.fullmatch(after) and row["activity_type"] in PUSH_TYPES
                and after == expected, "incomplete PR head history")
        require(at != opened.opened, "ambiguous activity at PR opening")
        if at < opened.opened:
            require(after == opened.head, "activity does not reach the PR opening head")
            return heads
        require(before != "0" * 40 and row["activity_type"] != "branch_creation",
                "PR head ref lifetime changed")
        expected = before
        if before not in heads:
            heads.append(before)
        require(len(heads) <= 64, "PR head history exceeds bound")
    raise EvidenceUnavailable("missing activity before PR opening")


def encode(data):
    return json.dumps(data, ensure_ascii=False, separators=(",", ":")).encode()


def run_gate(data, *args, command="review"):
    payload = encode(data)
    limit = FOLD_INPUT_LIMIT if args[0] == "fold" else INPUT_LIMIT
    require(len(payload) <= limit, "review input exceeds bound")
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "evidence.json"
        path.write_bytes(payload)
        result = subprocess.run([GATE, command, *args, path], env={"PATH": os.defpath},
                                capture_output=True, timeout=60)
    require(result.returncode == 0, "Lean review contract refused " + args[0])
    return json.loads(result.stdout)


def fold_status(row):
    result = {key: value for key, value in row.items() if key in STATUS_FIELDS or key in ("id", "url")}
    if "creator" in row:
        creator = row["creator"]
        result["creator"] = ({key: value for key, value in creator.items() if key in ("id", "login")}
                             if isinstance(creator, dict) else creator)
    return result


def account(user):
    require(isinstance(user["login"], str) and user["login"], "missing GitHub login")
    return user["login"], positive_id(user["id"])


@dataclass(frozen=True)
class ReviewReceipts:
    repository: str
    repository_id: int
    bot_id: int
    get: Callable[[str], Response]

    def opening(self, event):
        require(re.fullmatch(r"[A-Za-z0-9-]+/[A-Za-z0-9_.-]+", self.repository)
                and self.repository.split("/")[1] not in (".", ".."), "invalid repository")
        repository = (self.repository, positive_id(self.repository_id))
        require(event["action"] == "opened" and repository_key(event["repository"]) == repository,
                "wrong PR opening event")
        opened = Pull.read(event["pull_request"])
        require(opened.repository == repository and opened.number == positive_id(event["number"]),
                "wrong PR opening coordinates")
        return opened

    def publication_id(self, opened, event):
        issue, comment = event["issue"], event["comment"]
        require(event["action"] == "created" and repository_key(event["repository"]) == opened.repository
                and positive_id(issue["number"]) == opened.number
                and issue["pull_request"]["url"] == f"{API}/repos/{self.repository}/pulls/{opened.number}"
                and account(event["sender"]) == account(comment["user"])
                and timestamp(comment["created_at"]) > opened.opened, "wrong review creation event")
        return positive_id(comment["id"])

    def object_at(self, route):
        response = self.get(route)
        require(response.status == 200 and isinstance(response.body, dict), "unread GitHub object")
        return response.body

    def listing_pages(self, suffix, query, cursor, limit):
        return pages(self.get, f"/repos/{self.repository}/{suffix}",
                     f"/repositories/{self.repository_id}/{suffix}", query, cursor, limit)

    def listing(self, suffix, query, cursor, limit):
        return [row for page in self.listing_pages(suffix, query, cursor, limit) for row in page]

    def collect(self, opened, *, check_base=False):
        pull_path = f"/repos/{self.repository}/pulls/{opened.number}"
        raw = self.object_at(pull_path)
        current = Pull.read(raw)
        require(current.binding() == opened.binding() and raw["state"] == "open",
                "PR opening binding changed")
        activity = self.listing("activity", {"ref": current.ref, "direction": "desc"}, "after", 20)
        heads = history(opened, current, activity)
        buckets = []
        appendable = set()
        for head in heads:
            status_pages = list(self.listing_pages(f"commits/{head}/statuses", {}, "page", STATUS_PAGE_LIMIT))
            statuses = [row for page in status_pages for row in page]
            url = f"{API}/repos/{self.repository}/statuses/{head}"
            require(all(row["url"] == url and isinstance(row["context"], str)
                        and row["id"] <= MAX_STATUS_ID for row in statuses), "invalid status listing row")
            if len(status_pages) < STATUS_PAGE_LIMIT or len(status_pages[-1]) < PAGE_SIZE:
                appendable.add(head)
            buckets.append({"head": head, "statuses": [fold_status(row) for row in statuses]})
        comments = self.listing(f"issues/{opened.number}/comments", {}, "page", 100)
        confirmed = self.object_at(pull_path)
        require(Pull.read(confirmed) == current and confirmed["state"] == "open",
                "PR moved during evidence collection")
        if check_base and any(confirmed["base"][key] != raw["base"][key] for key in ("ref", "sha")):
            raise PullBaseChanged("PR base moved during evidence collection")
        return raw, activity, {"heads": buckets, "comments": comments}, appendable

    def evidence_for_pull(self, opened, evidence):
        current_target = f"https://github.com/{self.repository}/pull/{opened.number}#issuecomment-"
        heads = []
        for bucket in evidence["heads"]:
            candidates = [row for row in bucket["statuses"] if row["context"].startswith("mitos/review/")
                          and not (isinstance(row.get("target_url"), str) and row["target_url"].startswith(current_target))]
            omit = set()
            for start in range(0, len(candidates), PAGE_SIZE):
                batch = {"head": bucket["head"], "statuses": candidates[start:start + PAGE_SIZE]}
                omit.update(run_gate(batch, "other-pull-status-ids", self.repository,
                                     str(opened.number), str(self.bot_id)))
            heads.append({"head": bucket["head"], "statuses": [row for row in bucket["statuses"]
                                                              if row["id"] not in omit]})
        return {"heads": heads, "comments": evidence["comments"]}

    def fold(self, opened, evidence):
        return run_gate(evidence, "fold", self.repository, str(opened.number), str(self.bot_id))

    def writer_account(self):
        expected = (BOT, positive_id(self.bot_id))
        bot = self.object_at("/users/mitos-pr-updater%5Bbot%5D")
        require(account(bot) == expected and bot["type"] == "Bot", "unexpected receipt writer account")
        return expected

    def publication_status(self, evidence, target):
        found = None
        for bucket in evidence["heads"]:
            for row in bucket["statuses"]:
                if (row.get("target_url") == target and row["context"].startswith("mitos/review/")
                        and account(row["creator"]) == (BOT, self.bot_id)):
                    require(found is None, "ambiguous receipt statuses for publication")
                    found = row
        return found

    def read(self, opening_event):
        try:
            opened = self.opening(opening_event)
            self.writer_account()
            _, _, evidence, _ = self.collect(opened)
            return self.fold(opened, self.evidence_for_pull(opened, evidence))
        except (KeyError, TypeError, ValueError, OSError, subprocess.SubprocessError) as exc:
            raise EvidenceUnavailable("unread review evidence") from exc

    def record(self, opening_event, creation_event, post_status):
        fold, _ = self.record_with_readback(opening_event, creation_event, post_status)
        return fold

    def record_with_readback(self, opening_event, creation_event, post_status):
        try:
            return self._record_created(opening_event, creation_event, post_status)
        except (KeyError, TypeError, ValueError, OSError, subprocess.SubprocessError) as exc:
            raise EvidenceUnavailable("unread review evidence or write outcome") from exc

    def _record_created(self, opening_event, creation_event, post_status):
        opened = self.opening(opening_event)
        comment_id = self.publication_id(opened, creation_event)
        bot = self.writer_account()
        raw, activity, evidence, appendable = self.collect(opened)
        pull_evidence = self.evidence_for_pull(opened, evidence)
        previous = self.fold(opened, pull_evidence)
        plan = run_gate({"event": creation_event, "pull": raw, "activity": activity}, "witness")
        head = plan.pop("sha")
        target = f"https://github.com/{self.repository}/pull/{opened.number}#issuecomment-{comment_id}"
        require(set(plan) == STATUS_FIELDS and plan["target_url"] == target
                and head in previous["heads"], "wrong witness write coordinates")
        url = f"{API}/repos/{self.repository}/statuses/{head}"

        def matches(row):
            return (row["url"] == url and account(row["creator"]) == bot
                    and all(row[key] == value for key, value in plan.items()))

        existing = self.publication_status(evidence, target)
        if existing is not None:
            require(matches(existing), "conflicting receipt for publication")
            return previous, existing

        created = json.loads(plan["description"])["t"]
        require(all((review["order"] < comment_id and review["created"] <= created)
                    or (review["order"] > comment_id and review["created"] >= created)
                    for review in previous["reviews"]), "inconsistent receipt order")
        statuses = next(bucket["statuses"] for bucket in evidence["heads"] if bucket["head"] == head)
        count = sum(row["context"].lower() == plan["context"].lower() for row in statuses)
        require(count < STATUS_CONTEXT_LIMIT, "receipt status context is full")
        require(head in appendable, "receipt would exceed the status listing bound")
        pending = fold_status(dict(plan, url=url, id=MAX_STATUS_ID, creator={"login": bot[0], "id": bot[1]}))
        pull_statuses = next(bucket["statuses"] for bucket in pull_evidence["heads"] if bucket["head"] == head)
        extra_bytes = len(encode(pending)) + int(bool(pull_statuses))
        require(len(encode(pull_evidence)) + extra_bytes <= FOLD_INPUT_LIMIT,
                "receipt would exceed the fold input bound")
        response = post_status(f"/repos/{self.repository}/statuses/{head}", dict(plan))
        require(response.status == 201 and matches(response.body), "status write response mismatch")
        written_id = positive_id(response.body["id"])
        require(written_id <= MAX_STATUS_ID, "status write response id exceeds bound")
        _, _, readback, _ = self.collect(opened)
        confirmed = self.publication_status(readback, target)
        require(confirmed is not None and confirmed["id"] == written_id and matches(confirmed),
                "receipt absent from status readback")
        result = self.fold(opened, self.evidence_for_pull(opened, readback))
        facts = {review["review_id"]: receipt_fact(review) for review in result["reviews"]}
        require(comment_id in facts, "written receipt absent from review fold")
        require(all(facts.get(review["review_id"]) == receipt_fact(review)
                    for review in previous["reviews"]), "prior receipts absent or changed on readback")
        return result, confirmed


def receipt_fact(review):
    return {key: value for key, value in review.items() if key != "publication"}
