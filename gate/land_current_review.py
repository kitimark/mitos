import argparse
import os
import re
import signal
import subprocess
import sys
import time
import zipfile
from pathlib import Path
from urllib.parse import urlencode

sys.path.insert(0, str(Path(__file__).resolve().parent))
from land_capture import (LEGACY_CONTEXTS, OPENING_FILE, OPENING_LIMIT, OWNER_COMMAND, archived_capture, artifact_id,
                          comment_app, decimal, download_zip, legacy_buckets, owner_original, read_request, same_owner_copy)
from review_receipts import (INPUT_LIMIT, SHA, EvidenceUnavailable, Pull, PullBaseChanged, ReviewReceipts,
                             account, encode, next_page, positive_id, receipt_fact, repository_key, require, run_gate, timestamp)


UNAVAILABLE = (EvidenceUnavailable, KeyError, TypeError, ValueError, RecursionError, OSError,
               subprocess.SubprocessError, zipfile.BadZipFile)


def archived_fold(receipts, opened, saved):
    frozen = saved["observed_receipts"]
    heads = frozen["heads"]
    require(type(frozen["v"]) is int and frozen["v"] == 1 and frozen["repo"] == receipts.repository
            and positive_id(frozen["pr"]) == opened.number and isinstance(heads, list) and heads
            and heads[0] == saved["observed_tip"] and saved["head_at_creation"] in heads,
            "wrong archived receipt fold")
    return frozen


def archived_legacy(receipts, saved, heads):
    buckets = saved.get("observed_legacy_heads")
    try:
        if (type(saved.get("receipt_bot_id")) is int and saved["receipt_bot_id"] == receipts.bot_id
                and isinstance(buckets, list) and [bucket["head"] for bucket in buckets] == heads
                and all(isinstance(bucket["statuses"], list) and
                        all(isinstance(row["context"], str) and row["context"].startswith(LEGACY_CONTEXTS)
                            for row in bucket["statuses"]) for bucket in buckets)):
            return buckets
    except (KeyError, TypeError):
        pass
    return None


def observed_prior(receipts, opened, frozen, head, original, fresh):
    current = {row["review_id"]: receipt_fact(row) for row in fresh["reviews"]} if fresh is not None else {}
    pending = set(fresh["unreceipted"]) if fresh is not None else set()
    missing = any(key not in current and key not in pending for key in frozen["unreceipted"])
    owner_id = original["id"]
    owner_time = int(timestamp(original["created_at"]).strftime("%Y%m%d%H%M%S"))
    prior = []
    changed = set()
    consistent_order = True
    for row in frozen["reviews"]:
        review_id = positive_id(row["review_id"])
        require(review_id == row["order"] and row["head"] in frozen["heads"]
                and row["result"] in ("pass", "fail", "hold")
                and row["url"] == f"https://github.com/{receipts.repository}/pull/{opened.number}#issuecomment-{review_id}",
                "inconsistent archived receipt")
        fact = receipt_fact(row)
        if current.get(review_id) != fact:
            changed.add(row["result"])
        if ((review_id < owner_id and row["created"] > owner_time)
                or (review_id > owner_id and row["created"] < owner_time) or review_id == owner_id):
            consistent_order = False
        if review_id < owner_id and row["created"] <= owner_time and row["head"] == head:
            fact["declared_reviewer"] = fact.pop("reviewer")
            prior.append(fact)
    if "fail" in changed:
        retention = "fail"
    elif "hold" in changed:
        retention = "hold"
    elif fresh is None or changed or missing or not consistent_order:
        retention = "unknown"
    else:
        retention = "matched"
    return prior if consistent_order else None, retention


ARCHIVE_PAGE_LIMIT = 32
CAPTURE_LIMIT = 32
ZIP_BUDGET = 2 * INPUT_LIMIT
FLOORS = ("matched", "unknown", "hold", "fail")


class ArchiveDeadline(Exception):
    pass


def captures(receipts, number):
    path = f"/repos/{receipts.repository}/actions/artifacts"
    alias = f"/repositories/{receipts.repository_id}/actions/artifacts"
    initial = {"per_page": "100"}
    query = initial
    prefix = f"land-capture-{number}-"
    total = None
    seen = set()
    for page in range(1, ARCHIVE_PAGE_LIMIT + 1):
        response = receipts.get(f"{path}?{urlencode(query)}")
        require(response.status == 200, "unread artifact listing")
        count, rows = response.body["total_count"], response.body["artifacts"]
        require(type(count) is int and count >= 0 and isinstance(rows, list) and len(rows) <= 100,
                "invalid artifact page")
        if total is None:
            total = count
        if count != total:
            yield None
        for row in rows:
            try:
                ident = positive_id(row["id"])
                name = row["name"]
                require(isinstance(name, str) and ident not in seen, "ambiguous artifact listing")
                seen.add(ident)
                if name.startswith(prefix):
                    comment_id = decimal(name[len(prefix):])
                    require(row["expired"] is False, "expired capture")
                    yield (ident, comment_id)
            except UNAVAILABLE:
                yield None
        query = next_page(response.link, path, alias, initial, "page")
        if query is None:
            require(len(seen) == total, "incomplete artifact listing")
            return
        require(rows and query["page"] == str(page + 1), "incomplete artifact page")
    raise EvidenceUnavailable("artifact listing exceeds bound")


def publication_readback(receipts, opened, saved, fresh, evidence, retain):
    original = saved["event"]["comment"]
    status = saved["receipt_status"]
    url = status["url"]
    prefix = f"https://api.github.com/repos/{receipts.repository}/statuses/"
    require(isinstance(url, str) and url.startswith(prefix)
            and original["issue_url"] == f"https://api.github.com/repos/{receipts.repository}/issues/{opened.number}",
            "wrong publication receipt coordinates")
    head = url[len(prefix):]
    checked = receipts.fold(opened, {"heads": [{"head": head, "statuses": [status]}], "comments": [original]})
    row, = checked["reviews"]
    fold = saved["observed_receipts"]
    require(positive_id(fold["v"]) == 1 and fold["repo"] == receipts.repository
            and positive_id(fold["pr"]) == opened.number and head in fold["heads"]
            and row["review_id"] == original["id"] and row["publication"] is not None
            and any(receipt_fact(seen) == receipt_fact(row) for seen in fold["reviews"]), "unmatched saved publication")
    if row["result"] in ("fail", "hold"):
        retain(row["result"])
    if fresh is None or row not in fresh["reviews"]:
        retain("unknown")
        return None
    statuses = [seen for bucket in evidence["heads"] if bucket["head"] == head for seen in bucket["statuses"]
                if seen.get("creator") == status["creator"] and seen.get("target_url") == status["target_url"]
                and seen["context"].startswith("mitos/review/")]
    if statuses != [status]:
        retain("unknown")
        return None
    return positive_id(status["id"])


def read_capture(receipts, opened, opening_id, ident, comment_id, read_zip):
    name, saved, digest = archived_capture(receipts, ident, "capture.json", "issue_comment", INPUT_LIMIT, read_zip)
    event = saved["event"]
    require(name == f"land-capture-{opened.number}-{comment_id}" and type(saved["version"]) is int
            and saved["version"] == 1 and positive_id(saved["opening_artifact_id"]) == opening_id
            and receipts.publication_id(opened, event) == comment_id, "wrong capture coordinates")
    require(isinstance(event["comment"]["body"], str), "invalid capture body")
    return saved, digest


def check_archive(receipts, opened, saved, original, fresh, retain):
    observed = {"id": original["id"], "body": original["body"], "created_at": original["created_at"],
                "head_at_creation": saved["head_at_creation"], "observed_prior_receipts": None,
                "receipt_retention": "unknown", "observed_tip": None, "observed_legacy_heads": None}
    try:
        frozen = archived_fold(receipts, opened, saved)
        require(positive_id(saved["receipt_bot_id"]) == receipts.bot_id, "archived writer unverified")
        observed["observed_tip"] = saved["observed_tip"]
        legacy = archived_legacy(receipts, saved, frozen["heads"])
        observed["observed_legacy_heads"] = legacy
    except UNAVAILABLE:
        retain("unknown")
        return observed
    try:
        prior, retention = observed_prior(receipts, opened, frozen, saved["head_at_creation"], original, fresh)
        observed["observed_prior_receipts"], observed["receipt_retention"] = prior, retention
        retain(retention)
        for row in frozen["reviews"]:
            if row["result"] in ("fail", "hold"):
                retain(row["result"])
    except UNAVAILABLE:
        retain("unknown")
    if legacy is None:
        retain("unknown")
    else:
        retain(legacy_floor(receipts.repository, opened.number, receipts.bot_id, legacy))
    return observed


def legacy_floor(repository, number, bot_id, heads):
    result = run_gate({"heads": heads, "comments": []}, repository, str(number), str(bot_id),
                      command="review-archive-floor")
    require(result in FLOORS, "invalid archive floor")
    return result


def owner_observations(receipts, opened, opening_id, evidence, owner, owner_app, read_zip, deadline):
    floor = "matched"
    active = None
    latest = None
    stamps = {}
    processed = 0
    visited = set()
    repeated = set()
    publications = []
    remaining = ZIP_BUDGET

    def retain(result):
        nonlocal floor
        floor = max(floor, result, key=FLOORS.index)

    def budgeted_zip(ident, limit):
        nonlocal remaining
        require(limit <= remaining, "archive byte budget exhausted")
        remaining -= limit
        return read_zip(ident, limit)

    def interrupt(signum, frame):
        raise ArchiveDeadline()

    current = None
    fresh = None
    try:
        if evidence is not None:
            fresh = receipts.fold(opened, evidence)
    except UNAVAILABLE:
        retain("unknown")
    if evidence is not None and owner_app is not None:
        try:
            current = max((row for row in evidence["comments"] if OWNER_COMMAND.fullmatch(row["body"])
                           and account(row["user"]) == owner and comment_app(row) == owner_app),
                          key=lambda row: positive_id(row["id"]), default=None)
        except UNAVAILABLE:
            retain("unknown")
    previous = signal.signal(signal.SIGALRM, interrupt)
    try:
        left = deadline - time.monotonic()
        if left <= 0:
            raise ArchiveDeadline()
        signal.setitimer(signal.ITIMER_REAL, left)
        for item in captures(receipts, opened.number):
            if item is None:
                retain("unknown")
                continue
            ident, comment_id = item
            if processed >= CAPTURE_LIMIT:
                retain("unknown")
                break
            processed += 1
            if comment_id in visited:
                repeated.add(comment_id)
                retain("unknown")
            visited.add(comment_id)
            try:
                saved, digest = read_capture(receipts, opened, opening_id, ident, comment_id, budgeted_zip)
                event = saved["event"]
                if event["comment"]["body"].startswith("~~~mitos-review\n"):
                    status_id = publication_readback(receipts, opened, saved, fresh, evidence, retain)
                    if status_id is not None:
                        publications.append({"review_id": comment_id, "artifact_id": ident, "digest": digest,
                                             "status_id": status_id})
                    continue
                require(owner_app is not None, "owner channel unavailable")
                original = owner_original(receipts, opened, event, owner, owner_app)
                require(SHA.fullmatch(saved["head_at_creation"]) and saved["head_at_creation"] != "0" * 40
                        and saved["review_history_at_creation"] is None, "unverified owner capture")
                stamps[comment_id] = original["created_at"]
                if latest is None or comment_id > latest["id"]:
                    latest = original
                observed = check_archive(receipts, opened, saved, original, fresh, retain)
                if current is not None and current["id"] == comment_id and same_owner_copy(current, original):
                    active = dict(observed, artifact_id=ident, digest=digest)
            except UNAVAILABLE:
                retain("unknown")
    except (ArchiveDeadline, *UNAVAILABLE):
        retain("unknown")
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, previous)
    times = [stamps[key] for key in sorted(stamps)]
    if times != sorted(times):
        active = None
        retain("unknown")
    if current is not None and (active is None or current["id"] in repeated):
        active = None
        retain("unknown")
    if latest is not None and (active is None or active["id"] < latest["id"]):
        active = None
        retain("hold" if latest["body"] == "/hold" else "unknown")
    return active, floor, fresh, sorted(publications, key=lambda p: p["review_id"])


def bounded_observation(observed, fresh, confirmed):
    if confirmed:
        data = encode(observed)
        if len(data) <= INPUT_LIMIT:
            return data
    owner = observed["owner"]
    floor = "hold" if owner is not None and owner["body"] == "/hold" else "unknown"
    observed["archive_retention"] = max(observed["archive_retention"], floor, key=FLOORS.index)
    observed["owner"] = None
    observed["publications"] = []
    if confirmed:
        data = encode(observed)
        if len(data) <= INPUT_LIMIT:
            return data
    if fresh is not None:
        for row in fresh["reviews"]:
            if row["result"] in ("fail", "hold"):
                observed["archive_retention"] = max(observed["archive_retention"], row["result"], key=FLOORS.index)
    evidence = observed["evidence"]
    if evidence is not None:
        legacy = legacy_buckets(evidence["heads"])
        if any(bucket["statuses"] for bucket in legacy):
            try:
                result = legacy_floor(observed["repo"], observed["pr"], observed["bot_id"], legacy)
                observed["archive_retention"] = max(observed["archive_retention"], result, key=FLOORS.index)
            except UNAVAILABLE:
                pass
    observed["evidence"] = None
    return encode(observed)


def observe(receipts, owner, number, head, base, owner_app, read_zip, deadline):
    expected = f"land-opening-{number}"
    ident = artifact_id(receipts, expected)
    name, saved, digest = archived_capture(receipts, ident, OPENING_FILE, "pull_request_target", OPENING_LIMIT, read_zip)
    opening = saved["event"]
    opened = receipts.opening(opening)
    require(name == expected and opened.number == number and account(opening["repository"]["owner"]) == owner,
            "opening archive does not match requested pull")
    receipts.writer_account()
    evidence = None
    try:
        current, _, raw, _ = receipts.collect(opened, check_base=True)
        evidence = receipts.evidence_for_pull(opened, raw)
    except PullBaseChanged:
        raise
    except UNAVAILABLE:
        current = receipts.object_at(f"/repos/{receipts.repository}/pulls/{number}")
    reported_base = current["base"]["sha"]
    require(current["state"] == "open" and Pull.read(current).binding() == opened.binding()
            and current["head"]["sha"] == head and current["base"]["ref"] == "main"
            and SHA.fullmatch(reported_base) and reported_base != "0" * 40,
            "requested pull head or base moved")
    owner_comment, floor, fresh, publications = owner_observations(
        receipts, opened, ident, evidence, owner, owner_app, read_zip, deadline)
    try:
        confirmed = receipts.object_at(f"/repos/{receipts.repository}/pulls/{number}")
        matches = (confirmed["state"] == "open" and Pull.read(confirmed) == Pull.read(current)
                   and confirmed["base"]["ref"] == "main" and confirmed["base"]["sha"] == reported_base
                   and receipts.object_at(f"/repos/{receipts.repository}/branches/main")["commit"]["sha"] == base)
    except UNAVAILABLE:
        matches = None
    require(matches is not False, "requested pull moved during readback")
    observed = {"v": 1, "repo": receipts.repository, "pr": number, "head": head, "base": base,
                "reported_base": reported_base,
                "opening": {"repository_id": receipts.repository_id, "pull_id": opened.identity, "artifact_id": ident,
                            "digest": digest, "created_at": opening["pull_request"]["created_at"], "head": opened.head},
                "bot_id": receipts.bot_id, "evidence": evidence, "owner": owner_comment, "archive_retention": floor,
                "publications": publications}
    return bounded_observation(observed, fresh, matches is True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("repo")
    parser.add_argument("pr")
    parser.add_argument("head")
    parser.add_argument("base")
    parser.add_argument("--archive-budget-ms", type=int, default=45_000)
    args = parser.parse_args()
    deadline = time.monotonic() + args.archive_budget_ms / 1000
    try:
        require(0 < args.archive_budget_ms <= 45_000, "invalid archive budget")
        require(re.fullmatch(r"[A-Za-z0-9-]+/[A-Za-z0-9_.-]+", args.repo)
                and args.repo.split("/")[1] not in (".", "..")
                and all(SHA.fullmatch(sha) and sha != "0" * 40 for sha in (args.head, args.base)),
                "invalid pull coordinates")
        number = decimal(args.pr)
        bot_id = decimal(os.environ["LAND_RECEIPT_BOT_ID"])
        token = os.environ.get("GH_TOKEN")

        def get(route):
            return read_request(route, token)

        response = get(f"/repos/{args.repo}")
        require(response.status == 200, "unread repository")
        name, repo_id = repository_key(response.body)
        owner = account(response.body["owner"])
        require(name == args.repo and owner[0] == name.split("/")[0], "wrong repository")
        receipts = ReviewReceipts(name, repo_id, bot_id, get)
        slug = os.environ.get("LAND_OWNER_APP_SLUG", "")
        app_id = os.environ.get("LAND_OWNER_APP_ID", "")
        owner_app = ((slug, decimal(app_id)) if re.fullmatch(r"[a-z0-9-]+", slug)
                     and re.fullmatch(r"[1-9][0-9]*", app_id) else None)
        data = observe(receipts, owner, number, args.head, args.base, owner_app,
                       lambda ident, limit: download_zip(receipts, ident, limit, token), deadline)
        sys.stdout.buffer.write(data + b"\n")
    except UNAVAILABLE:
        print("PR-local review evidence unavailable", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
