import argparse
import os
import re
import subprocess
import sys
import zipfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from land_capture import (OPENING_FILE, OPENING_LIMIT, OWNER_COMMAND, archived_capture, artifact_id,
                          comment_app, decimal, download_zip, read_request)
from review_receipts import (API, INPUT_LIMIT, SHA, EvidenceUnavailable, Pull, ReviewReceipts,
                             account, encode, positive_id, repository_key, require)


UNAVAILABLE = (EvidenceUnavailable, KeyError, TypeError, ValueError, RecursionError, OSError,
               subprocess.SubprocessError, zipfile.BadZipFile)


def observed_owner(receipts, opened, opening_id, comments, owner, owner_app, read_zip):
    if owner_app is None:
        return None
    try:
        candidates = (row for row in comments if OWNER_COMMAND.fullmatch(row["body"])
                      and account(row["user"]) == owner and comment_app(row) == owner_app)
        current = max(candidates, key=lambda row: positive_id(row["id"]), default=None)
        if current is None:
            return None
        comment_id = current["id"]
        expected = f"land-capture-{opened.number}-{comment_id}"
        ident = artifact_id(receipts, expected)
        name, saved = archived_capture(receipts, ident, "capture.json", "issue_comment",
                                       INPUT_LIMIT, read_zip)
        event = saved["event"]
        original = event["comment"]
        require(name == expected and type(saved["version"]) is int and saved["version"] == 1
                and positive_id(saved["opening_artifact_id"]) == opening_id
                and receipts.publication_id(opened, event) == comment_id
                and account(event["repository"]["owner"]) == owner
                and account(event["sender"]) == owner and event["sender"]["type"] == "User"
                and original["user"]["type"] == current["user"]["type"] == "User"
                and comment_app(original) == owner_app and original["created_at"] == original["updated_at"]
                and original["issue_url"] == f"{API}/repos/{receipts.repository}/issues/{opened.number}"
                and all(current[key] == original[key] for key in ("body", "created_at", "updated_at", "issue_url"))
                and SHA.fullmatch(saved["head_at_creation"]) and saved["head_at_creation"] != "0" * 40
                and saved["review_history_at_creation"] is None, "unverified owner capture")
        return {"id": comment_id, "body": original["body"], "created_at": original["created_at"],
                "head_at_creation": saved["head_at_creation"]}
    except UNAVAILABLE:
        return None


def observe(receipts, owner, number, head, base, owner_app, read_zip):
    expected = f"land-opening-{number}"
    ident = artifact_id(receipts, expected)
    name, saved = archived_capture(receipts, ident, OPENING_FILE, "pull_request_target",
                                   OPENING_LIMIT, read_zip)
    opening = saved["event"]
    opened = receipts.opening(opening)
    require(name == expected and opened.number == number and account(opening["repository"]["owner"]) == owner,
            "opening archive does not match requested pull")
    receipts.writer_account()
    current, _, raw, _ = receipts.collect(opened)
    require(current["head"]["sha"] == head and current["base"]["ref"] == "main"
            and current["base"]["sha"] == base,
            "requested pull head or base moved")
    evidence = receipts.evidence_for_pull(opened, raw)
    owner_comment = observed_owner(receipts, opened, ident, evidence["comments"], owner, owner_app, read_zip)
    confirmed = receipts.object_at(f"/repos/{receipts.repository}/pulls/{number}")
    require(confirmed["state"] == "open" and Pull.read(confirmed) == Pull.read(current)
            and confirmed["base"]["ref"] == "main" and confirmed["base"]["sha"] == base,
            "requested pull moved during readback")
    return {"v": 1, "repo": receipts.repository, "pr": number, "head": head, "base": base,
            "bot_id": receipts.bot_id, "evidence": evidence, "owner": owner_comment}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("repo")
    parser.add_argument("pr")
    parser.add_argument("head")
    parser.add_argument("base")
    args = parser.parse_args()
    try:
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
        observed = observe(receipts, owner, number, args.head, args.base, owner_app,
                           lambda ident, limit: download_zip(receipts, ident, limit, token))
        data = encode(observed)
        require(len(data) <= INPUT_LIMIT, "review evidence exceeds input bound")
        sys.stdout.buffer.write(data + b"\n")
    except UNAVAILABLE:
        print("PR-local review evidence unavailable", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
