import argparse
import json
import os
import re
import sqlite3
import subprocess
import sys
from contextlib import closing
from datetime import datetime
from pathlib import Path


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def positive(value):
    return type(value) is int and value > 0


def utc(value):
    require(isinstance(value, str) and re.fullmatch(
        r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(?:\.[0-9]{1,6})?Z", value),
        "expected a UTC timestamp ending in Z")
    return datetime.fromisoformat(value[:-1] + "+00:00")


def current_comment(repo, comment_id):
    response = subprocess.run(
        ["gh", "api", "--hostname", "github.com", "--method", "GET",
         f"repos/{repo}/issues/comments/{comment_id}"],
        stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, check=True, timeout=30,
    )
    return json.loads(response.stdout)


def receive(env, event, lookup=current_comment):
    require(env["GITHUB_EVENT_NAME"] == "issue_comment" and env["GITHUB_SERVER_URL"] == "https://github.com"
            and env["GITHUB_API_URL"] == "https://api.github.com", "expected a GitHub.com issue_comment event")
    repository = event["repository"]
    repo = env["GITHUB_REPOSITORY"]
    owner = env["GITHUB_REPOSITORY_OWNER"]
    require(re.fullmatch(r"[A-Za-z0-9-]+/[A-Za-z0-9_.-]+", repo) and repo.split("/")[1] not in (".", "..")
            and repo == repository["full_name"] and repo == f"{owner}/{repository['name']}",
            "repository name mismatch")
    repo_id = repository["id"]
    account = repository["owner"]
    owner_id = account["id"]
    require(repository["private"] is True and repository.get("visibility", "private") == "private"
            and repo_id != 1448527965 and repo.lower() != "kitimark/mitos", "expected a private lab repository")
    require(positive(repo_id) and str(repo_id) == env["LAND_REPOSITORY_ID"] == env["GITHUB_REPOSITORY_ID"],
            "lab repository ID mismatch")
    require(positive(owner_id) and str(owner_id) == env["LAND_OWNER_ID"] == env["GITHUB_REPOSITORY_OWNER_ID"]
            and account["type"] == "User" and account["login"] == owner, "personal owner mismatch")
    start = utc(env["LAND_ACTIVATED_AT"])
    if event["action"] != "created" or event["issue"].get("pull_request") is None:
        return None

    comment = event["comment"]
    created = comment["created_at"]
    if utc(created) <= start:
        return None
    body = comment["body"]
    if isinstance(body, str) and body not in ("/land", "/hold"):
        return None
    user = comment["user"]
    sender = event["sender"]
    if positive(user["id"]) and user["id"] != owner_id:
        return None
    require(all(positive(person["id"]) and person["id"] == owner_id and person["type"] == "User"
                and person["login"] == owner for person in (user, sender)), "owner command identity mismatch")
    require(isinstance(body, str), "unread original owner comment body")
    require(env["GITHUB_ACTOR_ID"] == str(owner_id) and env["GITHUB_ACTOR"] == owner,
            "runner actor differs from creation sender")
    require(comment["updated_at"] == created, "expected original comment at creation")
    issue = event["issue"]
    number = issue["number"]
    ident = comment["id"]
    require(positive(number) and positive(ident) and positive(issue["id"]), "invalid issue or comment ID")
    api = f"https://api.github.com/repos/{repo}"
    web = f"https://github.com/{repo}"
    issue_url = f"{api}/issues/{number}"
    pull_url = f"{web}/pull/{number}"
    comment_url = f"{pull_url}#issuecomment-{ident}"
    require(repository["url"] == api and repository["html_url"] == web
            and issue["repository_url"] == api and issue["url"] == issue_url and issue["html_url"] == pull_url
            and issue["pull_request"]["url"] == f"{api}/pulls/{number}"
            and issue["pull_request"]["html_url"] == pull_url
            and comment["url"] == f"{api}/issues/comments/{ident}" and comment["issue_url"] == issue_url
            and comment["html_url"] == comment_url, "mismatched repository, PR or comment URL")

    attribution = comment
    if "performed_via_github_app" not in comment:
        attribution = lookup(repo, ident)
        require(all(attribution[key] == comment[key] for key in ("id", "created_at", "url", "issue_url", "html_url"))
                and positive(attribution["id"]) and positive(attribution["user"]["id"])
                and all(attribution["user"][key] == user[key] for key in ("id", "login", "type")),
                "posting app read refers to a different comment")
    app = attribution["performed_via_github_app"]
    if app is not None:
        require(isinstance(app, dict) and positive(app["id"]), "unread posting app")
        return None
    return {"repository": repo, "repository_id": repo_id, "owner_id": owner_id, "pull_number": number,
            "issue_id": issue["id"], "comment_id": ident, "comment_url": comment_url,
            "command": body, "created_at": created, "source_head": None}


def save(db_path, receipt, encoded):
    with closing(sqlite3.connect(db_path)) as db, db:
        db.execute("CREATE TABLE IF NOT EXISTS commands "
                   "(repo TEXT, comment TEXT, receipt TEXT NOT NULL, PRIMARY KEY (repo, comment))")
        key = str(receipt["repository_id"]), str(receipt["comment_id"])
        db.execute("INSERT INTO commands VALUES (?, ?, ?) ON CONFLICT (repo, comment) DO NOTHING",
                   (*key, encoded))
        row = db.execute("SELECT receipt FROM commands WHERE repo = ? AND comment = ?", key).fetchone()
        require(row == (encoded,), "different originals for the same repository and comment ID")


def main():
    parser = argparse.ArgumentParser(description="Read an original lab command from a trusted Actions event.")
    parser.add_argument("--db", help="retain original commands in a local SQLite journal")
    args = parser.parse_args()
    try:
        event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
        receipt = receive(os.environ, event)
        if receipt is not None:
            encoded = json.dumps(receipt, sort_keys=True, separators=(",", ":"))
            if args.db:
                save(args.db, receipt, encoded)
            print(encoded)
    except (KeyError, TypeError, ValueError, OSError, subprocess.SubprocessError, sqlite3.Error) as error:
        parser.exit(1, f"land command unavailable: {error}\n")


if __name__ == "__main__":
    main()
