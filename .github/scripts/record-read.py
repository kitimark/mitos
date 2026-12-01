import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from urllib.parse import quote


class Refused(Exception):
    pass


def require(ok, reason):
    if not ok:
        raise Refused(reason)


def positive(value):
    return type(value) is int and value > 0


def api(route):
    result = subprocess.run(["gh", "api", "--method", "GET", route], capture_output=True, timeout=60)
    require(result.returncode == 0, "GitHub read failed")
    return json.loads(result.stdout)


def pages(route, limit):
    separator = "&" if "?" in route else "?"
    for page in range(1, limit + 1):
        items = api(f"{route}{separator}per_page=100&page={page}")
        require(isinstance(items, list) and len(items) <= 100, "invalid page")
        yield from items
        if len(items) < 100:
            return
    raise Refused("incomplete listing at page bound")


def earlier_finished(repo, number, run_id):
    if number == 1:
        return True
    expected = number
    seen = {}
    for page in range(1, 11):
        data = api(f"repos/{repo}/actions/workflows/record.yml/runs?per_page=100&page={page}")
        runs = data["workflow_runs"]
        require(isinstance(runs, list) and len(runs) <= 100, "invalid workflow run page")
        for run in runs:
            n = run["run_number"]
            require(positive(n) and positive(run["id"]), "invalid workflow run identity")
            if n <= number:
                require(n not in seen or seen[n] == run, "ambiguous workflow run")
                seen[n] = run
        while expected in seen:
            run = seen[expected]
            if expected == number:
                require(run["id"] == run_id, "current workflow run mismatch")
            elif run["status"] != "completed":
                return False
            elif (run["conclusion"] == "success" and run["run_attempt"] == 1
                  and run["head_branch"] == "main" and run["event"] in ("issue_comment", "schedule")
                  and run["path"] == ".github/workflows/record.yml"):
                return True
            expected -= 1
            if expected == 0:
                return True
        if len(runs) < 100:
            break
    raise Refused("incomplete workflow run history")


def activity(repo, pr, path):
    pull = api(f"repos/{repo}/pulls/{pr}")
    require(pull["number"] == pr and pull["base"]["repo"]["full_name"] == repo
            and pull["head"]["repo"]["full_name"] == repo, "unread pull branch")
    ref = quote("refs/heads/" + pull["head"]["ref"], safe="")
    rows = list(pages(f"repos/{repo}/activity?ref={ref}&direction=desc", 20))
    require(rows and rows[0]["after"] == pull["head"]["sha"], "unread tip")
    fields = []
    for row in rows:
        require(row["ref"] == "refs/heads/" + pull["head"]["ref"], "wrong activity ref")
        values = [row["timestamp"], row["activity_type"], row["actor"]["login"],
                  row["before"], row["after"]]
        require(all(isinstance(v, str) and v and not re.search(r"[\s]", v) for v in values),
                "invalid activity")
        fields.append("\t".join(values))
    path.write_text("\n".join(fields) + "\n")


def pr_of(repo, c):
    prefix = f"https://api.github.com/repos/{repo}/issues/"
    address = c["issue_url"]
    require(address.startswith(prefix) and re.fullmatch(r"[1-9][0-9]*", address[len(prefix):]),
            "invalid repository or issue")
    return int(address[len(prefix):])


def complete_comment(repo, c):
    require(positive(c["id"]), "invalid comment id")
    current = api(f"repos/{repo}/issues/comments/{c['id']}")
    require(all(current[k] == c[k] for k in ("id", "issue_url", "created_at", "updated_at", "body"))
            and all(current["user"][k] == c["user"][k] for k in ("id", "login"))
            and current["created_at"] == current["updated_at"], "created comment unavailable")
    return current


def capture():
    if os.environ["GITHUB_EVENT_NAME"] != "issue_comment":
        return
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    if event["action"] != "created" or not event["issue"].get("pull_request"):
        return
    c = event["comment"]
    if "performed_via_github_app" not in c:
        repo = os.environ["GITHUB_REPOSITORY"]
        require(event["repository"]["full_name"] == repo and pr_of(repo, c) == event["issue"]["number"],
                "wrong creation event")
        (Path(os.environ["RUNNER_TEMP"]) / "record-created.json").write_text(json.dumps(complete_comment(repo, c)))


def witnessed_on(repo, head, bot):
    records = {}
    address = f"https://api.github.com/repos/{repo}/statuses/{head}"
    for row in pages(f"repos/{repo}/commits/{head}/statuses", 100):
        require(row["url"] == address, "inconsistent status listing")
        creator = row["creator"]
        if creator["id"] == bot["id"] and creator["login"] == bot["login"]:
            key = (row["context"], row["target_url"])
            value = (row["description"], row["state"])
            require(key not in records or records[key] == value, "conflicting witness statuses")
            records[key] = value
    return records


def event_repository(event, name, repo):
    owner = os.environ["GITHUB_REPOSITORY_OWNER"]
    owner_id = os.environ["GITHUB_REPOSITORY_OWNER_ID"]
    if name == "schedule":
        repo_owner, _, repo_name = repo.partition("/")
        require(isinstance(event, dict) and re.fullmatch(r"[A-Za-z0-9-]+/[A-Za-z0-9_.-]+", repo)
                and repo_owner == owner and repo_name not in (".", "..")
                and re.fullmatch(r"[1-9][0-9]*", owner_id), "invalid runner repository")
        if "repository" in event:
            supplied = event["repository"]
            require(supplied["full_name"] == repo and supplied["owner"]["login"] == owner
                    and positive(supplied["owner"]["id"]) and supplied["owner"]["id"] == int(owner_id),
                    "wrong repository")
        return {"full_name": repo, "owner": {"login": owner, "id": int(owner_id)}}
    repository = event["repository"]
    require(repository["full_name"] == repo and repository["owner"]["login"] == owner
            and str(repository["owner"]["id"]) == owner_id, "wrong repository")
    return repository


def read():
    repo = os.environ["GITHUB_REPOSITORY"]
    name = os.environ["GITHUB_EVENT_NAME"]
    source = Path(os.environ["GITHUB_EVENT_PATH"])
    event = json.loads(source.read_bytes())
    repository = event_repository(event, name, repo)
    owner = repository["owner"]["login"]
    work = Path(os.environ["RUNNER_TEMP"])
    gate = ".lake/build/bin/mitos-gate"
    plans = []
    observed = {}
    bot = None
    deferred = 0

    def visit(c, issue, directory, original=False):
        nonlocal bot, deferred
        pr = pr_of(repo, c)
        require(pr == issue["number"] and positive(pr) and positive(c["id"]), "comment binding")
        if not issue.get("pull_request"):
            return
        if original and "performed_via_github_app" not in c:
            c = json.loads((work / "record-created.json").read_bytes())
            original = False
        require("performed_via_github_app" in c, "unread posting app")
        require(c["created_at"] == c["updated_at"], "edited comment")
        if original:
            input_file = source
        else:
            input_file = directory / "posted.json"
            input_file.write_text(json.dumps(dict(action="created", repository=repository, issue=issue, comment=c)))
        env = os.environ.copy()
        env.pop("RECORD_PUSHES", None)
        if c["performed_via_github_app"] is None and c["user"]["login"] == owner and "/" in c["body"]:
            needed = subprocess.run([gate, "record", "needs-history", str(input_file)],
                                    env=env, capture_output=True, timeout=30)
            require(needed.returncode == 0 and needed.stdout.strip() in (b"true", b"false"),
                    "owner word could not be classified")
            if needed.stdout.strip() == b"true":
                history = directory / f"activity-{pr}"
                if not history.exists():
                    activity(repo, pr, history)
                env["RECORD_PUSHES"] = str(history)
        args = [gate, "record", "witness"]
        if name == "schedule":
            args.append("--sweep")
        result = subprocess.run([*args, str(input_file)], env=env, capture_output=True, timeout=30)
        require(result.returncode == 0, "comment witness failed")
        plan = json.loads(result.stdout)
        if plan is None:
            return
        if name == "schedule":
            if plan == "refused-record":
                print(f"Skipped refused record on PR {pr}, comment {c['id']}")
                return
            wire = directory / "status.json"
            wire.write_bytes(result.stdout)
            checked = subprocess.run([gate, "record", "check-write", repo, str(pr), str(c["id"]), str(wire)],
                                     env=env, capture_output=True, timeout=30)
            require(checked.returncode == 0 and checked.stdout.strip() == b"true", "invalid witness output")
            if bot is None:
                bot = api("users/mitos-pr-updater%5Bbot%5D")
                require(bot["login"] == "mitos-pr-updater[bot]" and bot["type"] == "Bot"
                        and positive(bot["id"]), "unread witness account")
            head = plan["sha"]
            if head not in observed:
                observed[head] = witnessed_on(repo, head, bot)
            key = (plan["context"], plan["target_url"])
            if key in observed[head]:
                require(observed[head][key] == (plan["description"], plan["state"]), "conflicting replay")
                return
            if len(plans) == 128:
                deferred += 1
                return
        plans.append(plan)

    with tempfile.TemporaryDirectory(dir=work) as tmp:
        directory = Path(tmp)
        if name == "issue_comment":
            require(event["action"] == "created", "unexpected event action")
            visit(event["comment"], event["issue"], directory, True)
        elif name == "workflow_dispatch":
            cid = event["inputs"]["comment"]
            require(isinstance(cid, str) and re.fullmatch(r"[1-9][0-9]{0,19}", cid), "invalid comment id")
            c = api(f"repos/{repo}/issues/comments/{cid}")
            require(c["id"] == int(cid), "dispatch comment mismatch")
            issue = api(f"repos/{repo}/issues/{pr_of(repo, c)}")
            require(issue.get("pull_request"), "dispatch requires a pull request comment")
            visit(c, issue, directory)
        elif name == "schedule":
            for pull in pages(f"repos/{repo}/pulls?state=open", 5):
                pr = pull["number"]
                require(positive(pr), "invalid pull number")
                issue = {"number": pr, "pull_request": {"url": pull["url"]}}
                for c in pages(f"repos/{repo}/issues/{pr}/comments", 20):
                    if c["created_at"] == c["updated_at"]:
                        visit(c, issue, directory)
        else:
            raise Refused("unexpected trigger")
    number, run_id = int(os.environ["GITHUB_RUN_NUMBER"]), int(os.environ["GITHUB_RUN_ID"])
    require(number > 0 and run_id > 0 and os.environ["GITHUB_RUN_ATTEMPT"] == "1", "invalid run")
    for attempt in range(31):
        if earlier_finished(repo, number, run_id):
            break
        if attempt == 30:
            raise Refused("earlier witness still running")
        time.sleep(10)
    if deferred:
        print(f"Deferred {deferred} unwitnessed rows to the next sweep")
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        print("plan=" + json.dumps(plans, separators=(",", ":")), file=out)


if __name__ == "__main__":
    try:
        if sys.argv[1:] == ["capture"]:
            capture()
        else:
            require(not sys.argv[1:], "unexpected arguments")
            read()
    except (Refused, KeyError, TypeError, ValueError, OSError, subprocess.SubprocessError) as error:
        sys.exit(str(error) if isinstance(error, Refused) else "record read failed")
