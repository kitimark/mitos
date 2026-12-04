import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from urllib.parse import quote


class Incomplete(Exception):
    pass


GATE_DIR = Path(__file__).resolve().parents[2] / "gate"
GATE = GATE_DIR.parent / ".lake/build/bin/mitos-gate"
SHA = re.compile(r"[0-9a-f]{40}")
OPEN = "pulls?state=open&sort=created&direction=asc&per_page=100"


def run(*args, check=True, input_bytes=None):
    return subprocess.run(
        ["timeout", "-k", "5", "120", *args],
        check=check, stdin=subprocess.DEVNULL if input_bytes is None else None,
        input=input_bytes, capture_output=True,
    )


def origin():
    url = run("git", "remote", "get-url", "origin").stdout.decode().strip()
    match = re.fullmatch(
        r"(?:https://github\.com/|git@github\.com:|ssh://git@github\.com/)"
        r"([A-Za-z0-9_-]+/[A-Za-z0-9_.-]+?)(?:\.git)?/?", url,
    )
    if not match or match[1].split("/")[1] in {".", ".."}:
        raise Incomplete("origin is not a GitHub.com repository")
    return match[1]


def pages(value, key):
    if not isinstance(value, list) or not value or not all(isinstance(p, list) for p in value):
        raise Incomplete("incomplete paginated response")
    rows = [row for page in value for row in page]
    if not all(isinstance(row, dict) and type(row.get(key)) is int and row[key] > 0 for row in rows):
        raise Incomplete(f"invalid {key} in paginated response")
    if len({row[key] for row in rows}) != len(rows):
        raise Incomplete(f"duplicate {key} in paginated response")
    return rows


def read(repo, endpoint, *flags, key=None, flat=False):
    if key:
        flags = (*flags, "--paginate", "--slurp")
    path = f"repos/{repo}" + (f"/{endpoint}" if endpoint else "")
    try:
        response = run("gh", "api", "--hostname", "github.com", *flags, path)
        value = json.loads(response.stdout)
        if key:
            pages(value, key)
        elif flat:
            if not isinstance(value, list):
                raise Incomplete("expected an array")
        elif not isinstance(value, dict):
            raise Incomplete("expected an object")
        return value
    except subprocess.CalledProcessError as error:
        if b"unknown flag: --slurp" in error.stderr:
            raise Incomplete("GitHub CLI must support 'gh api --paginate --slurp'") from error
        raise Incomplete(f"incomplete read of {path}") from error
    except (ValueError, Incomplete) as error:
        raise Incomplete(f"incomplete read of {path}") from error


def save(folder, name, value):
    (folder / f"{name}.json").write_text(json.dumps(value), encoding="utf-8")


def optional_read(*args, **kwargs):
    try:
        return read(*args, **kwargs)
    except Incomplete:
        return None


def repository_identity(metadata):
    owner = metadata.get("owner")
    if not isinstance(owner, dict):
        raise Incomplete("missing repository owner")
    return (metadata.get("id"), metadata.get("full_name"), owner.get("id"), owner.get("login"), owner.get("type"))


def branch(repo):
    response = read(repo, "branches/main")
    commit = response.get("commit")
    sha = commit.get("sha") if isinstance(commit, dict) else None
    if response.get("name") != "main" or not isinstance(sha, str) or not SHA.fullmatch(sha):
        raise Incomplete("missing main revision")
    return sha, response.get("protected"), response.get("protection")


def inventory(repo):
    result = read(repo, OPEN, key="number")
    identity = {}
    for pr in pages(result, "number"):
        if pr.get("state") not in {"open", "closed"} or type(pr.get("draft")) is not bool:
            raise Incomplete(f"missing PR state for #{pr['number']}")
        identity[pr["number"]] = [
            pr.get(k) for k in ("state", "merged", "merged_at", "draft", "user", "labels", "updated_at")
        ]
        for ref in ("base", "head"):
            data = pr.get(ref)
            if not isinstance(data, dict):
                raise Incomplete(f"missing {ref} on #{pr['number']}")
            repository = data.get("repo")
            name = repository.get("full_name") if isinstance(repository, dict) else None
            repo_id = repository.get("id") if isinstance(repository, dict) else None
            identity[pr["number"]].append((data.get("sha"), data.get("ref"), name, repo_id))
    return result, identity


def activity(repo, pr):
    head = pr["head"]
    source = head.get("repo")
    ref = head.get("ref")
    if not isinstance(source, dict) or source.get("full_name") != repo or not isinstance(ref, str) or not ref:
        return None
    query_ref = quote(f"refs/heads/{ref}", safe="")
    return optional_read(repo, f"activity?ref={query_ref}&direction=desc&per_page=1", flat=True)


def changed_paths(pages):
    if not isinstance(pages, list) or not all(isinstance(page, list) for page in pages):
        raise ValueError("invalid file pages")
    for page in pages:
        for row in page:
            if not isinstance(row, dict) or "filename" not in row:
                raise ValueError("invalid file row")
            names = [row["filename"]]
            if "previous_filename" in row:
                names.append(row["previous_filename"])
            for name in names:
                if not isinstance(name, str) or not name or "\0" in name:
                    raise ValueError("invalid file name")
                yield name.encode() + b"\0"


def spec_route(folder, number):
    try:
        files = json.loads((folder / f"review-files-{number}.json").read_bytes())
        paths = b"".join(changed_paths(files))
        if not paths:
            return b"unavailable"
        result = run("bash", GATE_DIR.parent / ".github/scripts/ci-trust.sh", "spec-paths",
                     input_bytes=paths, check=False)
    except (OSError, ValueError):
        return b"unavailable"
    if result.returncode == 0 and result.stdout in (b"ordinary\n", b"required\n"):
        return result.stdout.rstrip(b"\n")
    return b"unavailable"


def stacks(repo):
    return optional_read(repo, "stacks?per_page=100", "-H", "X-GitHub-Api-Version: 2026-03-10", key="number")


def latest_ci(repo, head):
    return optional_read(repo, f"actions/workflows/ci.yml/runs?event=pull_request&head_sha={head}&per_page=1")


def collect(repo, folder):
    metadata = read(repo, "")
    owner = repository_identity(metadata)
    save(folder, "repo", metadata)
    main, protected, protection = branch(repo)
    if protected is True and isinstance(protection, dict):
        save(folder, "protection", protection)
    stack_rows = stacks(repo)
    if stack_rows is not None:
        save(folder, "stacks", stack_rows)
    listed, initial = inventory(repo)
    save(folder, "open", listed)
    comments_by_pr, events_by_pr, activities, latest = {}, {}, {}, {}
    for pr in pages(listed, "number"):
        number = pr["number"]
        if pr["state"] == "closed" or pr.get("merged") is True or pr.get("merged_at") is not None:
            continue
        comments = read(repo, f"issues/{number}/comments?per_page=100", key="id")
        comments_by_pr[number] = comments
        save(folder, f"comments-{number}", comments)
        bodies = [row.get("body") for row in pages(comments, "id")]
        if not any(body in ("/land", "/hold") for body in bodies):
            continue
        events = optional_read(repo, f"issues/{number}/events?per_page=100", key="id")
        events_by_pr[number] = events
        if events is not None:
            save(folder, f"events-{number}", events)
        recent = activity(repo, pr)
        activities[number] = (pr, recent)
        if recent is not None:
            save(folder, f"activity-{number}", recent)
        head = pr["head"].get("sha")
        if not isinstance(head, str) or not SHA.fullmatch(head):
            continue
        route = run("bash", GATE_DIR / "read-review-route.sh", GATE, repo, str(number), head, main, folder,
                    check=False)
        if route.returncode or route.stdout not in (b"ordinary\n", b"protected\n"):
            continue
        (folder / f"view-spec-{number}").write_bytes(spec_route(folder, number) + b"\n")
        ci = run("bash", GATE_DIR / "read-ordinary-ci.sh", repo, str(number), head, folder, check=False)
        if ci.returncode:
            (folder / f"ordinary-run-{number}.json").unlink(missing_ok=True)
        latest[number] = head, latest_ci(repo, head)
        if latest[number][1] is not None:
            save(folder, f"latest-ci-{number}", latest[number][1])

    for number, before in comments_by_pr.items():
        if before != read(repo, f"issues/{number}/comments?per_page=100", key="id"):
            raise Incomplete(f"issues/comments changed on #{number}")
    for number, before in events_by_pr.items():
        if before != optional_read(repo, f"issues/{number}/events?per_page=100", key="id"):
            raise Incomplete(f"issue events changed on #{number}")
    for number, (pr, before) in activities.items():
        if before != activity(repo, pr):
            raise Incomplete(f"source branch activity changed on #{number}")
    for number, (head, before) in latest.items():
        if before != latest_ci(repo, head):
            raise Incomplete(f"latest CI run changed on #{number}")
    if stack_rows != stacks(repo):
        raise Incomplete("stack membership changed")
    if inventory(repo)[1] != initial:
        raise Incomplete("open PRs or their revisions changed")
    if branch(repo) != (main, protected, protection):
        raise Incomplete("main or its protection changed")
    if repository_identity(read(repo, "")) != owner:
        raise Incomplete("repository or its owner changed")
    return main


def main():
    parser = argparse.ArgumentParser(prog="land.sh queue")
    parser.add_argument("--limit", type=int, metavar="N")
    args = parser.parse_args()
    if args.limit is not None and args.limit < 0:
        parser.error("--limit must be nonnegative")
    if not os.access(GATE, os.X_OK):
        parser.exit(2, "land queue: build the operator checkout with 'lake build mitos-gate'\n")
    os.environ["GH_HOST"] = "github.com"
    try:
        os.chdir(os.environ.get("CLAUDE_PROJECT_DIR") or ".")
        repo = origin()
        with tempfile.TemporaryDirectory(prefix="mitos-land-queue-") as temp:
            at = collect(repo, Path(temp))
            command = [GATE, "land-view", temp, repo, at]
            if args.limit is not None:
                command.append(str(args.limit))
            return subprocess.run(command, check=False).returncode
    except (Incomplete, OSError, subprocess.CalledProcessError, UnicodeError) as error:
        print(f"land queue: wait, {error}; rerun the queue", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
