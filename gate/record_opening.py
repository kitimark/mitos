import json
import os
import re
import sys
import tempfile
from datetime import datetime
from pathlib import Path


OPENING_LIMIT = 2 * 1024 * 1024
MAIN = "refs/heads/main"
WORKFLOW = ".github/workflows/record.yml"


class OpeningRefused(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise OpeningRefused(message)


def numeric_id(value):
    require(type(value) is int and value > 0, "invalid GitHub identifier")
    return value


def runner_id(text):
    require(re.fullmatch(r"[1-9][0-9]*", text), "invalid numeric configuration")
    return int(text)


def commit(text):
    return isinstance(text, str) and re.fullmatch(r"[0-9a-f]{40}", text) and text != "0" * 40


def repository_key(record):
    return record["full_name"], numeric_id(record["id"])


def read_bounded(path):
    with path.open("rb") as stream:
        data = stream.read(OPENING_LIMIT + 1)
    require(len(data) <= OPENING_LIMIT, "capture input exceeds size bound")
    return data


def write_opening(env, output):
    name = env["GITHUB_REPOSITORY"]
    owner = env["GITHUB_REPOSITORY_OWNER"]
    revision = env["GITHUB_WORKFLOW_SHA"]
    require(re.fullmatch(r"[A-Za-z0-9-]+/[A-Za-z0-9_.-]+", name)
            and name.split("/")[1] not in (".", "..") and name.split("/")[0] == owner
            and commit(revision) and env["GITHUB_SHA"] == revision and env["GITHUB_REF"] == MAIN
            and env["GITHUB_WORKFLOW_REF"] == f"{name}/{WORKFLOW}@{MAIN}"
            and env["GITHUB_RUN_ATTEMPT"] == "1" and env["GITHUB_EVENT_NAME"] == "pull_request_target",
            "unexpected workflow provenance")
    source = {"run_id": runner_id(env["GITHUB_RUN_ID"]), "revision": revision}
    repository = name, runner_id(env["GITHUB_REPOSITORY_ID"])
    event = json.loads(read_bounded(Path(env["GITHUB_EVENT_PATH"])))
    event_repo = event["repository"]
    require(repository_key(event_repo) == repository and event_repo["owner"]["login"] == owner
            and numeric_id(event_repo["owner"]["id"]) == runner_id(env["GITHUB_REPOSITORY_OWNER_ID"]),
            "unexpected event repository or owner")
    require(event["action"] == "opened", "wrong PR opening event")
    pull = event["pull_request"]
    base, head = pull["base"], pull["head"]
    numeric_id(pull["id"])
    require(numeric_id(event["number"]) == numeric_id(pull["number"])
            and base["ref"] == "main" and repository_key(base["repo"]) == repository
            and repository_key(head["repo"]) == repository and commit(head["sha"])
            and isinstance(head["ref"], str) and head["ref"], "wrong PR opening coordinates")
    require(re.fullmatch(r"[0-9]{4}(-[0-9]{2}){2}T[0-9]{2}(:[0-9]{2}){2}Z", pull["created_at"]),
            "invalid GitHub timestamp")
    datetime.fromisoformat(pull["created_at"][:-1])
    require(output.name == "opening.json", "unexpected opening capture filename")
    data = json.dumps({"source": source, "event": event}, ensure_ascii=False,
                      separators=(",", ":"), allow_nan=False).encode() + b"\n"
    require(len(data) <= OPENING_LIMIT, "capture output exceeds size bound")
    with tempfile.TemporaryDirectory(dir=output.parent) as scratch:
        candidate = Path(scratch) / output.name
        with candidate.open("xb") as stream:
            stream.write(data)
            stream.flush()
            os.fsync(stream.fileno())
        try:
            os.link(candidate, output)
        except FileExistsError:
            require(read_bounded(output) == data, "capture already exists with different evidence")
        directory = os.open(output.parent, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(directory)
        finally:
            os.close(directory)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: record_opening.py PATH/opening.json")
    try:
        write_opening(os.environ, Path(sys.argv[1]))
    except OpeningRefused as error:
        sys.exit(f"Land capture refused: {error}")
    except (KeyError, TypeError, ValueError, OSError, RecursionError):
        sys.exit("Land capture refused: unavailable opening input")
