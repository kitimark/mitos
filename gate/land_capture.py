import argparse
import hashlib
import io
import json
import os
import re
import subprocess
import sys
import tempfile
import zipfile
from dataclasses import dataclass
from email import policy
from email.parser import BytesHeaderParser
from itertools import pairwise
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from review_receipts import (INPUT_LIMIT, SHA, EvidenceUnavailable, Response, ReviewReceipts,
                             account, encode, positive_id, repository_key, require, timestamp)


MAIN = "refs/heads/main"
WORKFLOW = ".github/workflows/record.yml"
OPENING_FILE = "opening.json"
ARCHIVE_LIMIT = 2 * 1024 * 1024
OWNER_COMMAND = re.compile(r"/land(?: [0-9a-f]{40} [1-9][0-9]*)?")


def decimal(text):
    require(re.fullmatch(r"[1-9][0-9]*", text), "invalid numeric configuration")
    return int(text)


def read_bytes(path, limit):
    with path.open("rb") as stream:
        data = stream.read(limit + 1)
    require(len(data) <= limit, "capture input exceeds size bound")
    return data


def save(path, value):
    data = encode(value) + b"\n"
    require(len(data) <= INPUT_LIMIT, "capture output exceeds size bound")
    with tempfile.TemporaryDirectory(dir=path.parent) as directory:
        candidate = Path(directory) / path.name
        with candidate.open("xb") as stream:
            stream.write(data)
            stream.flush()
            os.fsync(stream.fileno())
        try:
            os.link(candidate, path)
        except FileExistsError:
            require(read_bytes(path, INPUT_LIMIT) == data, "capture already exists with different evidence")
        fd = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)


@dataclass(frozen=True)
class Runner:
    repository: str
    repository_id: int
    owner: tuple[str, int]
    run_id: int
    revision: str

    @classmethod
    def read(cls, env, event_name):
        repo = env["GITHUB_REPOSITORY"]
        revision = env["GITHUB_SHA"]
        owner = env["GITHUB_REPOSITORY_OWNER"]
        require(re.fullmatch(r"[A-Za-z0-9-]+/[A-Za-z0-9_.-]+", repo)
                and repo.split("/")[1] not in (".", "..") and repo.split("/")[0] == owner
                and SHA.fullmatch(revision) and revision != "0" * 40
                and env["GITHUB_WORKFLOW_SHA"] == revision and env["GITHUB_REF"] == MAIN
                and env["GITHUB_WORKFLOW_REF"] == f"{repo}/{WORKFLOW}@{MAIN}"
                and env["GITHUB_RUN_ATTEMPT"] == "1" and env["GITHUB_EVENT_NAME"] == event_name,
                "unexpected workflow provenance")
        return cls(repo, decimal(env["GITHUB_REPOSITORY_ID"]),
                   (owner, decimal(env["GITHUB_REPOSITORY_OWNER_ID"])),
                   decimal(env["GITHUB_RUN_ID"]), revision)

    def check_event(self, event):
        repository = event["repository"]
        require(repository_key(repository) == (self.repository, self.repository_id)
                and account(repository["owner"]) == self.owner, "unexpected event repository or owner")

    def source(self):
        return {"run_id": self.run_id, "revision": self.revision}


def request(method, route, token, payload=None):
    require(token, "missing workflow API token")
    args = ["gh", "api", "--hostname", "github.com", "--include", "--method", method,
            "-H", "Cache-Control: no-cache", route.lstrip("/")]
    if payload is not None:
        args += ["--input", "-"]
    result = subprocess.run(args, input=encode(payload) if payload is not None else b"",
                            capture_output=True, timeout=60, env={
                                "PATH": os.environ["PATH"], "GH_TOKEN": token, "GH_PROMPT_DISABLED": "1",
                                "GH_NO_UPDATE_NOTIFIER": "1",
                            })
    require(result.returncode == 0 and len(result.stdout) <= INPUT_LIMIT, "GitHub request failed")
    parts = re.split(rb"\r?\n\r?\n", result.stdout, maxsplit=1)
    require(len(parts) == 2, "unread GitHub response")
    headers, body = parts
    status, _, fields = headers.partition(b"\n")
    matched = re.fullmatch(rb"HTTP/[0-9.]+ ([0-9]{3})(?: [^\r\n]*)?", status.rstrip(b"\r"))
    require(matched, "unread GitHub response")
    links = BytesHeaderParser(policy=policy.default).parsebytes(fields).get_all("Link", [])
    return Response(int(matched[1]), json.loads(body), ", ".join(links))


def opening_event(receipts, runner, ident, archive_path):
    root = f"/repos/{runner.repository}/actions"
    artifact = receipts.object_at(f"{root}/artifacts/{ident}")
    source = artifact["workflow_run"]
    run_id = positive_id(source["id"])
    run = receipts.object_at(f"{root}/runs/{run_id}")
    revision = source["head_sha"]
    require(positive_id(artifact["id"]) == ident and artifact["expired"] is False
            and positive_id(source["repository_id"]) == runner.repository_id
            and positive_id(source["head_repository_id"]) == runner.repository_id
            and source["head_branch"] == "main" and SHA.fullmatch(revision)
            and positive_id(run["id"]) == run_id and positive_id(run["run_attempt"]) == 1
            and run["path"] == WORKFLOW and run["event"] == "pull_request_target"
            and run["head_branch"] == "main" and run["head_sha"] == revision
            and run["status"] == "completed" and run["conclusion"] == "success"
            and repository_key(run["repository"]) == (runner.repository, runner.repository_id)
            and repository_key(run["head_repository"]) == (runner.repository, runner.repository_id),
            "untrusted opening artifact source")
    archive = read_bytes(archive_path, ARCHIVE_LIMIT)
    require(artifact["digest"] == "sha256:" + hashlib.sha256(archive).hexdigest(),
            "opening artifact digest mismatch")
    with zipfile.ZipFile(io.BytesIO(archive)) as bundle:
        entries = bundle.infolist()
        require(len(entries) == 1 and entries[0].filename == OPENING_FILE
                and entries[0].file_size <= ARCHIVE_LIMIT, "invalid opening artifact contents")
        saved = json.loads(bundle.read(entries[0]))
    require(saved["source"] == {"run_id": run_id, "revision": revision}, "opening capture source mismatch")
    opening = saved["event"]
    runner.check_event(opening)
    opened = receipts.opening(opening)
    require(artifact["name"] == f"land-opening-{opened.number}", "opening artifact name mismatch")
    return opening


def comment_app(comment):
    app = comment.get("performed_via_github_app")
    if isinstance(app, dict):
        return app["slug"], positive_id(app["id"])
    return None


def owner_capture(receipts, runner, opening, artifact_id, event, owner_app):
    opened = receipts.opening(opening)
    comment_id = receipts.publication_id(opened, event)
    comment = event["comment"]
    created = timestamp(comment["created_at"])
    require(comment_app(comment) == owner_app
            and account(event["sender"]) == runner.owner and event["sender"]["type"] == "User"
            and comment["user"]["type"] == "User" and comment["created_at"] == comment["updated_at"]
            and comment["issue_url"] == f"https://api.github.com/repos/{runner.repository}/issues/{opened.number}"
            and OWNER_COMMAND.fullmatch(comment["body"]), "unverified original owner command")
    receipts.writer_account()
    current, activity, evidence, _ = receipts.collect(opened)
    require(any(row["id"] == comment_id and
                all(row[key] == comment[key] for key in ("body", "created_at", "updated_at", "issue_url"))
                and account(row["user"]) == runner.owner
                and comment_app(row) == owner_app
                for row in evidence["comments"]), "original owner command changed or is unavailable")

    times = [timestamp(row["timestamp"]) for row in activity]
    require(all(newer >= older for newer, older in pairwise(times)), "inconsistent head activity order")
    require(created not in times, "owner command and head activity share a second")
    prior = [row for at, row in zip(times, activity) if at < created]
    require(prior, "missing head at owner command creation")
    latest = [row for row in prior if row["timestamp"] == prior[0]["timestamp"]]
    head = latest[0]["after"]
    require(all(row["after"] == head and row["activity_type"] != "merge_queue_merge" for row in latest)
            and head != "0" * 40, "ambiguous head at owner command creation")

    fold = receipts.fold(opened, receipts.evidence_for_pull(opened, evidence))
    return {
        "version": 1, "source": runner.source(), "opening_artifact_id": artifact_id,
        "event": event, "head_at_creation": head,
        "observed_tip": current["head"]["sha"], "observed_activity": activity, "observed_receipts": fold,
        "review_history_at_creation": None,
    }


def main():
    parser = argparse.ArgumentParser()
    commands = parser.add_subparsers(dest="mode", required=True)
    commands.add_parser("opening").add_argument("output", type=Path)
    for mode in ("review", "owner"):
        command = commands.add_parser(mode)
        command.add_argument("artifact_id")
        command.add_argument("archive", type=Path)
        command.add_argument("output", type=Path)
    args = parser.parse_args()
    env = os.environ
    try:
        runner = Runner.read(env, "pull_request_target" if args.mode == "opening" else "issue_comment")
        event = json.loads(read_bytes(Path(env["GITHUB_EVENT_PATH"]), ARCHIVE_LIMIT))
        runner.check_event(event)
        if args.mode == "opening":
            receipts = ReviewReceipts(runner.repository, runner.repository_id, 0, None)
            receipts.opening(event)
            require(args.output.name == OPENING_FILE, "unexpected opening capture filename")
            save(args.output, {"source": runner.source(), "event": event})
            return 0

        if args.mode == "owner":
            app = (env["LAND_OWNER_APP_SLUG"], decimal(env["LAND_OWNER_APP_ID"]))
            require(re.fullmatch(r"[a-z0-9-]+", app[0]), "invalid owner channel configuration")
        receipts = ReviewReceipts(runner.repository, runner.repository_id, decimal(env["LAND_RECEIPT_BOT_ID"]),
                                  lambda route: request("GET", route, env["GH_TOKEN"]))
        artifact_id = decimal(args.artifact_id)
        opening = opening_event(receipts, runner, artifact_id, args.archive)
        if args.mode == "review":
            result = receipts.record(opening, event, lambda route, payload: request(
                "POST", route, env["RECORD_APP_TOKEN"], payload))
        else:
            result = owner_capture(receipts, runner, opening, artifact_id, event, app)
        save(args.output, result)
        return 0
    except EvidenceUnavailable as error:
        print(f"Land capture refused: {error}", file=sys.stderr)
    except (KeyError, TypeError, ValueError, OSError, subprocess.SubprocessError, zipfile.BadZipFile):
        print("Land capture refused: unavailable input or transport", file=sys.stderr)
    return 1


if __name__ == "__main__":
    sys.exit(main())
