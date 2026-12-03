import argparse
import base64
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
from pathlib import Path
from urllib.parse import urlencode

sys.path.insert(0, str(Path(__file__).resolve().parent))
from opening_attestation import verify_opening
from record_opening import MAIN, OPENING_LIMIT, WORKFLOW, OpeningRefused, write_opening
from review_receipts import (INPUT_LIMIT, SHA, EvidenceUnavailable, Response, ReviewReceipts,
                             account, encode, positive_id, repository_key, require, run_gate)


OPENING_FILE = "opening.json"
LEGACY_CONTEXTS = ("mitos/verdict/", "mitos/word/")
OWNER_COMMAND = re.compile(r"/hold|/land(?: [0-9a-f]{40} [1-9][0-9]*)?")


def decimal(text):
    require(re.fullmatch(r"[1-9][0-9]*", text), "invalid numeric configuration")
    return int(text)


def read_bytes(path, limit):
    with path.open("rb") as stream:
        data = stream.read(limit + 1)
    require(len(data) <= limit, "capture input exceeds size bound")
    return data


def save(path, value, limit=INPUT_LIMIT):
    data = encode(value) + b"\n"
    require(len(data) <= limit, "capture output exceeds size bound")
    with tempfile.TemporaryDirectory(dir=path.parent) as directory:
        candidate = Path(directory) / path.name
        with candidate.open("xb") as stream:
            stream.write(data)
            stream.flush()
            os.fsync(stream.fileno())
        try:
            os.link(candidate, path)
        except FileExistsError:
            require(read_bytes(path, limit) == data, "capture already exists with different evidence")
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
    def read(cls, env):
        repo = env["GITHUB_REPOSITORY"]
        revision = env["GITHUB_SHA"]
        owner = env["GITHUB_REPOSITORY_OWNER"]
        require(re.fullmatch(r"[A-Za-z0-9-]+/[A-Za-z0-9_.-]+", repo)
                and repo.split("/")[1] not in (".", "..") and repo.split("/")[0] == owner
                and SHA.fullmatch(revision) and revision != "0" * 40
                and env["GITHUB_WORKFLOW_SHA"] == revision and env["GITHUB_REF"] == MAIN
                and env["GITHUB_WORKFLOW_REF"] == f"{repo}/{WORKFLOW}@{MAIN}"
                and env["GITHUB_RUN_ATTEMPT"] == "1" and env["GITHUB_EVENT_NAME"] == "issue_comment",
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


def gh_bytes(method, route, token, options, payload, limit):
    env = {"PATH": os.environ["PATH"], "GH_PROMPT_DISABLED": "1", "GH_NO_UPDATE_NOTIFIER": "1"}
    if token:
        env["GH_TOKEN"] = token
    else:
        require(method == "GET", "missing workflow API token")
        env.update({key: os.environ[key] for key in ("HOME", "GH_CONFIG_DIR", "XDG_CONFIG_HOME") if key in os.environ})
    args = ["gh", "api", "--hostname", "github.com", *options, "--method", method,
            "-H", "Cache-Control: no-cache", route.lstrip("/")]
    if payload is not None:
        args += ["--input", "-"]
    result = subprocess.run(args, input=encode(payload) if payload is not None else b"",
                            capture_output=True, timeout=60, env=env)
    require(result.returncode == 0 and len(result.stdout) <= limit, "GitHub request failed")
    return result.stdout


def decode_response(data):
    parts = re.split(rb"\r?\n\r?\n", data, maxsplit=1)
    require(len(parts) == 2, "unread GitHub response")
    headers, body = parts
    status, _, fields = headers.partition(b"\n")
    matched = re.fullmatch(rb"HTTP/[0-9.]+ ([0-9]{3})(?: [^\r\n]*)?", status.rstrip(b"\r"))
    require(matched, "unread GitHub response")
    links = BytesHeaderParser(policy=policy.default).parsebytes(fields).get_all("Link", [])
    return Response(int(matched[1]), json.loads(body), ", ".join(links))


def request(method, route, token, payload=None):
    require(token, "missing workflow API token")
    return decode_response(gh_bytes(method, route, token, ["--include"], payload, INPUT_LIMIT))


def read_request(route, token=None):
    return decode_response(gh_bytes("GET", route, token, ["--include"], None, INPUT_LIMIT))


def artifact_id(receipts, name):
    query = urlencode({"name": name, "per_page": 2})
    response = receipts.get(f"/repos/{receipts.repository}/actions/artifacts?{query}")
    require(response.status == 200 and not response.link and type(response.body["total_count"]) is int
            and response.body["total_count"] == 1
            and isinstance(response.body["artifacts"], list) and len(response.body["artifacts"]) == 1,
            "missing or ambiguous capture artifact")
    item = response.body["artifacts"][0]
    require(item["name"] == name and item["expired"] is False, "unavailable capture artifact")
    return positive_id(item["id"])


def download_zip(receipts, ident, limit, token=None):
    return gh_bytes("GET", f"/repos/{receipts.repository}/actions/artifacts/{positive_id(ident)}/zip",
                    token, [], None, limit)


def archive_source(receipts, ident, event_name):
    root = f"/repos/{receipts.repository}/actions"
    artifact = receipts.object_at(f"{root}/artifacts/{positive_id(ident)}")
    source = artifact["workflow_run"]
    run_id = positive_id(source["id"])
    run = receipts.object_at(f"{root}/runs/{run_id}")
    repository = (receipts.repository, receipts.repository_id)
    require(positive_id(artifact["id"]) == ident and artifact["expired"] is False
            and positive_id(source["repository_id"]) == receipts.repository_id
            and positive_id(source["head_repository_id"]) == receipts.repository_id
            and SHA.fullmatch(source["head_sha"]) and source["head_sha"] != "0" * 40
            and positive_id(run["id"]) == run_id and positive_id(run["run_attempt"]) == 1
            and run["path"] == WORKFLOW and run["event"] == event_name
            and run["head_branch"] == source["head_branch"] and run["head_sha"] == source["head_sha"]
            and run["status"] == "completed" and run["conclusion"] == "success"
            and repository_key(run["repository"]) == repository
            and repository_key(run["head_repository"]) == repository, "untrusted capture artifact source")
    return artifact, run


def archive_members(artifact, limits, read_zip):
    size = positive_id(artifact["size_in_bytes"])
    require(size <= sum(limits.values()) + 256 * 1024, "capture archive exceeds size bound")
    archive = read_zip(artifact["id"], size)
    require(len(archive) == size, "capture artifact size mismatch")
    require(artifact["digest"] == "sha256:" + hashlib.sha256(archive).hexdigest(),
            "capture artifact digest mismatch")
    with zipfile.ZipFile(io.BytesIO(archive)) as bundle:
        entries = bundle.infolist()
        require(len(entries) == len(limits) and {entry.filename for entry in entries} == limits.keys()
                and all(entry.file_size <= limits[entry.filename] and not entry.flag_bits & 1
                        and entry.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)
                        for entry in entries), "invalid capture artifact contents")
        return {entry.filename: bundle.read(entry) for entry in entries}


def archived_capture(receipts, ident, read_zip):
    artifact, run = archive_source(receipts, ident, "issue_comment")
    require(run["head_branch"] == "main", "untrusted capture artifact source")
    members = archive_members(artifact, {"capture.json": INPUT_LIMIT}, read_zip)
    saved = json.loads(members["capture.json"])
    require(saved["source"] == {"run_id": run["id"], "revision": run["head_sha"]}, "capture source mismatch")
    return artifact["name"], saved, artifact["digest"]


def check_opening_producer(receipts, revision):
    require(SHA.fullmatch(revision) and revision != "0" * 40, "invalid signed producer revision")
    root = Path(__file__).resolve().parents[1]
    for path in (WORKFLOW, "gate/record_opening.py"):
        trusted = read_bytes(root / path, 64 * 1024)
        obj = receipts.object_at(f"/repos/{receipts.repository}/contents/{path}?ref={revision}")
        require(obj["path"] == path and obj["type"] == "file" and obj["encoding"] == "base64"
                and type(obj["size"]) is int and obj["size"] == len(trusted)
                and base64.b64decode(obj["content"].replace("\n", ""), validate=True) == trusted,
                "opening producer differs from audited code")


def opening_event(receipts, ident, number, owner, read_zip):
    artifact, run = archive_source(receipts, ident, "pull_request_target")
    require(artifact["name"] == f"land-opening-{number}", "opening artifact name mismatch")
    bundle = "opening.sigstore.json"
    members = archive_members(artifact, {OPENING_FILE: OPENING_LIMIT, bundle: 256 * 1024}, read_zip)
    subject = members[OPENING_FILE]
    revision = verify_opening(subject, members[bundle], receipts.repository,
                              receipts.repository_id, owner[1], run["id"])
    saved = json.loads(subject)
    require(positive_id(saved["source"]["run_id"]) == run["id"]
            and saved["source"] == {"run_id": run["id"], "revision": revision}, "capture source mismatch")
    event = saved["event"]
    opened = receipts.opening(event)
    require(opened.number == number and account(event["repository"]["owner"]) == owner
            and event["pull_request"]["base"]["ref"] == "main"
            and run["head_sha"] == opened.head and "refs/heads/" + run["head_branch"] == opened.ref,
            "untrusted original pull coordinates")
    check_opening_producer(receipts, revision)
    return event, opened, artifact["digest"]


def comment_app(comment):
    app = comment.get("performed_via_github_app")
    if isinstance(app, dict):
        return app["slug"], positive_id(app["id"])
    return None


def owner_original(receipts, opened, event, owner, owner_app):
    receipts.publication_id(opened, event)
    comment = event["comment"]
    require(account(event["repository"]["owner"]) == owner and comment_app(comment) == owner_app
            and account(event["sender"]) == owner and event["sender"]["type"] == "User"
            and comment["user"]["type"] == "User" and comment["created_at"] == comment["updated_at"]
            and comment["issue_url"] == f"https://api.github.com/repos/{receipts.repository}/issues/{opened.number}"
            and OWNER_COMMAND.fullmatch(comment["body"]), "unverified original owner command")
    return comment


def same_owner_copy(current, original):
    return (all(current[key] == original[key] for key in ("id", "body", "created_at", "updated_at", "issue_url"))
            and account(current["user"]) == account(original["user"]) and current["user"]["type"] == "User"
            and comment_app(current) == comment_app(original))


def publication_capture(receipts, runner, opening, opening_id, event, post_status):
    fold, status = receipts.record_with_readback(opening, event, post_status)
    return {"version": 1, "source": runner.source(), "opening_artifact_id": opening_id,
            "event": event, "receipt_status": status, "observed_receipts": fold}


def legacy_buckets(heads):
    return [{"head": bucket["head"],
             "statuses": [row for row in bucket["statuses"] if row["context"].startswith(LEGACY_CONTEXTS)]}
            for bucket in heads]


def owner_capture(receipts, runner, opening, artifact_id, event, owner_app):
    opened = receipts.opening(opening)
    comment = owner_original(receipts, opened, event, runner.owner, owner_app)
    receipts.writer_account()
    current, activity, evidence, _ = receipts.collect(opened)
    require(any(row["id"] == comment["id"] and same_owner_copy(row, comment) for row in evidence["comments"]),
            "original owner command changed or is unavailable")

    purpose = {}
    try:
        head = run_gate({"pull": current, "created_at": comment["created_at"], "activity": activity},
                        "creation-head")
    except EvidenceUnavailable:
        head = None
        if comment["body"] != "/hold":
            purpose["supersession_only"] = True
    fold = receipts.fold(opened, receipts.evidence_for_pull(opened, evidence))
    return {
        "version": 1, "source": runner.source(), "opening_artifact_id": artifact_id,
        "event": event, "head_at_creation": head, **purpose,
        "observed_tip": current["head"]["sha"], "observed_activity": activity, "observed_receipts": fold,
        "receipt_bot_id": receipts.bot_id,
        "observed_legacy_heads": legacy_buckets(evidence["heads"]),
        "review_history_at_creation": None,
    }


def main():
    parser = argparse.ArgumentParser()
    commands = parser.add_subparsers(dest="mode", required=True)
    commands.add_parser("opening").add_argument("output", type=Path)
    commands.add_parser("created").add_argument("output", type=Path)
    for mode in ("review", "owner"):
        command = commands.add_parser(mode)
        command.add_argument("artifact_id")
        command.add_argument("archive", type=Path)
        command.add_argument("output", type=Path)
    args = parser.parse_args()
    env = os.environ
    try:
        if args.mode == "opening":
            write_opening(env, args.output)
            return 0
        runner = Runner.read(env)
        event = json.loads(read_bytes(Path(env["GITHUB_EVENT_PATH"]), OPENING_LIMIT))
        runner.check_event(event)

        mode = args.mode
        if mode == "created":
            body = event["comment"]["body"]
            mode = "review" if body.startswith("~~~mitos-review\n") else "owner"
        if mode == "owner":
            app = (env["LAND_OWNER_APP_SLUG"], decimal(env["LAND_OWNER_APP_ID"]))
            require(re.fullmatch(r"[a-z0-9-]+", app[0]), "invalid owner channel configuration")
        receipts = ReviewReceipts(runner.repository, runner.repository_id, decimal(env["LAND_RECEIPT_BOT_ID"]),
                                  lambda route: request("GET", route, env["GH_TOKEN"]))
        number = positive_id(event["issue"]["number"])
        ident = artifact_id(receipts, f"land-opening-{number}")
        if args.mode == "created":
            def read_zip(key, limit):
                return download_zip(receipts, key, limit, env["GH_TOKEN"])
        else:
            require(decimal(args.artifact_id) == ident, "opening artifact ID differs from listing")

            def read_zip(_key, limit):
                return read_bytes(args.archive, limit)
        opening, _, _ = opening_event(receipts, ident, number, runner.owner, read_zip)
        if mode == "review":
            def post_status(route, payload):
                return request("POST", route, env["RECORD_APP_TOKEN"], payload)

            if args.mode == "created":
                result = publication_capture(receipts, runner, opening, ident, event, post_status)
            else:
                result = receipts.record(opening, event, post_status)
        else:
            result = owner_capture(receipts, runner, opening, ident, event, app)
        save(args.output, result)
        return 0
    except (EvidenceUnavailable, OpeningRefused) as error:
        print(f"Land capture refused: {error}", file=sys.stderr)
    except (KeyError, TypeError, ValueError, OSError, subprocess.SubprocessError, zipfile.BadZipFile, RecursionError):
        print("Land capture refused: unavailable input or transport", file=sys.stderr)
    return 1


if __name__ == "__main__":
    sys.exit(main())
