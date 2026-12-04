import json
import os
import re
import subprocess
from dataclasses import dataclass

from land_local_git import valid_commit_id
from land_worker import positive_id


LAB_REPO = "kitimark/mitos-land-lab-20261204-01"
OWNER_ID = 31288625
MITOS_ID = 1448527965
CANARY = "land-denied"


class Refused(RuntimeError):
    pass


def request(method, endpoint, body=None):
    args = ["gh", "api", "--hostname", "github.com", "--include", "--method", method,
            "-H", "Accept: application/vnd.github+json", "-H", "X-GitHub-Api-Version: 2026-03-10", endpoint]
    if body is not None:
        args.extend(["--input", "-"])
    env = dict(os.environ)
    env.pop("GH_DEBUG", None)
    try:
        p = subprocess.run(args, input=json.dumps(body) if body is not None else "", env=env,
                           text=True, capture_output=True, timeout=60)
    except (OSError, subprocess.TimeoutExpired) as error:
        raise Refused(f"{method} {endpoint}: transport outcome unknown") from error
    header, separator, content = p.stdout.partition("\n\n")
    status = re.fullmatch(r"HTTP/[\d.]+ (\d{3})(?: .*)?", header.split("\n")[0])
    if not separator or not status:
        raise Refused(f"{method} {endpoint}: unreadable HTTP response")
    code = int(status[1])
    if p.returncode and code < 400:
        raise Refused(f"{method} {endpoint}: incomplete HTTP response")
    try:
        return code, json.loads(content) if content.strip() else None
    except ValueError as error:
        raise Refused(f"{method} {endpoint}: unreadable response body") from error


@dataclass(frozen=True)
class PullTarget:
    pr: int
    ref: str
    head: str
    base: str


@dataclass(frozen=True)
class Lab:
    id: int
    repo = LAB_REPO
    owner_id = OWNER_ID

    @classmethod
    def open(cls, expected_id):
        if not positive_id(expected_id) or expected_id == MITOS_ID:
            raise Refused("expected the numeric ID of the disposable lab")
        lab = cls(expected_id)
        lab.identify()
        return lab

    def identify(self):
        r = self.get("")
        owner = r["owner"]
        if (r["id"] != self.id or r["full_name"] != LAB_REPO or r["private"] is not True
                or r["visibility"] != "private" or r["default_branch"] != "main"
                or r["fork"] is not False or r["archived"] is not False
                or (owner["id"], owner["type"], owner["login"]) != (OWNER_ID, "User", LAB_REPO.split("/")[0])):
            raise Refused("the private personal lab identity or default branch changed")

    def get(self, path):
        status, data = request("GET", f"repos/{LAB_REPO}" + (f"/{path}" if path else ""))
        if status != 200:
            raise Refused(f"GitHub lab read failed ({status}): {path}")
        return data

    def installation(self):
        status, data = request("GET", "installation/repositories?per_page=2")
        if (status != 200 or data["total_count"] != 1 or len(data["repositories"]) != 1
                or data["repositories"][0]["id"] != self.id
                or data["repositories"][0]["full_name"] != LAB_REPO):
            raise Refused("a GitHub App installation token restricted to this lab is required")

    def tip(self, branch):
        data = self.get(f"git/ref/heads/{branch}")
        obj = data["object"]
        if data["ref"] != f"refs/heads/{branch}" or obj["type"] != "commit" or not valid_commit_id(obj["sha"]):
            raise Refused("invalid lab branch tip")
        return obj["sha"]

    def pull(self, pr, target="main"):
        if not positive_id(pr) or target not in ("main", CANARY):
            raise Refused("invalid lab pull or target")
        self.identify()
        p = self.get(f"pulls/{pr}")
        head, base = p["head"], p["base"]
        if (p["number"] != pr or p["state"] != "open" or p["draft"] is not False
                or p["merged"] is not False or p.get("stack") is not None or base["ref"] != target
                or any(x["repo"]["id"] != self.id or x["repo"]["full_name"] != LAB_REPO for x in (head, base))
                or not isinstance(head["ref"], str)
                or not re.fullmatch(r"land-lab/[a-z0-9][a-z0-9-]{0,63}", head["ref"])):
            raise Refused("expected an open, non-draft synthetic PR in the lab")
        stacks = self.get("stacks?per_page=100")
        if not isinstance(stacks, list) or len(stacks) >= 100:
            raise Refused("incomplete lab stack inventory")
        for stack in stacks:
            members = stack["pull_requests"]
            if not isinstance(members, list) or not members or any(not positive_id(m["number"]) for m in members):
                raise Refused("incomplete lab stack membership")
            if any(m["number"] == pr for m in members):
                raise Refused("lab probes require an unstacked PR")
        if not valid_commit_id(base["sha"]) or self.tip(head["ref"]) != head["sha"]:
            raise Refused("unreadable base or changed lab source")
        return PullTarget(pr, head["ref"], head["sha"], self.tip(target))
