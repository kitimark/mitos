#!/usr/bin/env bash
set -euo pipefail
[[ ${GITHUB_REF:-} == refs/heads/main && ${GITHUB_RUN_ATTEMPT:-} == 1 &&
   -n ${RECORD_APP_TOKEN:-} ]] || exit 1
export GH_TOKEN="$RECORD_APP_TOKEN"
unset RECORD_APP_TOKEN
exec python3 -I - <<'PY'
import json
import os
import re
import subprocess
import sys


def require(ok, reason):
    if not ok:
        sys.exit("record write refused: " + reason)


def api(method, route, body=None):
    args = ["gh", "api", "--method", method, route]
    if body is not None:
        args.extend(["--input", "-"])
    result = subprocess.run(args, capture_output=True, timeout=60,
                            input=json.dumps(body).encode() if body is not None else None)
    require(result.returncode == 0, "GitHub request failed")
    return json.loads(result.stdout)


def positive(value):
    return type(value) is int and value > 0


def write():
    repo = os.environ["GITHUB_REPOSITORY"]
    require(re.fullmatch(r"[A-Za-z0-9-]+/[A-Za-z0-9_.-]+", repo), "repository")
    actor = r"[a-z0-9_.-]{1,64}"
    app = r"claude|chatgpt-codex-connector|cursor|antigravity-for-github"
    target = rf"https://github\.com/{re.escape(repo)}/pull/[1-9][0-9]*#issuecomment-[1-9][0-9]*"
    plan = json.loads(os.environ["RECORD_PLAN"])
    require(isinstance(plan, list) and 0 < len(plan) <= 128, "plan count")
    for row in plan:
        require(isinstance(row, dict) and set(row) == {"sha","context","state","description","target_url"}
                and all(isinstance(v, str) for v in row.values()), "plan fields")
        ctx = row["context"]
        desc = row["description"]
        require(re.fullmatch(r"[0-9a-f]{40}", row["sha"]) and re.fullmatch(target, row["target_url"])
                and 0 < len(desc) <= 140 and desc.isascii(), "status fields")
        data = json.loads(desc)
        require(isinstance(data, dict) and json.dumps(data, sort_keys=True, separators=(",", ":")) == desc,
                "description encoding")
        expected = "success"
        if re.fullmatch(rf"mitos/author/({app})", ctx):
            require(set(data) in ({"a"}, {"a","m"}) and re.fullmatch(actor, data["a"])
                    and ("m" not in data or re.fullmatch(r"[a-z0-9_.-]+", data["m"])), "author description")
            name = ctx.split("/")[-1]
            require((name == "claude" or data["a"] == name)
                    and (name == "chatgpt-codex-connector" or "m" in data), "author app")
        elif re.fullmatch(rf"mitos/verdict/claude/{actor}", ctx):
            require(set(data) == {"a","e","m","r"} and ctx.endswith("/" + data["a"])
                    and re.fullmatch(r"[a-z0-9_.-]+", data["m"])
                    and data["e"] in ("low","medium","high","xhigh","max")
                    and data["r"] in ("pass","fail","hold","wordingOnly"), "verdict description")
            expected = {"hold":"error","fail":"failure"}.get(data["r"], "success")
        else:
            require(ctx in ("mitos/word/land", "mitos/word/hold") and data == {}, "word context")
            expected = "error" if ctx.endswith("/hold") else "success"
        require(expected == row["state"], "display state")
    bot = api("GET", "users/mitos-pr-updater%5Bbot%5D")
    require(bot["login"] == "mitos-pr-updater[bot]" and bot["type"] == "Bot" and positive(bot["id"]),
            "witness account")
    for row in plan:
        sha = row["sha"]
        status_url = f"https://api.github.com/repos/{repo}/statuses/{sha}"
        payload = {k:v for k,v in row.items() if k != "sha"}
        seen, count, duplicate = set(), 0, False
        for page in range(1, 101):
            statuses = api("GET", f"repos/{repo}/commits/{sha}/statuses?per_page=100&page={page}")
            require(isinstance(statuses, list) and len(statuses) <= 100, "unread status page")
            for s in statuses:
                require(positive(s["id"]) and s["id"] not in seen and s["url"] == status_url
                        and isinstance(s["context"], str), "inconsistent status page")
                seen.add(s["id"])
                if s["context"].lower() == row["context"].lower():
                    count += 1
                    if (s["creator"]["id"] == bot["id"] and s["creator"]["login"] == bot["login"]
                            and s["target_url"] == row["target_url"]):
                        require(all(s[k] == v for k,v in payload.items()), "conflicting witness row")
                        duplicate = True
            if len(statuses) < 100:
                break
        else:
            sys.exit("record write refused: incomplete status listing")
        if duplicate:
            continue
        require(count < 900, "context full")
        result = api("POST", f"repos/{repo}/statuses/{sha}", payload)
        require(positive(result["id"]) and result["creator"]["login"] == bot["login"]
                and result["creator"]["id"] == bot["id"] and result["url"] == status_url
                and all(result[k] == v for k,v in payload.items()),
                "status response mismatch")


try:
    write()
except (KeyError, TypeError, ValueError, OSError, subprocess.SubprocessError):
    sys.exit("record write refused: unread input or API response")
PY
