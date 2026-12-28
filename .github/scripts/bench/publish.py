"""Pack on the worker. Publish only from the trusted main checkout on a fresh runner."""
import hashlib
import io
import json
import os
from pathlib import Path
import re
import resource
import stat
import subprocess
import sys
import tempfile
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from dispatch import recheck

REPO = "kitimark/mitos"
LIMIT = 16 * 1024
NAME = "bench-sample"
MARKER = "<!-- mitos-bench:sample:"


def require(ok):
    if not ok:
        raise ValueError("invalid benchmark evidence or response")


def compile_compare(lib):
    # No Lake dependencies, credentials, downloaded code or shared build directory.
    env = {k: os.environ[k] for k in ("PATH", "HOME", "ELAN_HOME") if k in os.environ}
    env["LEAN_PATH"] = lib
    (Path(lib) / "Bench").mkdir()
    subprocess.run(["lean", "-R", "tools", "-o", lib + "/Bench/Compare.olean",
                    "tools/Bench/Compare.lean"], env=env, capture_output=True, timeout=60, check=True)
    return env


def lean(mode, request, path):
    with tempfile.TemporaryDirectory() as lib:
        env = compile_compare(lib)
        args = [str(request[k]) for k in ("pr", "comment", "run", "base", "head")]
        return subprocess.run(["lean", "-DwarningAsError=true", "--run", "tools/Bench/Publish.lean",
                               mode, *args, str(path)], env=env, capture_output=True, timeout=60, check=True).stdout


def pack():
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    tmp = Path(os.environ["RUNNER_TEMP"])
    require(os.environ["GITHUB_RUN_ATTEMPT"] == "1")
    request = dict(pr=event["issue"]["number"], comment=event["comment"]["id"],
                   run=int(os.environ["GITHUB_RUN_ID"]), base=os.environ["BENCH_BASE"],
                   head=os.environ["BENCH_HEAD_SHA"])
    raw = lean("pack", request, tmp / "compare/comparison.json")
    require(0 < len(raw) <= LIMIT)
    with (tmp / "bench.json").open("xb") as out:
        out.write(raw)


def api(path, method="GET", body=None, pages=False, archive=False):
    cmd = ["gh", "api", "--hostname", "github.com", "--method", method, "-H",
           "Cache-Control: no-cache", f"repos/{REPO}/{path}"]
    if archive:
        # Limit the actual download even if the declared size is wrong.
        with tempfile.TemporaryFile() as out:
            subprocess.run(cmd, timeout=60, check=True, stdout=out, stderr=subprocess.PIPE,
                           preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_FSIZE, (LIMIT, LIMIT)))
            out.seek(0)
            return out.read(LIMIT + 1)
    if pages:
        # One complete JSON value per page, also on gh versions without --slurp.
        cmd += ["--paginate", "--jq", "@json"]
    data = None
    if body is not None:
        cmd += ["--input", "-"]
        data = json.dumps({"body": body}).encode()
    response = subprocess.run(cmd, input=data, capture_output=True, timeout=60, check=True)
    if pages:
        rows = [json.loads(line) for line in response.stdout.splitlines()]
        require(rows and all(isinstance(page, list) for page in rows))
        return rows
    return json.loads(response.stdout)


def download(run):
    digest = os.environ["BENCH_DIGEST"]
    require(re.fullmatch("[0-9a-f]{64}", digest))
    result = api(f"actions/runs/{run}/artifacts?name={NAME}")
    [item] = result["artifacts"]
    require(result["total_count"] == 1 and item["name"] == NAME and not item["expired"]
            and item["workflow_run"]["id"] == run and 0 < item["size_in_bytes"] <= LIMIT
            and type(item["id"]) is int and item["id"] > 0)
    data = api(f"actions/artifacts/{item['id']}/zip", archive=True)
    require(len(data) <= LIMIT and hashlib.sha256(data).hexdigest() == digest)
    # Never extract paths. Read exactly one bounded regular file into memory.
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        [entry] = archive.infolist()
        require(entry.orig_filename == "bench.json" and 0 < entry.file_size <= LIMIT
                and stat.S_IFMT(entry.external_attr >> 16) in (0, stat.S_IFREG)
                and entry.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED))
        raw = archive.read(entry)
        require(len(raw) == entry.file_size)
        return raw


def summary(request):
    if os.environ["BENCH_RESULT"] != "success":
        return "Measurement failed or did not finish.", False
    try:
        print("Checking the benchmark artifact.", flush=True)
        raw = download(request["run"])
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "receipt"
            path.write_bytes(raw)
            print("Verifying the receipt in Lean.", flush=True)
            return lean("report", request, path).decode("utf8"), True
    except Exception:
        # Never include an error string, command output or artifact in a failure notice.
        return "No valid result was available.", False


def target(pr, rows):
    url = f"https://api.github.com/repos/{REPO}/issues/{pr}"
    found = []
    for page in rows:
        for row in page:
            user = row["user"]
            if not (user and user["id"] == 41898282 and user["login"] == "github-actions[bot]"
                    and user["type"] == "Bot" and row["body"].startswith(MARKER)):
                continue
            require(row["issue_url"] == url and type(row["id"]) is int and row["id"] > 0)
            marker = re.fullmatch(MARKER + r"([1-9][0-9]*) -->", row["body"].splitlines()[0])
            require(marker)
            found.append((int(marker[1]), row["id"]))
    require(len(found) <= 1)
    return found[0] if found else (0, None)


def publish():
    print("Checking the benchmark request.", flush=True)
    request = recheck()
    pr, comment, run = (request[k] for k in ("pr", "comment", "run"))
    text, ok = summary(request)
    path = f"issues/{pr}/comments"
    print("Looking up the benchmark comment.", flush=True)
    previous, edit = target(pr, api(path + "?per_page=100", pages=True))
    require(previous <= comment)
    if previous == comment:
        return True
    body = (f"{MARKER}{comment} -->\n**Sample benchmark** · Advisory only · "
            f"[Run {run}](https://github.com/{REPO}/actions/runs/{run})\n\n"
            f"Requested commits · Base `{request['base']}` · Head `{request['head']}`\n\n{text}\n\n---\n_Generated by Codex_")
    print("Rechecking before publication.", flush=True)
    require(recheck() == request)
    print("Updating the benchmark comment." if edit else "Creating the benchmark comment.", flush=True)
    if edit:
        result = api(f"issues/comments/{edit}", "PATCH", body)
        require(result["id"] == edit)
    else:
        result = api(path, "POST", body)
    require(result["body"] == body)
    return ok


if __name__ == "__main__":
    try:
        if sys.argv[1:] == ["pack"]:
            pack()
        elif sys.argv[1:] == ["publish"]:
            if not publish():
                sys.exit("Benchmark failed or had no valid result.")
        else:
            sys.exit(2)
    except Exception:
        sys.exit("Could not pack or publish this benchmark.")
