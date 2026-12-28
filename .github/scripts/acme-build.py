"""Give PR eval a copy of main's matching sandbox build. A miss leaves a cold build.

Only main-cache builds this artifact. The ordinary lane still lints, runs the
sandbox, checks the output tree and requires the scorer's --no-build to pass.
"""
import hashlib
import io
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import tempfile
import time
import zipfile
import zlib

WORKSPACE = Path("examples/acme")
# Sandbox.builder sees the toolchain, core (including its pins), and the workspace.
# Compare the build policy and producer too. Lake still checks module traces.
INPUTS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "core", "examples/acme",
          "gate/MitosGate/Sandbox.lean", "gate/MitosGate/SandboxCli.lean",
          ".github/workflows/main-cache.yml", ".github/actions/setup/action.yml")


def producer(run, repo):
    return (run["path"] == ".github/workflows/main-cache.yml"
            and run["event"] in ("push", "workflow_dispatch")
            and run["head_branch"] == "main" and run["head_repository"]["full_name"] == repo
            and run["status"] == "completed" and run["conclusion"] == "success")


def matches(sha):
    def git(*args):
        return subprocess.run(["git", *args], timeout=5).returncode == 0

    return (re.fullmatch("[0-9a-f]{40}", sha) is not None
            and git("merge-base", "--is-ancestor", sha, "HEAD^1")
            and git("diff", "--quiet", sha, "HEAD", "--", *INPUTS))


def download(repo):
    def api(path):
        return subprocess.check_output(["gh", "api", f"repos/{repo}/actions/{path}"], timeout=15)

    runs = json.loads(api("workflows/main-cache.yml/runs?branch=main&status=success&per_page=10"))
    # Land also triggers a dispatch-only workflow_run. It never builds an artifact.
    for run in runs["workflow_runs"]:
        if not producer(run, repo) or not matches(run["head_sha"]):
            continue
        entries = json.loads(api(f"runs/{run['id']}/artifacts"))["artifacts"]
        for item in entries:
            if item["name"] == "acme-build" and not item["expired"]:
                data = api(f"artifacts/{item['id']}/zip")
                if item["digest"] != "sha256:" + hashlib.sha256(data).hexdigest():
                    raise ValueError("artifact digest differs")
                return data
        break
    return None


def install(workspace, data):
    # Stage on the same filesystem. Reject links, special files and aliases
    # before publishing anything. Never extract configuration or evidence.
    dest = workspace / ".lake"
    if workspace.resolve() != workspace.absolute() or os.path.lexists(dest):
        raise ValueError("workspace is linked or already has a build tree")
    with tempfile.TemporaryDirectory(dir=workspace) as tmp, zipfile.ZipFile(io.BytesIO(data)) as archive:
        build = Path(tmp) / "build"
        for entry in archive.infolist():
            name = entry.filename
            if entry.is_dir():
                continue
            if (not name.startswith(("lib/", "ir/")) or "\\" in name
                    or any(part in ("", ".", "..") for part in name.split("/"))
                    or stat.S_IFMT(entry.external_attr >> 16) not in (0, stat.S_IFREG)):
                raise ValueError("unexpected sandbox build entry")
            path = build / name
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as out:
                out.write(archive.read(entry))
        if not (build / "lib/lean").is_dir():
            raise ValueError("no Lean build")
        Path(tmp).rename(dest)


def main():
    start = time.monotonic()
    try:
        data = download(os.environ["GITHUB_REPOSITORY"])
        if data is None:
            result = "cold (no matching main build)"
        else:
            install(WORKSPACE, data)
            result = f"restored {len(data)} bytes from main"
    except (OSError, subprocess.SubprocessError, ValueError, KeyError, TypeError,
            RuntimeError, zipfile.BadZipFile, zlib.error) as error:
        result = f"cold ({type(error).__name__})"
    print(f"acme: {result} in {time.monotonic() - start:.2f} s")


if __name__ == "__main__":
    main()
