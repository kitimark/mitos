import os
import re
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path

from land_github_api import LAB_REPO
from land_local_git import GitError, LocalGit, branch_ref, commit_id, git


@dataclass(frozen=True)
class PreparedReplay:
    repository_id: int
    pr: int
    ref: str
    head: str
    base: str
    candidate: str
    directory: Path


def _target(lab, pr):
    if lab.repo != LAB_REPO:
        raise GitError("expected the private Land lab")
    target = lab.pull(pr)
    if target.pr != pr or not re.fullmatch(r"land-lab/[A-Za-z0-9][A-Za-z0-9._-]*", target.ref):
        raise GitError("expected a synthetic lab source branch")
    commit_id(target.head)
    commit_id(target.base)
    return target, branch_ref(target.ref)


def _https_git(directory, operation, options, *refspecs):
    token = os.environ.get("GH_TOKEN")
    if not token:
        raise GitError("lab Git requires the workflow's scoped GH_TOKEN")
    with tempfile.TemporaryDirectory(prefix="land-gh-config-") as config:
        env = {
            "PATH": os.environ["PATH"], "LC_ALL": "C", "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_CONFIG_GLOBAL": os.devnull, "GIT_ALLOW_PROTOCOL": "https",
            "GIT_TERMINAL_PROMPT": "0", "GH_PROMPT_DISABLED": "1", "GH_HOST": "github.com",
            "GH_CONFIG_DIR": config, "GH_TOKEN": token,
        }
        command = [
            "git", "--no-replace-objects", "-C", str(directory),
            "-c", f"core.hooksPath={os.devnull}", "-c", "http.followRedirects=false",
            "-c", "credential.helper=", "-c", "credential.helper=!gh auth git-credential",
            operation, *options, f"https://github.com/{LAB_REPO}.git", *refspecs,
        ]
        try:
            result = subprocess.run(command, env=env, stdin=subprocess.DEVNULL, capture_output=True,
                                    text=True, encoding="utf-8", errors="replace", timeout=120)
        except subprocess.TimeoutExpired:
            raise GitError(f"lab Git {operation} timed out. Inspect the remote source") from None
    if result.returncode:
        raise GitError(f"lab Git {operation} did not confirm success. Inspect the remote source")
    return result.stdout


def prepare_replay(lab, pr, directory):
    target, ref = _target(lab, pr)
    mirror = Path(tempfile.mkdtemp(prefix="land-lab-", dir=directory)).resolve()
    git("init", "--bare", "--quiet", "--template=", mirror)
    local = LocalGit(mirror)
    _https_git(mirror, "fetch", ["--atomic", "--no-tags", "--no-recurse-submodules", "--no-auto-maintenance"],
               "refs/heads/main:refs/heads/main", f"{ref}:{ref}")
    if local.tip("main") != target.base or local.tip(target.ref) != target.head:
        raise GitError("fetched lab head or main differs from the pull request observation")
    candidate = local.rebase(target.head, target.base)
    git(local.git_dir, "update-ref", "--no-deref", "refs/land-lab/candidate", candidate, "0" * 40)
    return PreparedReplay(lab.id, pr, target.ref, target.head, target.base, candidate, mirror)


def publish_replay(lab, prepared):
    lab.installation()
    target, ref = _target(lab, prepared.pr)
    if (lab.id, target.ref, target.head, target.base) != (
            prepared.repository_id, prepared.ref, prepared.head, prepared.base):
        raise GitError("lab pull request changed after preparation")
    local = LocalGit(prepared.directory)
    if (local.tip("main") != target.base or local.tip(target.ref) != target.head
            or git(local.git_dir, "rev-parse", "--verify", "refs/land-lab/candidate^{commit}") != prepared.candidate):
        raise GitError("prepared lab mirror changed")
    if prepared.candidate == target.head:
        return False
    candidate = commit_id(prepared.candidate)
    output = _https_git(prepared.directory, "push",
                        ["--porcelain", "--no-follow-tags", "--recurse-submodules=no",
                         f"--force-with-lease={ref}:{target.head}"], f"{candidate}:{ref}")
    updates = [line.split("\t") for line in output.splitlines() if "\t" in line]
    if (len(updates) != 1 or len(updates[0]) != 3 or updates[0][0] not in (" ", "+")
            or updates[0][1] != f"{candidate}:{ref}"):
        raise GitError("Git did not confirm this run updated the exact lab source")
    return True
