import argparse
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from land_github_api import LAB_REPO
from land_local_git import GitError, LocalGit, branch_ref, commit_id, git


def literal_blobs(*values):
    return {hashlib.sha1(f"blob {len(value)}\0".encode() + value).hexdigest() for value in values}


PROBE = "lab-no-check/probe.txt"
TEXT = literal_blobs(b"ONE\n", b"TWO\n")
DATA = {"sample.txt": literal_blobs(b"PASS\n", b"FAIL\n"), "fixture.txt": TEXT, "advance.txt": TEXT, PROBE: TEXT}


def fixture_tree(git_dir, revision):
    listing = git(git_dir, "ls-tree", "-rtz", "--full-tree", revision)
    if not listing.endswith("\0"):
        raise GitError("incomplete fixture tree")
    fixed, data = {}, {}
    probe_dir = False
    for entry in listing[:-1].split("\0"):
        meta, path = entry.split("\t", 1)
        mode, kind, oid = meta.split()
        commit_id(oid)
        if not path.isascii() or not path.isprintable() or path in fixed or path in data:
            raise GitError("invalid fixture path")
        if path == "lab-no-check":
            if (mode, kind) != ("040000", "tree") or probe_dir:
                raise GitError("invalid missing-check directory")
            probe_dir = True
        elif path in DATA:
            if (mode, kind) != ("100644", "blob") or oid not in DATA[path]:
                raise GitError("expected a regular file containing the documented fixture data")
            data[path] = oid
        else:
            if (mode, kind) not in (("100644", "blob"), ("040000", "tree")) or path.startswith("lab-no-check/"):
                raise GitError("unexpected entry in the synthetic lab tree")
            fixed[path] = meta
    if "sample.txt" not in data or probe_dir != (PROBE in data):
        raise GitError("incomplete fixture data")
    return fixed, data


def verify_fixture(git_dir, base, head, *, missing=False, on_base=False):
    for revision in (base, head):
        if git(git_dir, "cat-file", "-t", commit_id(revision)) != "commit":
            raise GitError("fixture endpoints must be exact commit objects")
    if git(git_dir, "rev-parse", "--is-shallow-repository") != "false":
        raise GitError("fixture history is shallow")
    git(git_dir, "fsck", "--strict", "--no-reflogs", "--no-dangling", base, head)
    fork = commit_id(git(git_dir, "merge-base", "--all", base, head))
    if on_base and fork != base:
        raise GitError("fixture does not descend from the exact base")
    fixed, _ = fixture_tree(git_dir, base)
    original, initial = fixture_tree(git_dir, fork)
    prior = initial
    if original != fixed:
        raise GitError("fixture fork predates trusted code changes")
    chain = git(git_dir, "rev-list", "--reverse", "--parents", f"{fork}..{head}").splitlines()
    parent = fork
    for row in chain:
        commit, *parents = row.split()
        if parents != [parent]:
            raise GitError("expected a linear fixture history")
        files, data = fixture_tree(git_dir, commit_id(commit))
        changed = {path for path in data if data[path] != prior.get(path)}
        allowed = {PROBE} if missing else DATA.keys()
        if files != fixed or not prior.keys() <= data.keys() or not changed or not changed <= allowed:
            raise GitError("fixture commit changes more than approved synthetic data")
        prior, parent = data, commit
    if not chain or parent != head or (missing and prior.get(PROBE) == initial.get(PROBE)):
        raise GitError("incomplete fixture commit range")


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
            "-c", f"core.hooksPath={os.devnull}", "-c", "http.followRedirects=false", "-c", "fetch.fsckObjects=true",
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


def fetch_objects(directory, *refspecs):
    mirror = Path(tempfile.mkdtemp(prefix="land-lab-", dir=directory)).resolve()
    git("init", "--bare", "--quiet", "--template=", mirror)
    _https_git(mirror, "fetch", ["--atomic", "--no-tags", "--no-recurse-submodules", "--no-auto-maintenance"],
               *refspecs)
    return LocalGit(mirror)


def check_remote_fixture(lab, pull, case, *, on_base):
    if lab.repo != LAB_REPO:
        raise GitError("expected the private Land lab")
    with tempfile.TemporaryDirectory() as directory:
        local = fetch_objects(directory, commit_id(pull.base), commit_id(pull.head))
        verify_fixture(local.git_dir, pull.base, pull.head, missing=case == "missing", on_base=on_base)


def prepare_replay(lab, pr, directory):
    target, ref = _target(lab, pr)
    local = fetch_objects(directory, "refs/heads/main:refs/heads/main", f"{ref}:{ref}")
    if local.tip("main") != target.base or local.tip(target.ref) != target.head:
        raise GitError("fetched lab head or main differs from the pull request observation")
    verify_fixture(local.git_dir, target.base, target.head)
    candidate = local.rebase(target.head, target.base)
    verify_fixture(local.git_dir, target.base, candidate, on_base=True)
    git(local.git_dir, "update-ref", "--no-deref", "refs/land-lab/candidate", candidate, "0" * 40)
    return PreparedReplay(lab.id, pr, target.ref, target.head, target.base, candidate, local.path)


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


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Check an unpublished synthetic fixture in local Git before pushing it.")
    parser.add_argument("git_directory", type=Path)
    parser.add_argument("base")
    parser.add_argument("head")
    parser.add_argument("--missing", action="store_true")
    args = parser.parse_args()
    try:
        verify_fixture(f"--git-dir={args.git_directory.resolve()}", args.base, args.head, missing=args.missing)
    except (GitError, ValueError, OSError) as error:
        parser.exit(1, f"Fixture refused: {error}\n")
    print(f"Verified fixture {args.head} against {args.base}")
