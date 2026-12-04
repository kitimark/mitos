import os
import re
import subprocess
import tempfile
from pathlib import Path


class GitError(RuntimeError):
    pass


def git(*args, objects=None):
    env = {"PATH": os.environ["PATH"], "LC_ALL": "C", "GIT_CONFIG_NOSYSTEM": "1",
           "GIT_CONFIG_GLOBAL": os.devnull, "GIT_ATTR_NOSYSTEM": "1", "GIT_ALLOW_PROTOCOL": "",
           "GIT_NO_LAZY_FETCH": "1", "GIT_TERMINAL_PROMPT": "0"}
    if objects is not None:
        env["GIT_OBJECT_DIRECTORY"] = str(objects)
    result = subprocess.run(
        ["git", "--no-replace-objects", "-c", f"core.hooksPath={os.devnull}",
         "-c", "user.name=Land", "-c", "user.email=land@localhost", *args],
        env=env, stdin=subprocess.DEVNULL, capture_output=True,
    )
    if result.returncode:
        raise GitError(result.stderr.decode(errors="replace").strip() or "git operation refused")
    return result.stdout.decode(errors="replace").strip()


def commit_id(value):
    if not re.fullmatch("[0-9a-f]{40}", value) or value == "0" * 40:
        raise GitError("expected a full nonzero commit SHA")
    return value


def branch_ref(name):
    if name.startswith("-"):
        raise GitError("expected a source branch name")
    ref = f"refs/heads/{name}"
    git("check-ref-format", ref)
    return ref


class LocalGit:
    def __init__(self, path):
        self.path = Path(path).resolve()
        self.git_dir = f"--git-dir={self.path}"
        if git(self.git_dir, "rev-parse", "--is-bare-repository") != "true":
            raise GitError("expected a local bare repository")

    def tip(self, ref):
        return commit_id(git(self.git_dir, "show-ref", "--hash", "--verify", branch_ref(ref)))

    def rebase(self, head, base):
        commit_id(head)
        commit_id(base)
        with tempfile.TemporaryDirectory(prefix="land-replay-") as work:
            git("init", "--quiet", "--template=", work)

            def replay(*args):
                return git("-C", work, *args, objects=self.path / "objects")

            fork = commit_id(replay("merge-base", "--all", base, head))
            commits = replay("log", "--format=%T %P", "--reverse", f"{fork}..{head}").splitlines()
            tree = replay("rev-parse", f"{fork}^{{tree}}")
            if not commits:
                raise GitError("no commits to replay")
            for commit in commits:
                fields = commit.split()
                if len(fields) != 2 or fields[0] == tree:
                    raise GitError("expected nonempty, linear commits")
                tree = fields[0]
            if fork == base:
                return head
            replay("checkout", "--quiet", "--detach", head)
            replay("rebase", "--reapply-cherry-picks", "--empty=stop", "--onto", base, fork)
            return commit_id(replay("rev-parse", "HEAD"))

    def publish(self, ref, before, candidate):
        if ref.casefold() == "main":
            raise GitError("main is read-only")
        git(self.git_dir, "update-ref", "--no-deref", branch_ref(ref),
            commit_id(candidate), commit_id(before))
