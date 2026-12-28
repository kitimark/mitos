import os
import re
import subprocess
from pathlib import Path


class GitError(RuntimeError):
    pass


def git_process(args, objects=None, stdin=subprocess.DEVNULL):
    env = {"PATH": os.environ["PATH"], "LC_ALL": "C", "GIT_CONFIG_NOSYSTEM": "1",
           "GIT_CONFIG_GLOBAL": os.devnull, "GIT_ATTR_NOSYSTEM": "1", "GIT_ALLOW_PROTOCOL": "",
           "GIT_NO_LAZY_FETCH": "1", "GIT_TERMINAL_PROMPT": "0"}
    if objects is not None:
        env["GIT_OBJECT_DIRECTORY"] = str(objects)
    return subprocess.Popen(
        ["git", "--no-replace-objects", "-c", f"core.hooksPath={os.devnull}",
         "-c", "user.name=Land", "-c", "user.email=land@localhost", *args],
        env=env, stdin=stdin, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        text=True, encoding="utf-8", errors="replace",
    )


def finish(process, input_text=None):
    output, errors = process.communicate(input_text)
    if process.returncode:
        raise GitError(errors.strip() or "git operation refused")
    return output.strip()


def git(*args, objects=None, input_text=None):
    stdin = subprocess.PIPE if input_text is not None else subprocess.DEVNULL
    with git_process(args, objects, stdin) as process:
        return finish(process, input_text)


def valid_commit_id(value):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{40}", value) is not None and value != "0" * 40


def commit_id(value):
    if not valid_commit_id(value):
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

    def _direct_oid(self, name):
        fields = git(self.git_dir, "for-each-ref", "--format=%(refname):%(symref):%(objectname)", name).split(":")
        return commit_id(fields[2]) if len(fields) == 3 and fields[:2] == [name, ""] else None

    def tip(self, ref):
        name = branch_ref(ref)
        oid = self._direct_oid(name)
        if oid is None:
            raise GitError(f"expected a direct branch {name}")
        return oid
