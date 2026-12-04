import os
import re
import subprocess
import tempfile
from contextlib import contextmanager
from pathlib import Path


class GitError(RuntimeError):
    pass


class MissingCandidate(GitError):
    pass


class ReplayConflict(GitError):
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


def replay_ref(slot):
    if not isinstance(slot, str) or not re.fullmatch("[0-9a-f]{32}", slot):
        raise GitError("invalid replay slot")
    return f"refs/land/replay/{slot}"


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

    def pin(self, slot, candidate):
        name = replay_ref(slot)
        commit_id(candidate)
        kind = git(self.git_dir, "cat-file", "--batch-check=%(objecttype)", input_text=f"{candidate}\n")
        if kind == f"{candidate} missing":
            raise MissingCandidate("recorded replay object is missing")
        if kind != "commit":
            raise GitError("expected a replay commit")
        if self._direct_oid(name) == candidate:
            return
        with self._prepared(f"create {name} {candidate}\n"):
            with git_process((self.git_dir, "show-ref", "--exists", name)) as probe:
                _, errors = probe.communicate()
                if probe.returncode != 2:
                    raise GitError(errors.strip() or "replay pin slot is occupied")

    def release(self, slot, candidate):
        name = replay_ref(slot)
        commit_id(candidate)
        if self._direct_oid(name) != candidate:
            return
        with self._prepared(f"delete {name} {candidate}\n"):
            if self._direct_oid(name) != candidate:
                raise GitError("prepared replay pin differs from lease")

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
            try:
                replay("rebase", "--reapply-cherry-picks", "--empty=stop", "--onto", base, fork)
            except GitError as error:
                if replay("ls-files", "--unmerged"):
                    raise ReplayConflict("unmerged entries during replay") from error
                raise
            return commit_id(replay("rev-parse", "HEAD"))

    @contextmanager
    def _prepared(self, request):
        args = (self.git_dir, "update-ref", "--no-deref", "--stdin")
        with git_process(args, stdin=subprocess.PIPE) as update:
            for commands, ack in (("start\n", "start: ok\n"), (request + "prepare\n", "prepare: ok\n")):
                try:
                    update.stdin.write(commands)
                    update.stdin.flush()
                except BrokenPipeError:
                    finish(update)
                    raise GitError("ref transaction stopped")
                if update.stdout.readline() != ack:
                    finish(update)
                    raise GitError("ref transaction did not acknowledge command")
            try:
                yield
            except BaseException:
                finish(update, "abort\n")
                raise
            finish(update, "commit\n")

    def publish(self, ref, before, candidate, base):
        if ref.casefold() == "main":
            raise GitError("main is read-only")
        source = branch_ref(ref)
        request = (f"verify refs/heads/main {commit_id(base)}\n"
                   f"update {source} {commit_id(candidate)} {commit_id(before)}\n")
        with self._prepared(request):
            if self.tip("main") != base or self.tip(ref) != before:
                raise GitError("prepared branch differs from lease")
