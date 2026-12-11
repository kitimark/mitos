#!/usr/bin/env python3
import argparse
from dataclasses import dataclass
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import time


@dataclass(frozen=True)
class Suite:
    path: str
    digest: str


def inventory(root):
    suites = []
    for file in sorted((root / "gate").glob("*-test.sh"), key=lambda p: os.fsencode(p.name)):
        if file.name.startswith("."):
            continue
        if any(ch in file.name for ch in ("\t", "\n", "\r", "\x00")):
            raise ValueError(f"unsafe suite path: {file.name!r}")
        if file.is_symlink() or not file.is_file() or not os.access(file, os.X_OK):
            raise ValueError(f"not an executable regular suite: {file.name}")
        suites.append(Suite(file.relative_to(root).as_posix(), hashlib.sha256(file.read_bytes()).hexdigest()))
    if not suites:
        raise ValueError("the suite inventory is empty")
    entries = subprocess.check_output(["git", "-C", str(root), "ls-tree", "-z", "HEAD:gate"],
                                      stderr=subprocess.PIPE).split(b"\0")
    names = [os.fsdecode(entry.partition(b"\t")[2]) for entry in entries if entry]
    tracked = {"gate/" + name for name in names if not name.startswith(".") and name.endswith("-test.sh")}
    if {suite.path for suite in suites} != tracked:
        raise ValueError("suite inventory differs from Git HEAD")
    return tuple(suites)


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], stderr=subprocess.PIPE).decode().strip()


def identity(root):
    run_id = os.environ.get("GITHUB_RUN_ID", "")
    if not re.fullmatch(r"[1-9][0-9]*", run_id):
        raise ValueError("GITHUB_RUN_ID is not a positive decimal run id")
    commit, tree = git(root, "rev-parse", "HEAD"), git(root, "rev-parse", "HEAD^{tree}")
    if not all(re.fullmatch(r"[0-9a-f]{40}", value) for value in (commit, tree)):
        raise ValueError("the checkout has no supported commit/tree identity")
    return {"run": run_id, "commit": commit, "tree": tree}


def pristine(root, suites):
    for suite in suites:
        if git(root, "ls-tree", "HEAD", "--", suite.path).partition(" ")[0] != "100755":
            raise ValueError(f"suite is not executable in the checkout: {suite.path}")
        content = subprocess.check_output(["git", "-C", str(root), "show", f"HEAD:{suite.path}"], stderr=subprocess.PIPE)
        if hashlib.sha256(content).hexdigest() != suite.digest:
            raise ValueError(f"suite differs from the checkout: {suite.path}")


def shard(value):
    if not re.fullmatch(r"(?:0|[1-9][0-9]*)/[1-9][0-9]*", value):
        raise argparse.ArgumentTypeError("expected k/n, with 0 <= k < n")
    index, count = map(int, value.split("/"))
    if index >= count:
        raise argparse.ArgumentTypeError("expected k/n, with 0 <= k < n")
    return index, count


def selected(suites, index, count):
    return tuple(s for position, s in enumerate(suites) if position % count == index)


def is_case_line(line):
    return line.startswith((b"ok   ", b"FAIL ", b"ok ", b"not ok "))


def timed(line, seconds):
    """The console copy of a suite's output line: a case line gets the time since the previous case
    line (or the suite's start), which holds the work between them. The saved log keeps the line as
    written. Informational only."""
    if not is_case_line(line):
        return line
    return line.rstrip(b"\r\n") + f"  [{seconds * 1000:.0f} ms]\n".encode()


def run(root, division, output):
    source, suites = identity(root), inventory(root)
    pristine(root, suites)
    index, count = division
    if len(suites) < count:
        raise ValueError(f"shard {len(suites)} would be empty")
    temp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    if not output.resolve().is_relative_to(temp) or output.resolve() == temp:
        raise ValueError("output must be a fresh directory under RUNNER_TEMP")
    output.mkdir(parents=True, exist_ok=False)
    results = []
    for position, suite in enumerate(selected(suites, index, count)):
        if inventory(root) != suites:
            raise ValueError("suite inventory/content changed during execution")
        log = f"{position:03d}.log"
        print(f"== {suite.path}", flush=True)
        began = time.monotonic()
        with (output / log).open("wb") as saved:
            try:
                with subprocess.Popen([str(root / suite.path)], cwd=root,
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as process:
                    last = began
                    while line := process.stdout.readline():
                        saved.write(line)
                        now = time.monotonic()
                        sys.stdout.buffer.write(timed(line, now - last))
                        sys.stdout.buffer.flush()
                        if is_case_line(line):
                            last = now
                    status = process.wait()
            except OSError as error:
                saved.write(f"could not start: {error}\n".encode())
                status = 127
        print(f"gate-tests: {suite.path} took {(time.monotonic() - began) * 1000:.0f} ms (informational)", flush=True)
        results.append({"path": suite.path, "digest": suite.digest, "exit": status, "log": log})
    if inventory(root) != suites or identity(root) != source:
        raise ValueError("checkout/suite inventory/content changed during execution")
    lines = [
        "version=1",
        f"run={source['run']}",
        f"commit={source['commit']}",
        f"tree={source['tree']}",
        f"shard={index}/{count}",
        *[f"{row['path']}\t{row['digest']}\t{row['exit']}\t{row['log']}" for row in results],
    ]
    pending = output / "record.tmp"
    pending.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    pending.rename(output / "record.tsv")
    failures = [row["path"] for row in results if row["exit"] != 0]
    if failures:
        print("gate-tests: failed: " + ", ".join(failures), file=sys.stderr)
    return int(bool(failures))


def main():
    parser = argparse.ArgumentParser()
    commands = parser.add_subparsers(dest="command", required=True)
    execute = commands.add_parser("run")
    execute.add_argument("--shard", type=shard, required=True)
    execute.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2]
    try:
        return run(root, args.shard, args.out)
    except (ValueError, OSError, KeyError, subprocess.SubprocessError) as error:
        print(f"gate-tests: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
