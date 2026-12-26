"""Fetches the pinned files of JSONTestSuite and prints the corpus. README.md describes the pin and the columns.

Python's json is the independent reader: nothing here comes from Mitos.
"""
import hashlib
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import time

URL = "https://github.com/nst/JSONTestSuite"
COMMIT = "1ef36fa01286573e846ac449e8683f8833c5b26a"
PATH = "test_parsing"
# Git's hash of that folder at that commit: every name and every byte.
TREE = "b936f9acdd24b9f5fefe68b90b9beab2c681137a"
# The SHA-256 of what this script prints, so of what each file must give too.
CORPUS = "98cd2dc1178ff6e88bfff7361c497a82c65832ec5824f5b430f6f2748d14a9b5"
# Git ignores it. A later run with the same files here needs no network.
CLONE = pathlib.Path(__file__).resolve().parents[2] / ".lake" / "JSONTestSuite"

MAX_NAT, MAX_DEPTH = 2**53 - 1, 32


class Refused(ValueError):
    pass


def refuse(_):
    raise Refused


def natural(text):
    if text.startswith("-") or len(text) > 16 or int(text) > MAX_NAT:
        raise Refused
    return int(text)


def members(pairs):
    if len({name for name, _ in pairs}) != len(pairs):
        raise Refused
    return dict(pairs)


def escaped(c):
    short = {'"': '\\"', "\\": "\\\\", "\n": "\\n", "\r": "\\r", "\t": "\\t"}
    if c in short:
        return short[c]
    return f"\\u{ord(c):04x}" if ord(c) < 0x20 or 0x7F <= ord(c) < 0xA0 else c


def written(value, depth):
    if value is None:
        raise Refused
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value)
    if isinstance(value, str):
        return '"' + "".join(map(escaped, value)) + '"'
    if depth == 0:
        raise Refused
    if isinstance(value, list):
        return "[" + ",".join(written(x, depth - 1) for x in value) + "]"
    return "{" + ",".join(written(k, 1) + ":" + written(x, depth - 1) for k, x in value.items()) + "}"


def expected(data):
    try:
        value = json.loads(data.decode("utf-8"), object_pairs_hook=members, parse_int=natural,
                           parse_float=refuse, parse_constant=refuse)
        return (written(value, MAX_DEPTH) + "\n").encode("utf-8").hex()
    except (ValueError, RecursionError):  # bad UTF-8 and a lone surrogate are ValueErrors
        return "refused"


def packed(data):
    if len(data) > 10_000:
        for size in range(1, 9):
            count = len(data) // size
            if data.startswith(data[:size] * count):
                rest = data[size * count:].hex()
                return f"{data[:size].hex()}*{count}" + (f"+{rest}" if rest else "")
    return data.hex()


def git_hash(kind, data):
    return hashlib.sha1(b"%s %d\0" % (kind, len(data)) + data)


def tree(files):
    return git_hash(b"tree", b"".join(
        mode + b" " + name + b"\0" + git_hash(b"blob", data).digest() for name, mode, data in files)).hexdigest()


def read(clone):
    """The name, Git's mode and the bytes of each file, in Git's order."""
    paths = (clone / PATH).iterdir() if (clone / PATH).is_dir() else []
    return sorted((os.fsencode(p.name), b"100755" if os.access(p, os.X_OK) else b"100644", p.read_bytes())
                  for p in paths)


def fetch(clone):
    def git(*args):
        subprocess.run(["git", "-C", clone, *args], check=True, env={**os.environ, "GIT_TERMINAL_PROMPT": "0"})

    git("init", "-q")
    git("remote", "add", "origin", URL)
    git("sparse-checkout", "set", "--no-cone", f"/{PATH}/")
    for wait in (5, 10, None):
        try:
            git("fetch", "-q", "--depth", "1", "--no-tags", "--filter=blob:none", "origin", COMMIT)
            return git("checkout", "-q", COMMIT)
        except subprocess.CalledProcessError:
            if wait is None:
                sys.exit(f"corpus.py: cannot fetch {URL} at {COMMIT}")
            time.sleep(wait)


def pinned():
    """The files of the pin. A clone with other files is fetched again, and never used."""
    files = read(CLONE)
    if tree(files) == TREE:
        return files
    CLONE.parent.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=CLONE.parent) as tmp:
        new = pathlib.Path(tmp, "new")
        new.mkdir()
        fetch(new)
        files = read(new)
        if tree(files) != TREE:
            sys.exit(f"corpus.py: {PATH} of {URL} at {COMMIT} is the tree {tree(files)}, not {TREE}")
        if CLONE.exists():
            CLONE.rename(pathlib.Path(tmp, "old"))
        new.rename(CLONE)
    return files


corpus = b"".join(b"\t".join([name, packed(data).encode(), expected(data).encode()]) + b"\n"
                  for name, _, data in pinned())
if hashlib.sha256(corpus).hexdigest() != CORPUS:
    sys.exit(f"corpus.py: the corpus has the SHA-256 {hashlib.sha256(corpus).hexdigest()}, not {CORPUS}")
sys.stdout.buffer.write(corpus)
