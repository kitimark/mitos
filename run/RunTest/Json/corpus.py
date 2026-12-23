"""Prints corpus.tsv from a checkout of JSONTestSuite. README.md describes the columns.

Python's json is the independent reader: nothing here comes from Mitos.
"""
import json
import pathlib
import sys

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


for path in sorted(pathlib.Path(sys.argv[1], "test_parsing").glob("*.json")):
    data = path.read_bytes()
    print(path.name, packed(data), expected(data), sep="\t")
