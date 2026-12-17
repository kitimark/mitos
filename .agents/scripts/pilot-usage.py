"""Sum normalized JSONL for a single pilot attempt, without storing the journal."""

import json
import sys


def summarize(lines):
    totals = {"output_tokens": 0, "cache_read_tokens": 0}
    calls = 0
    for number, line in enumerate(lines, 1):
        if not line.strip():
            continue
        row = json.loads(line)
        if not isinstance(row, dict) or row.keys() != totals.keys():
            raise ValueError(f"line {number}: expected output_tokens and cache_read_tokens")
        for key, value in row.items():
            if value is None:
                totals[key] = None
            elif type(value) is not int or value < 0:
                raise ValueError(f"line {number}: {key} must be a nonnegative integer or null")
            elif totals[key] is not None:
                totals[key] += value
        calls += 1
    if calls == 0:
        raise ValueError("no calls supplied")
    combined = None if None in totals.values() else sum(totals.values())
    return {"calls": calls, **totals, "tokens": combined}


if __name__ == "__main__":
    try:
        print(json.dumps(summarize(sys.stdin)))
    except ValueError as error:
        sys.exit(f"pilot-usage: {error}")
