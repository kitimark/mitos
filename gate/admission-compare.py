import argparse
import json
from pathlib import Path
import re
import sys


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate object key")
        result[key] = value
    return result


def has_fields(value, fields):
    return isinstance(value, dict) and value.keys() == fields


def is_id(value):
    return type(value) is int and value > 0


def is_sha(value):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value) is not None


def read_cases(path):
    with path.open(encoding="utf-8") as source:
        cases = json.load(source, object_pairs_hook=unique_object)
    if not isinstance(cases, dict) or not cases:
        raise ValueError("expected a nonempty object of cases")
    for name, row in cases.items():
        if not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", name):
            raise ValueError("invalid case name")
        if not has_fields(row, {"pr", "head", "decision", "binding"}):
            raise ValueError(f"{name}: expected pr, head, decision and binding")
        if not is_id(row["pr"]) or not is_sha(row["head"]):
            raise ValueError(f"{name}: invalid PR coordinates")
        decision = row["decision"]
        if not isinstance(decision, str) or not re.fullmatch(r"[a-z][A-Za-z0-9]*", decision):
            raise ValueError(f"{name}: invalid decision")
        binding = row["binding"]
        if binding is not None and not (
            has_fields(binding, {"ownerComment", "head", "reviewId"})
            and is_id(binding["ownerComment"])
            and is_sha(binding["head"])
            and is_id(binding["reviewId"])
        ):
            raise ValueError(f"{name}: invalid binding coordinates")
    return cases


def compare(expected, observed):
    for name in sorted(expected.keys() - observed.keys()):
        yield f"{name}: missing"
    for name in sorted(observed.keys() - expected.keys()):
        yield f"{name}: unexpected"
    for name in sorted(expected.keys() & observed.keys()):
        fields = sorted(key for key, value in expected[name].items() if observed[name][key] != value)
        if fields:
            yield f"{name}: differs in {', '.join(fields)}"


def main():
    parser = argparse.ArgumentParser(description="Compare offline workflow and hook admission decisions.")
    parser.add_argument("expected", type=Path)
    parser.add_argument("workflow", type=Path)
    parser.add_argument("hook", type=Path)
    args = parser.parse_args()
    cases = {}
    for role, path in vars(args).items():
        try:
            cases[role] = read_cases(path)
        except (ValueError, OSError, RecursionError) as error:
            print(f"{role}: {error}", file=sys.stderr)
            return 2

    differences = [f"{role}: {difference}"
                   for role in ("workflow", "hook")
                   for difference in compare(cases["expected"], cases[role])]
    if differences:
        print("\n".join(differences), file=sys.stderr)
        return 1
    print(f"Workflow and hook match all {len(cases['expected'])} expected decisions.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
