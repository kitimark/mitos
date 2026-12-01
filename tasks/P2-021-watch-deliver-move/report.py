import json
import sys
from pathlib import Path


def main():
    edits = json.loads(Path(sys.argv[1]).read_text())
    expected = {edit["id"]: edit["witness"] for edit in edits}
    results = {}
    for log in sys.argv[2:]:
        for line in Path(log).read_text().splitlines():
            result = json.loads(line)
            case = result["id"]
            if case not in expected or result["witness"] != expected[case]:
                raise ValueError(f"unexpected result for {case}")
            results[case] = result
    missing = sorted(expected.keys() - results.keys())
    uncaught = sorted(case for case, row in results.items() if row["exit"] != 1 or row["caught"] is not True)
    print("edits", len(edits), "results", len(results), "missing", missing, "uncaught", uncaught)
    return int(bool(missing or uncaught))


if __name__ == "__main__":
    sys.exit(main())
