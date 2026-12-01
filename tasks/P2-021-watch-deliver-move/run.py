import json
import os
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


DECLARATION = re.compile(r"^(?:(?:private |protected )?(?:def|theorem|abbrev|instance|structure|inductive)\b|namespace\b|end\b|/-!)", re.M)


def fixture_copy(source, edit):
    start = source.index(edit["decl"])
    if source.count(edit["decl"]) != 1:
        raise ValueError(f"ambiguous declaration: {edit['decl']}")
    following = DECLARATION.search(source, start + len(edit["decl"]))
    stop = following.start() if following else len(source)
    definition = source[start:stop]
    if definition.count(edit["old"]) != 1:
        raise ValueError(f"expected one replacement in {edit['decl']}")
    source = source[:start] + definition.replace(edit["old"], edit["new"]) + source[stop:]

    prefix, fixtures = source.split("namespace Fixture\n")
    parts = [prefix, "namespace Fixture\n"]
    bounds = [m.start() for m in DECLARATION.finditer(fixtures)] + [len(fixtures)]
    parts.append(fixtures[:bounds[0]])
    witness = edit["witness"]
    for left, right in zip(bounds, bounds[1:]):
        block = fixtures[left:right]
        if not block.startswith("theorem ") or re.match(rf"theorem {re.escape(witness)}\b", block):
            parts.append(block)
    source = "".join(parts)
    match = re.search(rf"^theorem {re.escape(witness)}\b", source, re.M)
    if match is None:
        raise ValueError(f"fixture {witness} is missing")
    following = DECLARATION.search(source, match.end())
    stop = following.start() if following else len(source)
    statement, proof = source[match.end():stop].strip().rsplit(":= by", 1)
    if proof.strip() != "decide +kernel" or not statement.startswith(":"):
        raise ValueError(f"fixture {witness} needs a closed decide +kernel proof")
    first = source.count("\n", 0, match.start()) + 1
    end = source.count("\n", 0, stop) + 1
    difference = f"theorem differenceInFixture : ¬ ({statement[1:].strip()}) := by decide +kernel\n"
    source = source[:stop] + difference + "#print axioms differenceInFixture\n\n" + source[stop:]
    return source, (first, end)


def check(edit, root, scratch):
    source, (first, end) = fixture_copy((root / edit["file"]).read_text(), edit)
    path = scratch / "Case.lean"
    path.write_text(source)
    result = subprocess.run(
        ["flock", os.environ["LOCK"], "timeout", "900", "lake", "env", "lean", str(path)],
        cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False,
    )
    errors = re.finditer(r"Case\.lean:(\d+):\d+: error: ([^\n]*)", result.stdout)
    fixture_failed = any(first <= int(error[1]) < end for error in errors)
    proof = re.search(
        r"'MitosGate\.Watch\.Fixture\.differenceInFixture' (?:does not depend on any axioms"
        r"|depends on axioms: \[([^\]]*)\])", result.stdout,
    )
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    proved_false = proof is not None and (
        proof[1] is None or all(name.strip() in allowed for name in proof[1].split(","))
    )
    caught = result.returncode == 1 and fixture_failed and proved_false
    if not caught:
        print(result.stdout, file=sys.stderr)
    return {"id": edit["id"], "witness": edit["witness"], "exit": result.returncode, "caught": caught}


def main():
    edits = json.loads(Path(sys.argv[1]).read_text())
    root = Path(os.environ["WT"]).resolve()
    only = set(filter(None, os.environ.get("ONLY", "").split(",")))
    if only - {edit["id"] for edit in edits}:
        raise ValueError("unknown case in ONLY")
    cases = [edit for edit in edits if not only or edit["id"] in only]
    if not cases:
        raise ValueError("empty selection")
    with TemporaryDirectory(dir=os.environ["WORK"]) as directory:
        results = []
        for edit in cases:
            result = check(edit, root, Path(directory))
            print(json.dumps(result), flush=True)
            results.append(result)
    return int(not all(result["caught"] for result in results))


if __name__ == "__main__":
    sys.exit(main())
