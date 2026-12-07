import pathlib
import subprocess
import sys
import tempfile

BIN = pathlib.Path(sys.argv[1]).resolve()
CHECK = pathlib.Path(sys.argv[2]).resolve()
ROOT = CHECK.parent.parent
CLEANUP = "Drop restored cheat and mutant logs"
RUN = "      run: rm -rf .lake/cheats .lake/mutants\n"
STEP = f"    - name: {CLEANUP}\n      if: always()\n      shell: bash\n{RUN}"
ACTION = ".github/actions/setup/action.yml"
PREDECESSOR = "Unpack the tree"

with tempfile.TemporaryDirectory(prefix="cache-logs-mutations-") as tmp:
    source = (ROOT / ACTION).read_text()
    assert source.count(STEP) == 1
    at = source.index(STEP)
    before, after = source[:at], source[at + len(STEP):]
    for mutation, replacement in [
        ("missing", ""),
        ("condition", STEP.replace("always()", "success()")),
        ("moved", "    - run: echo intervening\n      shell: bash\n\n" + STEP),
        ("duplicated", STEP + "\n" + STEP),
        ("no-run", STEP.replace(RUN, "")),
        ("retains-logs", STEP.replace("rm -rf .lake/cheats .lake/mutants", "true")),
        ("removes-build", STEP.replace("rm -rf .lake/cheats .lake/mutants", "rm -rf .lake core/.lake")),
    ]:
        assert replacement != STEP, mutation
        file = pathlib.Path(tmp) / f"setup-{mutation}.yml"
        file.write_text(before + replacement + after)
        parsed = subprocess.run([str(BIN), "workflow", "parse", str(file)],
                                capture_output=True, text=True, timeout=20)
        assert parsed.returncode == 0, (mutation, parsed)
        out = subprocess.run([str(CHECK), str(file), PREDECESSOR],
                             capture_output=True, text=True, timeout=30)
        assert out.returncode != 0, (mutation, out)
        assert "FAIL" in out.stderr, (mutation, out)
        print(f"ok cache-logs rejects setup/{mutation}")
