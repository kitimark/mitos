#!/usr/bin/env python3
# Each mutation of the lane-selection code (ci-lane.sh's select, project and prove, the patterns of
# ci-select.test.sh, CiSelect.lean, the readers of Git objects) must fail ci-select.test.sh. It runs in
# the rules job, which no lane projects: the mutants need the lane code of every area, eval/mutants
# and gate/ among them.
import concurrent.futures
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
LANES = ROOT / ".github/scripts/ci-lane.sh"
sys.dont_write_bytecode = True


class SelectionMutations(unittest.TestCase):
    def good(self, result):
        self.assertEqual(result.returncode, 0, result.stderr + result.stdout)

    def test_each_mutation_is_caught_by_the_selection_test(self):
        lane_rel, test_rel, table_rel = ".github/scripts/ci-lane.sh", ".github/scripts/ci-select.test.sh", "gate/MitosGate/Workflow/CiSelect.lean"
        base = Path(tempfile.mkdtemp(prefix="select-mutations-"))
        self.addCleanup(shutil.rmtree, base, ignore_errors=True)
        listed = subprocess.run(
            ["git", "-C", str(ROOT), "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", "gate", "gate-test", "tools", ".agents/scripts/pilot-usage.py", "run",
             "examples", "eval", ".github/scripts", ".github/actions", "core", ":!eval/cheats", ":!gate/vendor"],
            capture_output=True, check=True).stdout.split(b"\0")
        for name in filter(None, (item.decode() for item in listed)):
            if (ROOT / name).is_file():
                (base / name).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(ROOT / name, base / name)
        subprocess.run(["git", "init", "-q"], cwd=base, check=True)
        subprocess.run(["git", "add", "-A"], cwd=base, check=True)
        sources = {rel: (base / rel).read_text() for rel in (lane_rel, test_rel, table_rel, ".github/scripts/vendor-provenance.sh")}

        def run(mutate):
            root = Path(tempfile.mkdtemp(prefix="select-mutant-", dir=base.parent))
            try:
                shutil.rmtree(root)
                shutil.copytree(base, root, symlinks=True, copy_function=os.link)
                mutate(root)
                subprocess.run(["git", "add", "-A"], cwd=root, check=True, capture_output=True)
                return subprocess.run(["bash", str(root / test_rel)], capture_output=True, text=True, timeout=120)
            finally:
                shutil.rmtree(root, ignore_errors=True)

        self.good(run(lambda root: None))
        mutations = {}

        def write(root, rel, text):
            # A new file, never the shared inode: the copies of the base hold hard links.
            path = root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.unlink(missing_ok=True)
            path.write_text(text)

        def edit(name, rel, old, new):
            self.assertIn(old, sources[rel], name)
            mutations[name] = lambda root: write(root, rel, (root / rel).read_text().replace(old, new, 1))

        def append(name, rel, text):
            mutations[name] = lambda root: write(root, rel, (root / rel).read_text() + text)

        def create(name, rel, text):
            mutations[name] = lambda root: write(root, rel, text)

        def edit_line(name, rel, prefix, old, new):
            # The change stays inside the one line that starts with prefix.
            line = next(line for line in sources[rel].splitlines(keepends=True) if line.startswith(prefix))
            self.assertIn(old, line, name)
            edit(name, rel, line, line.replace(old, new, 1))

        for name, (old, new) in {
            "lane result unchecked": ('[ "$LANES" = success ] || { echo "::error::a lane ended', 'true || { echo "::error::a lane ended'),
            "rules result unchecked": ('[ "$RULES" = success ] ||', "true ||"),
            "build result unchecked": ('[ "$BUILD" = success ] ||', "true ||"),
            "a skipped lane job passes": ('[ "$LANES" = skipped ] ||', "true ||"),
            "constant status for gate-tests": ('--job "lane=$LANES" --shards "$gate_test_shards"', '--job "lane=success" --shards "$gate_test_shards"'),
            "constant status for lean-tests": ('lean-tests --job "lane=$LANES"', 'lean-tests --job "lane=success"'),
            "constant status for run-tests": ('run-tests --job "lane=$LANES"', 'run-tests --job "lane=success"'),
            "constant results for the corpus": ('--checks "$BUILD" --shards "$LANES"', "--checks success --shards success"),
            "any selection accepted": ('if length == 1 and (.[0] | type == "array" and all(.[]; type == "string"))', 'if true'),
            "an unset selection is empty": ('<<< "${SELECTED?}"', '<<< "${SELECTED:-[]}"'),
            "an empty selection compared as text": ("if jq -e 'length == 0' <<< \"$sel\" > /dev/null; then", "if [ \"${SELECTED}\" = '[]' ]; then"),
            "the plan ignores the selection": ('workflow evidence plan "${jobs[@]}"', 'workflow evidence plan success success skipped "[]"'),
            "missing confirmation": ('  gate-bin/mitos-gate workflow evidence confirm', '  true'),
            "missing acceptance verification": ('  if grep -qxF accept ', '  if false && grep -qxF accept '),
            "missing acceptance receipt": ('    verified+=(accept)', '    :'),
            "wrong acceptance artifacts": ('"$RUNNER_TEMP/accept-logs"', '"wrong"'),
            "missing runner verification": ('  if grep -qxF run-tests', '  if false && grep -qxF run-tests'),
            "omitted successful family": ('    verified+=(run-tests)', '    :'),
            "a failed plan is ignored": ('workflow evidence plan "${jobs[@]}")', 'workflow evidence plan "${jobs[@]}") || true'),
            "merged logs unchecked": ('    [ -n "$(ls -A merged 2>/dev/null)" ] ||', "    true ||"),
            "prove selects every lane itself": ("prove() {\n", "prove() {\n  SELECTED=$(lanes | jq -Rnc '[inputs]')\n"),
            "binary not marked executable": ("  chmod +x gate-bin/mitos-gate\n", ""),
            "native verification omitted": ("suites verify --native", "suites verify"),
            "wrong gate-tests count": ("gate_test_shards=1", "gate_test_shards=2"),
            "stale results": ('workflow evidence confirm "${jobs[@]}"', 'workflow evidence confirm success success success "[]"'),
        }.items():
            edit(name, lane_rel, old, new)
        for name, (old, new) in {
            "select reads the head's toolchain": ('"$rev:lean-toolchain"', '"HEAD:lean-toolchain"'),
            "select runs the head's table": ('"$rev:$selector"', '"HEAD:$selector"'),
            "select without warnings as errors": ("lean -DwarningAsError=true --run", "lean --run"),
            "stdout is not checked": ('{ [ ! -s "$dir/stdout" ] ||', "{ true ||"),
            "a stale result is kept": ('rm -f "$result" &&', "true &&"),
            "a failing selector is ignored": ('"$@" > "$dir/stdout") &&', '"$@" > "$dir/stdout" || true) &&'),
            "renames show their destination only": ("--no-renames --name-only", "-M --name-only"),
            "paths split on newlines": ("--name-only -z HEAD^1 HEAD", "--name-only HEAD^1 HEAD"),
            "every pull request is selected from the head": ('git diff-tree -r --no-renames --name-only -z HEAD^1 HEAD', 'git diff-tree -r --no-renames --name-only -z HEAD HEAD'),
            "a push is selected": ('[ "${GITHUB_EVENT_NAME:-}" = pull_request ] &&\n    git diff-tree', 'true &&\n    git diff-tree'),
            "a lane of no known name": (". as $l | $all | index($l) != null", "true"),
            "repeated lane": ("length == ([.[]] | unique | length)", "true"),
            "incomplete eval family": ('^eval(-|$)', '^eval-other$'),
            "unpaired acceptance workers": ('^accept(-|$)', '^accept-9$'),
            "PR runs serial": ('then lanes accept-0 accept-1;', 'then lanes accept;'),
            "control missing": ('else lanes accept; fi', 'else lanes accept-0 accept-1; fi'),
            "unpaired test lane": ('^(lean|run)-tests(-|$)', '^(lean|run)-tests-0$'),
            "more than one list": ("if length == 1 and (.[0]", "if (.[0]"),
            "an object": ('(.[0] | type == "array" and all(.[]; type == "string"', '(.[0] | all(.[]; type == "string"'),
            "a failed selection selects nothing": ("    chosen=$all\n", "    chosen='[]'\n"),
            "the output is not written": ("printf 'lanes=%s\\n' \"$chosen\" >> \"$GITHUB_OUTPUT\"", "printf 'lanes=%s\\n' \"$chosen\" > /dev/null"),
            "project on every event": ('[ "${GITHUB_EVENT_NAME:-}" = pull_request ] || return 0', "true || return 0"),
            "project by the base's table": ("classify HEAD drop", "classify HEAD^1 drop"),
            "project ignores a failing selector": ('"$RUNNER_TEMP/dropped" "$1" || return 1', '"$RUNNER_TEMP/dropped" "$1" || true'),
            "project splits the list on blanks": ("xargs -0 -r rm -f --", "xargs -r rm -f --"),
            "project deletes nothing": ("xargs -0 -r rm -f --", "xargs -0 -r echo --"),
        }.items():
            edit(name, lane_rel, old, new)
        for name, text in {
            "implemented_by": "@[implemented_by id] def g (n : Nat) := n\n",
            "unsafe": "unsafe def g (n : Nat) := n\n",
            "an import": "import Lean\n",
            "an eval": '#eval IO.println "x"\n',
            "a macro": 'macro "m" : term => `(1)\n',
            "run_cmd": "run_cmd pure ()\n",
            "initialize": "initialize r : IO.Ref Nat <- IO.mkRef 0\n",
            "native_decide": "theorem t : True := by native_decide\n",
        }.items():
            append("CiSelect.lean holds " + name, table_rel, text)
        def drop_alternatives(label, prefix, pattern):
            # One mutation per alternative of each group that pattern finds in the line starting with prefix.
            line = next(line for line in sources[test_rel].splitlines() if line.startswith(prefix))
            groups = re.findall(pattern, line)
            self.assertTrue(groups, label)
            for group in groups:
                self.assertGreater(len(group.split("|")), 2, label)
                for word in group.split("|"):
                    rest = "|".join(w for w in group.split("|") if w != word)
                    edit_line(f"{label} lose {word}", test_rel, prefix, f"({group})", f"({rest})")

        drop_alternatives("the refused words", "    grep -nE '(^|[^A-Za-z_])(", r"\(\^\|\[\^A-Za-z_\]\)\(([a-z_|]+)\)")
        edit_line("attributes are allowed", test_rel, "    grep -nE '(^|[^A-Za-z_])(", "|@\\[|", "|")
        edit_line("imports are allowed", test_rel, "    grep -nE '(^|[^A-Za-z_])(", "|^(public )?import ", "")
        edit("every # command is allowed", test_rel, "grep -vxE '[0-9]+:#guard'", "cat")
        drop_alternatives("the Git verbs", "git_read_re=", r"\\b\(([a-z|-]+)\)\\b")
        edit_line("a HEAD: path is allowed", test_rel, "git_read_re=", "HEAD:|", "")
        edit("a comment line is counted", test_rel, "grep -vE '^[^:]+:[0-9]+:[[:space:]]*(#|--)'", "cat")
        edit("lean files are not searched", test_rel, "(sh|py|cjs|lean)", "(sh|py|cjs)")
        edit("a reader is allowed without a count", test_rel, "cut -d: -f1 | sort | uniq -c | awk '{ print $2 \"=\" $1 }'", "cut -d: -f1 | sort -u | awk '{ print $1 \"=1\" }'")
        create("a new reader of Git objects", "gate/new-reader.sh", "git show HEAD:docs/process.md\n")
        create("a new restore of the checkout", "eval/diff/new-restore.py", 'subprocess.run(["git", "checkout", "--", "."])\n')
        append("a second reader in a listed file", "gate/MitosGate/ContentId.lean", "git show HEAD:docs/process.md\n")
        def comments(root):
            for reader in ("run/MitosRun/Git.lean", "run/RunTest/Suite/Graph.lean", "run/check-evidence.sh"):
                source = (root / reader).read_text()
                if reader.endswith(".sh"):
                    source = source.replace("set -u", "set -u # git show HEAD:go.mod", 1)
                else:
                    source += "/- git show HEAD:go.mod -/\n"
                write(root, reader, source)
        self.good(run(comments))
        create("a tool reading an omitted input", "tools/Bench/Reader.lean", "git show HEAD:docs/process.md\n")
        append("another read in the benchmark observer", "tools/Bench/observe.py", "git show HEAD:docs/process.md\n")
        append("an omitted input via the usage helper", ".agents/scripts/pilot-usage.py", "git show HEAD:docs/process.md\n")
        create("another runner reader", "run/new-reader.lean", "git show HEAD:docs/process.md\n")
        append("another read in the packer", ".github/scripts/runner-inputs.sh", "git show HEAD:docs/process.md\n")
        append("a reader added to the lane script", lane_rel, "reader() { git cat-file -p HEAD:docs/process.md; }\n")
        edit("a listed reader gone", ".github/scripts/vendor-provenance.sh", 'git -C "$work/upstream" ls-tree "$rev" -- "$path"', 'true "$rev" -- "$path"')

        names = list(mutations)
        self.assertEqual(len(names), len(set(names)))
        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
            results = list(pool.map(lambda name: run(mutations[name]), names))
        for name, result in zip(names, results):
            with self.subTest(mutation=name):
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertIn("FAIL", result.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
