module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Suite.WorkflowNoCache
public import MitosGateTest.Workspace

@[expose] public section

/-!
`mitos-gate workflow ci-shape` on the gate binary: the cases of the retired
`.github/scripts/cheat-shard.test.sh`, and the 54 mutations that `gate-tests.test.py` ran it on.

The live `ci.yml` and `ci-lane.sh` are accepted. Each of the 54 mutations is one copy of them with one
change, written as `gate-tests.test.py` wrote it (Python's `replace`: every occurrence, or the first
where it passed a count), and rejected with exit 1 and the script's own diagnostic, where the test
asserted only that the script failed with `FAIL` on standard error. Every call checks the exit code,
that standard output is empty, the exact standard error and that no `PANIC` is on it. The cases after
those pin each rule that no mutation reached first, show where reading the YAML tree differs from the
script's text, and the exit-2 refusals.

The script ran `ci-lane.sh --lanes`; the check runs nothing, so this suite runs it on the live script
and on two copies with another lane list.
-/

namespace MitosGateTest.Suite.WorkflowCiShape

open System (FilePath)
open MitosGateTest.Suite.WorkflowNoCache (childMs clip noPanic replaceOnce indexFrom)

/-- The files the check reads, as paths under `.github`. -/
abbrev Tree := List (String × String)

inductive Want where
  | ok
  | problem (text : String)

structure Case where
  name : String
  tree : Except String Tree
  want : Want

def wf : String := "workflows/ci.yml"
def ls : String := "scripts/ci-lane.sh"

def liveTree (root : FilePath) : IO Tree := do
  return [(wf, ← IO.FS.readFile (root / ".github" / wf)), (ls, ← IO.FS.readFile (root / ".github" / ls))]

def Tree.write (t : Tree) (dir : FilePath) : IO Unit := do
  IO.FS.createDirAll (dir / ".github")
  for (name, text) in t do Workspace.writeFile dir s!".github/{name}" text

abbrev Step := Tree → Except String Tree

/-- Python's `s.replace(pat, new)`: every occurrence, left to right. -/
partial def replaceAll (s pat new : String) : String :=
  match indexFrom s.toList pat.toList 0 with
  | none => s
  | some i =>
    let cs := s.toList
    String.ofList (cs.take i ++ new.toList) ++ replaceAll (String.ofList (cs.drop (i + pat.length))) pat new

def modify (file : String) (f : String → Except String String) : Step := fun t =>
  match t.lookup file with
  | none => .error s!"no file {file}"
  | some s => do
    let s' ← f s
    return t.map fun (n, x) => if n == file then (n, s') else (n, x)

def need (s pat : String) : Except String Unit :=
  if (indexFrom s.toList pat.toList 0).isNone then .error s!"no {repr pat}" else .ok ()

/-- The first `pat` of `file` replaced by `new` (Python's `replace(pat, new, 1)`). -/
def ed (file pat new : String) : Step := modify file fun s => do need s pat; return replaceOnce s pat new

/-- Every `pat` of `file` replaced by `new` (Python's `replace(pat, new)`). -/
def edAll (file pat new : String) : Step := modify file fun s => do need s pat; return replaceAll s pat new

/-- Every `pat` of the lane job of `ci.yml` replaced, as the test cut it: from `  lane:` to the
comment before `prove`. -/
def inLane (pat new : String) : Step := modify wf fun s => do
  let cs := s.toList
  let some a := indexFrom cs "  lane:\n".toList 0 | .error "no lane job"
  let some b := indexFrom cs "  # Runs when a job before it failed".toList a | .error "no end of the lane job"
  let mid := String.ofList ((cs.drop a).take (b - a))
  need mid pat
  return String.ofList (cs.take a) ++ replaceAll mid pat new ++ String.ofList (cs.drop b)

/-- The first `pat` after the first `anchor` replaced by `new`. -/
def edAfter (file anchor pat new : String) : Step := modify file fun s => do
  let cs := s.toList
  let some a := indexFrom cs anchor.toList 0 | .error s!"no {repr anchor}"
  let some i := indexFrom cs pat.toList a | .error s!"no {repr pat} after {repr anchor}"
  return String.ofList (cs.take i ++ new.toList ++ cs.drop (i + pat.length))

def add (file text : String) : Step := fun t => .ok (t ++ [(file, text)])

def drop (file : String) : Step := fun t => .ok (t.filter (·.1 != file))

def apply (steps : List Step) (t : Tree) : Except String Tree := steps.foldlM (fun t s => s t) t

def laneStep : String := "        run: .github/scripts/ci-lane.sh \"$LANE\"\n"
def proveName : String :=
  "      - name: Every job succeeded, and every lane family build selected has its evidence\n"

def proveCalls : List String :=
  [ "  step \"Every job before prove succeeded, and the lanes ran exactly when build selected some\" jobs_succeeded\n",
    "  step \"The gate binary that the build job linked and checked\" unpack_gate\n",
    "  step \"The evidence of every lane family that build selected\" verify_selected\n" ]

def reorder (order : List Nat) : Step :=
  edAll ls (String.join proveCalls) (String.join (order.filterMap (proveCalls[·]?)))

def cheatBlock : String :=
  "  if grep -qxF cheat-shard <<< \"$fams\"; then\n" ++
  "    mapfile -t dirs < <(shard_dirs shards cheat-shard \"$cheat_shards\")\n" ++
  "    gate-bin/mitos-gate cheats aggregate --checks \"$BUILD\" --shards \"$LANES\" --merged merged \"${dirs[@]}\"\n" ++
  "    [ -n \"$(ls -A merged 2>/dev/null)\" ] || { echo \"::error::the cheat aggregate wrote no merged logs\"; return 1; }\n" ++
  "    verified+=(cheat-shard)\n" ++
  "  fi\n"

/-- The cheat block of `verify_selected` moved before the gate-tests block, as the test's
`late verification` did. -/
def lateVerification : Step := modify ls fun s => do
  need s cheatBlock
  let anchor := "  if grep -qxF gate-tests <<< \"$fams\"; then\n"
  need s anchor
  return replaceOnce (replaceOnce s cheatBlock "") anchor (cheatBlock ++ anchor)

def gateMsg : String :=
  "gate must need exactly prove and run always(), so no path skips it and a skip would count as passed"
def proveMsg : String :=
  "prove must need rules, build and lane, run after a failed or cancelled one, and skip only with build"
def proveStepMsg : String := "prove's step is not the exact env and the one script call"
def laneMsg : String :=
  "lane must need build, carry no event rule of its own, and run only when build selected a lane"
def laneCondMsg : String := "lane inputs must replace checkout only for the runner, with unconditional setup and execution"
def gateStepMsg : String := "a gate step is conditional or hides a failure"
def gateTestsMsg : String :=
  "prove does not validate the gate-tests records with mitos-gate suites verify, with the lane result and every shard"
def aggregateMsg : String := "prove does not give both job results to the aggregate"
def resultMsg (line : String) : String := "prove does not check every job result: " ++ line

/-- The mutations of `gate-tests.test.py`'s `test_workflow_shape_and_contract_mutations`, by its
names, with the script's first `fail`. -/
def oldMutations : List (String × Step × String) :=
  [ ("matrix", inLane "fromJSON(needs.build.outputs.lanes)" "fromJSON(needs.build.outputs.lanes)[0]",
      "the lane matrix is not the build job's selection"),
    ("constant matrix", inLane "${{ fromJSON(needs.build.outputs.lanes) }}" "[core, eval, accept]",
      "the lane matrix is not the build job's selection"),
    ("lane condition missing", inLane "    if: needs.build.outputs.lanes != '[]'\n" "", laneMsg),
    ("lane condition widened", inLane "needs.build.outputs.lanes != '[]'" "needs.build.outputs.lanes != '[]' || true", laneMsg),
    ("lane condition on another output", inLane "needs.build.outputs.lanes != '[]'" "needs.build.result == 'success'", laneMsg),
    ("swallowed failure", inLane laneStep ("        continue-on-error: true\n" ++ laneStep), laneCondMsg),
    ("skipped executor", inLane laneStep ("        if: false\n" ++ laneStep), laneCondMsg),
    ("deadline", inLane "timeout-minutes: 30" "timeout-minutes: 40",
      "timeouts are [cancel-superseded 5, rules 10, build 30, lane 40, mutants-warn 40, prove 10, gate 5, scorecard-comment 5]"),
    ("privilege", inLane "contents: read" "contents: write", "the lanes lost contents read"),
    ("own rule", inLane "    if: needs.build.outputs.lanes != '[]'\n" "    if: github.event.action != 'labeled' && true\n", laneMsg),
    ("evidence from tree", inLane "path: ${{ runner.temp }}/out" "path: .lake/cheats/",
      "lane evidence can come from the tree, and so from a cache"),
    ("retention", inLane "          retention-days: 7\n" "", "the lane evidence lost short retention-days"),
    ("needs", edAll wf "needs: [rules, build, lane]" "needs: [build, lane]", proveMsg),
    ("needs no lanes", edAll wf "needs: [rules, build, lane]" "needs: [rules, build]", proveMsg),
    ("prove skips with failure", edAll wf "if: always() && needs.build.result != 'skipped'" "if: success()", proveMsg),
    ("constant lane result", ed wf "LANES: ${{ needs.lane.result }}" "LANES: success", proveStepMsg),
    ("constant build result", ed wf "BUILD: ${{ needs.build.result }}" "BUILD: success", proveStepMsg),
    ("constant selection", ed wf "SELECTED: ${{ needs.build.outputs.lanes }}" "SELECTED: '[]'", proveStepMsg),
    ("missing selection", ed wf "          SELECTED: ${{ needs.build.outputs.lanes }}\n" "", proveStepMsg),
    ("selection from the lane job", ed wf "SELECTED: ${{ needs.build.outputs.lanes }}" "SELECTED: ${{ needs.lane.outputs.lanes }}", proveStepMsg),
    ("select without history", ed wf "          fetch-depth: 2\n" "", "build lost the two commits that select diffs"),
    ("scorecard on every run", ed wf "      contains(fromJSON(needs.build.outputs.lanes), 'eval')" "      true",
      "the scorecard comment is not posted only by a run that selected the eval lane"),
    ("scorecard without the selection",
      ed wf "    needs: [build, prove]\n    if: >-\n      github.event_name == 'pull_request' &&" "    needs: prove\n    if: >-\n      github.event_name == 'pull_request' &&",
      "the scorecard comment does not read build's selection"),
    ("constant rules result", ed wf "RULES: ${{ needs.rules.result }}" "RULES: success", proveStepMsg),
    ("prove step hidden", edAll wf proveName (proveName ++ "        continue-on-error: true\n"), proveStepMsg),
    ("prove step skip", edAll wf proveName (proveName ++ "        if: false\n"), proveStepMsg),
    ("prove step other call", edAll wf "        run: .github/scripts/ci-lane.sh prove\n" "        run: .github/scripts/ci-lane.sh rules\n", proveStepMsg),
    ("rules on label events",
      edAll wf "  rules:\n    needs: [build]\n    if: ${{ !cancelled() && needs.build.result != 'skipped' }}\n" "  rules:\n",
      "rules must follow build: run after a red build too and be skipped only with it"),
    ("gate no needs", edAll wf "  gate:\n    needs: [prove]\n" "  gate:\n", gateMsg),
    ("gate needs more", edAll wf "  gate:\n    needs: [prove]\n" "  gate:\n    needs: [prove, build]\n", gateMsg),
    ("gate skip", edAll wf "  gate:\n    needs: [prove]\n    if: always()\n" "  gate:\n    needs: [prove]\n    if: success()\n", gateMsg),
    ("gate not on cancel", edAll wf "  gate:\n    needs: [prove]\n    if: always()\n" "  gate:\n    needs: [prove]\n    if: ${{ !cancelled() }}\n", gateMsg),
    ("gate no if", edAll wf "  gate:\n    needs: [prove]\n    if: always()\n" "  gate:\n    needs: [prove]\n", gateMsg),
    ("gate step skip", edAll wf "        run: test \"$PROVE\" = success\n" "        if: success()\n        run: test \"$PROVE\" = success\n", gateStepMsg),
    ("gate step hidden", edAll wf "        run: test \"$PROVE\" = success\n" "        continue-on-error: true\n        run: test \"$PROVE\" = success\n", gateStepMsg),
    ("missing protocol test", edAll ls "prove.test.py" "omitted.test.py", "CI does not test the gate-tests protocol exactly once"),
    ("count", edAll ls "gate_test_shards=1" "gate_test_shards=2", "gate-tests must have one shard"),
    ("unchecked lane result", edAll ls "    [ \"$LANES\" = success ] ||" "    true ||",
      resultMsg "    [ \"$LANES\" = success ] || { echo \"::error::a lane ended $LANES\"; return 1; }"),
    ("unchecked rules result", edAll ls "  [ \"$RULES\" = success ] ||" "  true ||",
      resultMsg "  [ \"$RULES\" = success ] || { echo \"::error::rules ended $RULES\"; return 1; }"),
    ("unchecked build result", edAll ls "  [ \"$BUILD\" = success ] ||" "  true ||",
      resultMsg "  [ \"$BUILD\" = success ] || { echo \"::error::build ended $BUILD\"; return 1; }"),
    ("constant verify status", edAll ls "--job \"lane=$LANES\" --shards \"$gate_test_shards\"" "--job \"lane=success\" --shards \"$gate_test_shards\"", gateTestsMsg),
    ("unchecked verify status", edAll ls " --job \"lane=$LANES\" --shards \"$gate_test_shards\"" " --shards \"$gate_test_shards\"", gateTestsMsg),
    ("constant corpus result", edAll ls "--checks \"$BUILD\" --shards \"$LANES\"" "--checks success --shards success", aggregateMsg),
    ("verify step strict shell", edAll ls "set -euo pipefail\n" "",
      "ci-lane.sh does not set -euo pipefail, so a failed prove check would not stop prove"),
    ("removed verification", edAll ls "gate-bin/mitos-gate suites verify" "gate-bin/mitos-gate suites omitted", gateTestsMsg),
    ("removed corpus", edAll ls "gate-bin/mitos-gate cheats aggregate" "gate-bin/mitos-gate cheats omitted", aggregateMsg),
    ("binary not executable", edAll ls "  chmod +x gate-bin/mitos-gate\n" "", "prove does not mark gate-bin/mitos-gate executable"),
    ("prove builds Lean", edAll ls "  mkdir -p gate-bin\n" "  mkdir -p gate-bin\n  lake build mitos-gate\n",
      "unpack_gate builds or packs Lean, and prove has no toolchain"),
    ("evidence swallowed", edAll ls "shard_dirs gate-test-logs gate-tests \"$gate_test_shards\")\n" "shard_dirs gate-test-logs gate-tests \"$gate_test_shards\") || true\n",
      "prove does not validate the native test artifact"),
    ("results after the evidence", reorder [2, 1, 0], "prove checks the job results after aggregation"),
    ("binary unpacked after the evidence", reorder [0, 2, 1], "prove marks mitos-gate executable after suites verify"),
    ("gate suites skip", ed ls "--record-dir \"$out\"\n" "--record-dir \"$out\" || true\n", "gate-tests executor changed or can skip"),
    ("shard status dropped", ed ls "  return \"$status\"\n" "  return 0\n",
      "the shard step does not end with its kept status after it hands over its logs"),
    ("late verification", lateVerification, "prove validates gate-tests or lean-tests after aggregation") ]

/-- A line `line` added after the header of the lane script's function `name`. -/
def inFunction (name line : String) : Step := ed ls s!"\n{name}() \{\n" s!"\n{name}() \{\n{line}\n"

def downloadCheats : String := "          pattern: cheat-shard-*\n          path: shards\n"
def uploadLane : String := "      - name: Hand the lane's evidence to prove\n"

/-- One case for each rule that no mutation above reached first, and the ways the tree differs from
the script's text. -/
def rules : List (String × List Step × Want) :=
  [ ("native verification omitted", [ed ls "suites verify --native" "suites verify"], .problem gateTestsMsg),
    ("native execution omitted", [ed ls "mitos-test --native" "mitos-test"], .problem "gate-tests executor changed or can skip"),
    ("native artifacts merged", [ed wf "merge-multiple: false" "merge-multiple: true"],
      .problem "prove must keep every native artifact in its own directory"),
    -- the partition script and the reader
    ("plan skipped", [ed ls "workflow evidence plan " "workflow evidence skip "],
      .problem "prove must plan and confirm the successful checks against the same job results and selection"),
    ("evidence receipt check skipped", [ed ls "workflow evidence confirm " "workflow evidence skip "],
      .problem "prove must plan and confirm the successful checks against the same job results and selection"),
    ("unrelated selection", [ed ls " \"$SELECTED\" --accept-shards" " \"[]\" --accept-shards"],
      .problem "prove must plan and confirm the successful checks against the same job results and selection"),
    ("wrong acceptance identity", [edAfter wf "  prove:\n" "needs.build.outputs.attempt" "github.run_attempt"],
      .problem "acceptance must use the build attempt"),
    ("download only a single acceptance worker", [ed wf "pattern: accept-*" "pattern: accept-1"],
      .problem "prove must download the acceptance artifacts separately"),
    ("wrong acceptance verifier", [ed ls "accept-ci verify " "accept-ci print "],
      .problem "prove must verify acceptance before confirming it"),
    ("missing acceptance receipt", [ed ls "verified+=(accept)" ":"],
      .problem "prove must verify acceptance before confirming it"),
    ("the partition script is in the tree", [add "scripts/cheat-partition.sh" "#!/bin/sh\n"],
      .problem "cheat-partition.sh is still in the tree"),
    ("a ci.yml the reader refuses", [ed wf "  rules:\n" "  rules: &rules\n"],
      .problem ".github/workflows/ci.yml: refused at jobs.rules: anchor"),
    -- the shard lanes and the hand-over
    ("four cheat shards", [ed ls "cheat_shards=3" "cheat_shards=4"], .problem "the cheat lanes are not three shards"),
    ("a shard that does not pass its shard", [ed ls "--shard \"$1/$cheat_shards\"" "--shard \"$1/3\""],
      .problem "a shard does not call mitos-gate cheats --shard"),
    ("a shard that builds a name array", [inFunction "cheat_run" "  mapfile -t names < .lake/cheats/shard-cases"],
      .problem "the shard step still builds a bash name array"),
    ("ci.yml names the partition script in a comment", [ed wf "name: ci\n" "# cheat-partition.sh\nname: ci\n"],
      .problem "CI still calls cheat-partition.sh"),
    ("the lane script names the partition script with any character for its dot",
      [inFunction "rules" "  # cheat-partitionXsh"], .problem "CI still calls cheat-partition.sh"),
    ("a shard that does not keep its exit status", [ed ls "> .lake/cheats/table.txt || status=$?" "> .lake/cheats/table.txt || status=1"],
      .problem "the shard step does not keep the exit status"),
    ("a shard that does not refuse an empty case list", [ed ls "shard-cases is empty" "shard-cases has no names"],
      .problem "an empty shard-cases file would not fail the shard"),
    ("a red shard that does not print its table", [ed ls "  cat .lake/cheats/table.txt\n" "  head .lake/cheats/table.txt\n"],
      .problem "a red shard does not print its table"),
    ("a red shard that prints another file", [ed ls "  cat .lake/cheats/table.txt\n" "  cat .lake/cheats/shard-exit\n"],
      .problem "a red shard does not print its table"),
    ("a shard that returns before it hands over its logs",
      [ed ls "  cat .lake/cheats/table.txt\n  mkdir -p \"$out\"\n  cp -a .lake/cheats/. \"$out\"/\n  return \"$status\"\n"
        "  return \"$status\"\n  cat .lake/cheats/table.txt\n  mkdir -p \"$out\"\n  cp -a .lake/cheats/. \"$out\"/\n"],
      .problem "the shard step does not end with its kept status after it hands over its logs"),
    ("a table printed with any character for its dots is accepted",
      [ed ls "  cat .lake/cheats/table.txt\n" "  cat xlake/cheats/table.txt\n"], .ok),
    ("a shard that returns its status twice", [ed ls "  return \"$status\"\n" "  return \"$status\"\n  return \"$status\"\n"],
      .problem "the shard step does not end with its kept status after it hands over its logs"),
    ("prove takes another file of the tree", [ed ls "--strip-components=3" "--strip-components=2"],
      .problem "prove is not given the build job's binary"),
    ("the ldd guard admits a toolchain library", [ed ls "grep -E 'not found|/\\.elan/'" "grep -E 'not found'"],
      .problem "the ldd guard does not refuse a toolchain library"),
    -- the checkouts, the concurrency group, the jobs and their timeouts
    ("a checkout that keeps its credentials",
      [ed wf "          fetch-depth: 2\n          persist-credentials: false\n" "          fetch-depth: 2\n"],
      .problem "checkout=5 persist-credentials=4, want 5 and 5"),
    ("a seventh checkout in a comment", [ed wf "name: ci\n" "# uses: actions/checkout@v4\nname: ci\n"],
      .problem "checkout=6 persist-credentials=5, want 5 and 5"),
    ("a checkout with text after its pin is not counted",
      [ed wf "actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n" "actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0 or later\n"],
      .problem "checkout=4 persist-credentials=5, want 5 and 5"),
    ("a job that waits on the mutants warning",
      [ed wf "  mutants-warn:\n    needs: build\n" "  mutants-warn:\n    needs: [build, lane]\n"],
      .problem "the mutants warning must need only build, so that no check waits on it"),
    ("a top-level concurrency group", [ed wf "permissions: {}\n" "permissions: {}\n\nconcurrency:\n  group: ci\n"],
      .problem "ci.yml has a top-level concurrency group"),
    ("a job with no timeout",
      [ed wf "  # A fork's token cannot comment" "  extra:\n    runs-on: ubuntu-24.04\n    steps:\n      - run: echo\n\n  # A fork's token cannot comment"],
      .problem "CI job list differs from the pinned jobs"),
    ("a quoted timeout that decodes to the same minutes is accepted", [inLane "timeout-minutes: 30" "timeout-minutes: '30'"], .ok),
    -- gate
    ("gate needs prove as a block list, which the script did not read, is accepted",
      [ed wf "  gate:\n    needs: [prove]\n" "  gate:\n    needs:\n      - prove\n"], .ok),
    ("gate needs prove as one name, not a list", [ed wf "  gate:\n    needs: [prove]\n" "  gate:\n    needs: prove\n"],
      .problem gateMsg),
    ("a gate step conditional on its dash line, which the script did not read",
      [ed wf "      - name: Require proof from this run\n" "      - if: success()\n        run: echo\n\n      - name: Require proof from this run\n"],
      .problem gateStepMsg),
    ("gate hides its own failure", [ed wf "  gate:\n    needs: [prove]\n    if: always()\n" "  gate:\n    needs: [prove]\n    if: always()\n    continue-on-error: true\n"],
      .problem gateStepMsg),
    -- prove
    ("a comment inside prove's step is accepted",
      [ed wf "          SELECTED: ${{ needs.build.outputs.lanes }}\n        run: .github/scripts/ci-lane.sh prove\n"
        "          SELECTED: ${{ needs.build.outputs.lanes }}\n        # the one call\n        run: .github/scripts/ci-lane.sh prove\n"], .ok),
    ("another step of prove sets a job result", [ed wf downloadCheats (downloadCheats ++ "        env:\n          BUILD: success\n")],
      .problem "prove sets a job result variable other than from needs"),
    ("prove sets a job result for the whole job, which the script did not read",
      [edAfter wf "  prove:\n" "      LAKE_NO_CACHE: '1'\n" "      LAKE_NO_CACHE: '1'\n      LANES: success\n"],
      .problem "prove sets a job result variable other than from needs"),
    ("prove checks the results twice", [ed ls (proveCalls[0]!) (proveCalls[0]! ++ proveCalls[0]!)],
      .problem "prove checks the job results after aggregation"),
    ("prove downloads other gate-tests artifacts", [ed wf "pattern: gate-tests-*" "pattern: gate-test-*"],
      .problem "prove does not download the gate-tests artifacts"),
    ("prove downloads other cheat logs", [ed wf "pattern: cheat-shard-*" "pattern: cheat-*"],
      .problem "prove does not download the cheat shard logs"),
    ("ci.yml names gate-tests.py verify", [ed wf "name: ci\n" "# gate-tests.py verify\nname: ci\n"],
      .problem "ci.yml still calls gate-tests.py verify"),
    ("prove runs suites verify four times", [inFunction "verify_selected" "  # gate-bin/mitos-gate suites verify, three times"],
      .problem "prove must run suites verify exactly three times, once each for gate-tests, lean-tests and run-tests"),
    ("the run/ record is verified without its prefix", [ed ls " --prefix run-tests " " --prefix=run-tests "],
      .problem "prove must name a prefix only for lean-tests and run-tests, so the gate-tests call keeps its default"),
    ("prove aggregates twice", [ed ls "  if grep -qxF cheat-shard <<< \"$fams\"; then\n"
        "  if grep -qxF cheat-shard <<< \"$fams\"; then\n    true gate-bin/mitos-gate cheats aggregate\n"],
      .problem "prove validates gate-tests or lean-tests after aggregation"),
    ("a prove download that runs always()", [ed wf downloadCheats (downloadCheats ++ "        if: always()\n")],
      .problem "a prove step is conditional or hides a failure"),
    ("a prove step that hides a failure",
      [ed wf "          path: merged/\n          if-no-files-found: ignore\n          overwrite: true\n" "          path: merged/\n          if-no-files-found: ignore\n          overwrite: true\n        continue-on-error: true\n"],
      .problem "a prove step is conditional or hides a failure"),
    ("a prove step conditional on its dash line", [ed wf "      - uses: actions/download-artifact@d3f86a106a0bac45b974a628896c90dbdf5c8093 # v4.3.0\n        with:\n          pattern: run-tests-*"
        "      - if: always()\n        uses: actions/download-artifact@d3f86a106a0bac45b974a628896c90dbdf5c8093 # v4.3.0\n        with:\n          pattern: run-tests-*"],
      .problem "a prove step is conditional or hides a failure"),
    ("lean-tests is verified on a fixed shard count",
      [ed ls "--prefix lean-tests --job \"lane=$LANES\" --shards \"$lean_test_shards\"" "--prefix lean-tests --job \"lane=$LANES\" --shards 1"],
      .problem "prove does not verify every lean-tests shard with mitos-gate suites verify --prefix lean-tests"),
    ("prove reads a fixed count of lean-tests artifacts",
      [ed ls "shard_dirs lean-test-logs lean-tests \"$lean_test_shards\")" "shard_dirs lean-test-logs lean-tests 1)"],
      .problem "prove does not read the lean-tests artifacts it verifies"),
    ("prove downloads other lean-tests artifacts", [ed wf "pattern: lean-tests-*" "pattern: lean-test-*"],
      .problem "prove does not download the lean-tests artifacts"),
    ("prove mixes the lean-tests artifacts", [ed wf "          path: lean-test-logs\n" "          path: lean-logs\n"],
      .problem "prove does not keep the lean-tests artifacts apart"),
    ("prove verifies another run/ record", [ed ls "run-test-logs/run-tests-0" "run-test-logs/run-tests-1"],
      .problem "prove does not verify the run/ record with mitos-gate suites verify --prefix run-tests"),
    ("prove downloads another run/ record", [ed wf "pattern: run-tests-*" "pattern: run-test-*"],
      .problem "prove does not download the run/ record"),
    ("prove mixes the run/ record", [ed wf "          path: run-test-logs\n" "          path: run-logs\n"],
      .problem "prove does not keep the run/ record apart"),
    ("prove uploads another artifact", [ed wf "          name: cheat-logs\n" "          name: cheat-log\n"],
      .problem "prove does not upload cheat-logs"),
    ("selected_lanes runs elan", [inFunction "selected_lanes" "  elan show"],
      .problem "selected_lanes builds or packs Lean, and prove has no toolchain"),
    ("jobs_succeeded runs ldd", [inFunction "jobs_succeeded" "  ldd gate-bin/mitos-gate"],
      .problem "jobs_succeeded builds or packs Lean, and prove has no toolchain"),
    ("shard_dirs sets LD_LIBRARY_PATH", [inFunction "shard_dirs" "  export LD_LIBRARY_PATH=x"],
      .problem "shard_dirs builds or packs Lean, and prove has no toolchain"),
    ("verify_selected runs lake", [inFunction "verify_selected" "  lake env true"],
      .problem "verify_selected builds or packs Lean, and prove has no toolchain"),
    ("prove runs lake", [inFunction "prove" "  # lake build"],
      .problem "prove builds or packs Lean, and prove has no toolchain"),
    ("a word that holds ldd is not ldd", [inFunction "shard_dirs" "  # sudo_ldd lddx"], .ok),
    ("the prove job names lake", [ed wf "      - name: Upload the merged cheat logs" "      - name: Upload what lake made, the merged cheat logs"],
      .problem "prove builds or packs Lean"),
    ("the prove job sets LD_LIBRARY_PATH", [ed wf downloadCheats (downloadCheats ++ "        env:\n          LD_LIBRARY_PATH: x\n")],
      .problem "prove builds or packs Lean"),
    -- the lanes
    ("a lane step named like the corpus step", [ed wf uploadLane "      - name: Cheat corpus is rejected\n"],
      .problem "a shard step is named like the corpus step"),
    ("a lane script step named like the corpus step", [ed ls "step \"Cheat shard $1 of $cheat_shards\"" "step \"Cheat corpus is rejected, shard $1\""],
      .problem "a shard step is named like the corpus step"),
    ("no lane evidence uploads on a red lane", [inLane "        if: always()\n" ""],
      .problem "a lane's evidence upload does not keep if: always()"),
    ("a lane step conditional on its dash line, which the script did not read",
      [ed wf "      - name: Lane ${{ matrix.lane }}\n" "      - if: false\n        run: echo\n      - name: Lane ${{ matrix.lane }}\n"],
      .problem laneCondMsg),
    ("an upload conditional on its dash line is accepted",
      [ed wf (uploadLane ++ "        if: always()\n") "      - if: always()\n        name: Hand the lane's evidence to prove\n"], .ok),
    ("a second lane step runs always()", [inLane "          tree: artifact\n" "          tree: artifact\n        if: always()\n"],
      .problem laneCondMsg),
    ("runner gets the checkout", [inLane "matrix.lane != 'run-tests-0'" "true"], .problem laneCondMsg),
    ("runner inputs missing", [inLane "matrix.lane == 'run-tests-0'" "false"], .problem laneCondMsg),
    ("runner downloads another artifact", [inLane "name: runner-inputs" "name: other"], .problem laneCondMsg),
    ("runner pulls from another run", [inLane "name: runner-inputs" "name: runner-inputs\n          run-id: 1"],
      .problem laneCondMsg),
    ("runner unpacks another file", [inLane "runner-inputs.tar" "wrong.tar"], .problem laneCondMsg),
    ("the lane step has an env, which the script did not read", [ed wf laneStep (laneStep ++ "        env:\n          X: y\n")],
      .problem "the lane step is not the bare, unconditional ci-lane.sh call"),
    ("two lane steps are named for the lane",
      [ed wf ("      - name: Lane ${{ matrix.lane }}\n" ++ laneStep) ("      - name: Lane ${{ matrix.lane }}\n" ++ laneStep ++ "      - name: Lane ${{ matrix.lane }}\n" ++ laneStep)],
      .problem "the lane step is not the bare, unconditional ci-lane.sh call"),
    ("an evidence upload that runs only on success", [ed wf (uploadLane ++ "        if: always()\n") (uploadLane ++ "        if: success()\n")],
      .problem "a lane's evidence upload does not keep if: always()"),
    ("no lane step is named for the lane", [ed wf "      - name: Lane ${{ matrix.lane }}\n" "      - name: Lane\n"],
      .problem "the lane step is not the bare, unconditional ci-lane.sh call"),
    ("the lane evidence is named for another lane", [ed wf "          name: ${{ matrix.lane }}\n" "          name: lane-${{ matrix.lane }}\n"],
      .problem "a lane's evidence is not named after the lane"),
    ("the lane record comes from the tree", [ed wf "path: ${{ runner.temp }}/out" "path: .lake/out"],
      .problem "lane evidence can come from the tree, and so from a cache"),
    ("benchmark tests omitted", [ed ls "MitosGateSuites BenchSuites PRSuites" "MitosGateSuites PRSuites"],
      .problem "build must include the test driver and all three suite libraries"),
    ("PR tests omitted", [ed ls "MitosGateSuites BenchSuites PRSuites" "MitosGateSuites BenchSuites"],
      .problem "build must include the test driver and all three suite libraries"),
    ("three lean-tests shards", [ed ls "lean_test_shards=4" "lean_test_shards=3"], .problem "the lean-tests lanes are not four shards"),
    ("lean-tests runs a second step", [inFunction "lean_tests" "  step \"Extra\" true"],
      .problem "lean-tests must run only lake test"),
    ("run-tests repeats its step", [inFunction "run_tests" "  step \"Extra\" true"],
      .problem "run-tests must run only the run/ suites"),
    ("the run/ suites write another record", [ed ls "run test -- --record-dir \"$out\"" "run test -- --record-dir \"$RUNNER_TEMP/run-out\""],
      .problem "run-tests does not run the run/ suites into the record that prove reads"),
    ("lake test runs on two jobs", [ed ls "lake test -- --jobs 4" "lake test -- --jobs 2"],
      .problem "lean-tests does not run lake test on its shard into the lane evidence"),
    ("a lane stops the others", [ed wf "      fail-fast: false\n" "      fail-fast: true\n"], .problem "a lane stops the other lanes"),
    ("the lanes check out one commit", [edAfter wf "  lane:\n" "          fetch-depth: 0\n" ""], .problem "the lanes lost full history"),
    ("a lane step names lake build", [ed wf uploadLane "      - name: Hand the lane's evidence to prove, with no lake build\n"],
      .problem "a lane builds in YAML; it takes this run's tree"),
    ("gate-tests runs its shard twice",
      [ed ls "  step \"Gate suite shard $1 of $gate_test_shards\"" "  step \"Gate suite shard $1 again\" true\n  step \"Gate suite shard $1 of $gate_test_shards\""],
      .problem "gate-tests runs its shard other than once"),
    ("the lane script names the protocol test twice", [inFunction "rules" "  # prove.test.py runs in core"],
      .problem "CI does not test the gate-tests protocol exactly once"),
    ("ci.yml runs the serial suite loop", [ed wf "name: ci\n" "# for t in gate/*-test.sh; do\nname: ci\n"],
      .problem "CI still runs the serial suite loop"),
    ("a loop over one gate suite is not the serial loop", [inFunction "rules" "  for t in gate/x-test.sh; do \"$t\"; done"], .ok),
    ("the lane script runs the serial suite loop", [inFunction "rules" "  for t in gate/*-test.sh; do \"$t\"; done"],
      .problem "CI still runs the serial suite loop"),
    ("a script line of ci.yml names continue-on-error", [ed wf "          # cancel-superseded-body\n" "          # cancel-superseded-body\n          # continue-on-error: no\n"],
      .problem "a job hides a failure"),
    ("a job hides its failure", [ed wf "  scorecard-comment:\n" "  scorecard-comment:\n    continue-on-error: true\n"],
      .problem "a job hides a failure"),
    ("a job hides its failure with a space before the colon, which the script did not read",
      [ed wf "  scorecard-comment:\n" "  scorecard-comment:\n    continue-on-error : true\n"], .problem "a job hides a failure"),
    ("build accepts unsupported events", [ed wf "      github.event_name == 'pull_request'\n" "      github.event_name == 'pull_request' || true\n"],
      .problem "build carries no event rule"),
    ("a scorecard condition on one line is accepted",
      [ed wf "    if: >-\n      github.event_name == 'pull_request' &&\n      github.event.pull_request.head.repo.full_name == github.repository &&\n      needs.prove.result == 'success' &&\n      contains(fromJSON(needs.build.outputs.lanes), 'eval')\n"
        "    if: github.event_name == 'pull_request' && github.event.pull_request.head.repo.full_name == github.repository && needs.prove.result == 'success' && contains(fromJSON(needs.build.outputs.lanes), 'eval')\n"], .ok),
    ("the scorecard posts when the eval lane was not selected",
      [ed wf "      contains(fromJSON(needs.build.outputs.lanes), 'eval')" "      !contains(fromJSON(needs.build.outputs.lanes), 'eval')"],
      .problem "the scorecard comment is not posted only by a run that selected the eval lane"),
    ("a scorecard condition as a literal block is accepted",
      [ed wf "    needs: [build, prove]\n    if: >-\n" "    needs: [build, prove]\n    if: |\n"], .ok),
    ("the eval term after one & is not a conjunct",
      [ed wf "      contains(fromJSON(needs.build.outputs.lanes), 'eval')" "      true &contains(fromJSON(needs.build.outputs.lanes), 'eval')"],
      .problem "the scorecard comment is not posted only by a run that selected the eval lane"),
    ("the eval term in a disjunction is not a conjunct",
      [ed wf "      contains(fromJSON(needs.build.outputs.lanes), 'eval')" "      contains(fromJSON(needs.build.outputs.lanes), 'eval') || true"],
      .problem "the scorecard comment is not posted only by a run that selected the eval lane"),
    ("gate accepts without proof", [ed wf "        run: test \"$PROVE\" = success\n" "        run: true\n"],
      .problem "gate must have one step requiring actual proof success from this run"),
    ("gate overrides the default shell", [ed wf "  gate:\n" "  gate:\n    defaults:\n      run:\n        shell: sh {0}\n"],
      .problem "gate must have one step requiring actual proof success from this run"),
    ("gate gets proof from a constant", [ed wf "          PROVE: ${{ needs.prove.result }}\n" "          PROVE: success\n"],
      .problem "gate must have one step requiring actual proof success from this run") ]

def cases (live : Tree) : List Case :=
  { name := "the live ci.yml and ci-lane.sh are accepted", tree := .ok live, want := .ok } ::
    oldMutations.map (fun (name, step, problem) => { name, tree := step live, want := .problem problem }) ++
    rules.map fun (name, steps, want) => { name, tree := apply steps live, want }

def judge (root dir : FilePath) (want : Want) : IO String := do
  let out ← Workspace.runGate root #["workflow", "ci-shape", dir.toString] (some root) (timeoutMs := some childMs)
  let seen := s!"exit {out.exitCode}, stdout {repr (clip out.stdout)}, stderr {repr (clip out.stderr)}"
  if !noPanic out then return s!"PANIC: {seen}"
  if !out.stdout.isEmpty then return s!"stdout: {seen}"
  match want with
  | .ok => return if out.exitCode == 0 && out.stderr.isEmpty then "" else seen
  | .problem text =>
    let line := s!"workflow ci-shape: {text}\n"
    return if out.exitCode == 1 && out.stderr == line then "" else s!"{seen}, want {repr line}"

/-- The lane names of `ci-lane.sh --lanes` that begin `cheat-shard-`, and those that begin
`gate-tests-`, `lean-tests-` or `run-tests-`, as the script compared them. -/
def laneFamilies (dir : FilePath) : IO (Except String (List String × List String)) := do
  let out ← Workspace.runProc "bash" #[(dir / ".github" / ls).toString, "--lanes"] (some dir) (timeoutMs := some 20000)
  if out.exitCode != 0 then return .error s!"exit {out.exitCode}, stderr {repr (clip out.stderr)}"
  let names := out.stdout.splitOn "\n"
  let starts (p : String) (n : String) := p.toList.isPrefixOf n.toList
  return .ok (names.filter (starts "cheat-shard-"), names.filter fun n => starts "gate-tests-" n || starts "lean-tests-" n || starts "run-tests-" n)

def laneCases : List (String × List Step × Option String) :=
  [ ("ci-lane.sh --lanes names cheat-shard 0 to 2, gate-tests-0, lean-tests 0 to 3 and run-tests-0", [], none),
    ("a fourth cheat lane", [ed ls "cheat-shard-{0..2}" "cheat-shard-{0..3}"], some "the cheat lanes are not cheat-shard 0, 1, 2"),
    ("two gate-tests lanes", [ed ls "gate-tests-0" "gate-tests-{0..1}"], some "the suite lanes changed") ]

def run (ctx : Context) : CheckM Unit := do
  let root := ctx.root
  let live ← liveTree root
  IO.FS.withTempDir fun tmp => do
    for (c, i) in (cases live).zipIdx do
      match c.tree with
      | .error why => expect c.name false s!"the change failed: {why}"
      | .ok t =>
        if i > 0 && t == live then expect c.name false "the change leaves the tree as it was"
        else
          t.write (tmp / c.name)
          let why ← judge root (tmp / c.name) c.want
          expect c.name why.isEmpty why
    for (name, steps, want) in laneCases do
      match apply steps live with
      | .error why => expect name false s!"the change failed: {why}"
      | .ok t =>
        let dir := tmp / ("lanes " ++ name)
        t.write dir
        match ← laneFamilies dir with
        | .error why => expect name false why
        | .ok (cheat, tests) =>
          let problem :=
            if cheat != ["cheat-shard-0", "cheat-shard-1", "cheat-shard-2"] then some "the cheat lanes are not cheat-shard 0, 1, 2"
            else if tests != ["gate-tests-0", "lean-tests-0", "lean-tests-1", "lean-tests-2",
                "lean-tests-3", "run-tests-0"] then
              some "the suite lanes changed"
            else none
          expect name (problem == want) s!"got {repr problem}, want {repr want}: {repr cheat} {repr tests}"
    for (name, args) in [("no root", #[]), ("two roots", #[tmp.toString, tmp.toString])] do
      let out ← Workspace.runGate root (#["workflow", "ci-shape"] ++ args) (some root) (timeoutMs := some childMs)
      expect s!"usage: {name}"
        (out.exitCode == 2 && out.stdout.isEmpty && Workspace.has out.stderr "usage:" && noPanic out)
        s!"exit {out.exitCode}, stdout {repr (clip out.stdout)}, stderr {repr (clip out.stderr)}"
    for (name, file) in [("a root without ci.yml exits 2", ls), ("a root without ci-lane.sh exits 2", wf)] do
      let dir := tmp / name
      Tree.write (live.filter (·.1 == file)) dir
      let out ← Workspace.runGate root #["workflow", "ci-shape", dir.toString] (some root) (timeoutMs := some childMs)
      expect name
        (out.exitCode == 2 && out.stdout.isEmpty &&
          out.stderr == "workflow ci-shape: workflow or lane script IO error\n" && noPanic out)
        s!"exit {out.exitCode}, stdout {repr (clip out.stdout)}, stderr {repr (clip out.stderr)}"

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.WorkflowCiShape
