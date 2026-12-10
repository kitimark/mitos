module

public import MitosGateTest.Suite
public import MitosGateTest.Workspace
public import MitosGateTest.Suite.WorkflowCacheKey
public import MitosGate.Workflow.CiShape

@[expose] public section

/-!
`mitos-gate workflow ci-shape` on the gate binary: the `ci.yml` half of the retired
`.github/scripts/cheat-shard.test.sh`.

The live `ci.yml` is accepted. Each of the script's assertions that cut a job out of `ci.yml` is one
copy of the live workflows with one change, rejected with exit 1 and the script's own diagnostic,
where the script ran only on the live file (the changes were in `gate-tests.test.py`). Every call
checks the exit code, that standard output is empty, the exact standard error and that no `PANIC` is
on it. The cases after those show what reading the tree changes (a rewrite that decodes to the same
tree is accepted, a key the script's lines did not see is refused), the two guards that an earlier
guard hides, and the exit-2 refusals.
-/

namespace MitosGateTest.Suite.WorkflowCiShape

open MitosGateTest.Suite.WorkflowCacheKey (Tree Step ed edAfter add drop apply liveTree wf)
open MitosGateTest.Suite.WorkflowNoCache (childMs clip noPanic)

inductive Want where
  | ok
  | problem (text : String)
  | io

def sha : String := "11d5960a326750d5838078e36cf38b85af677262"
def pinned : String := s!"uses: actions/checkout@{sha} # v4.4.0"

/-- A step of `prove`, inserted before the step that runs the script. -/
def inProve (step : String) : Step :=
  ed wf "      - name: Every job succeeded, the run log holds" (step ++ "      - name: Every job succeeded, the run log holds")

def inLane (step : String) : Step :=
  ed wf "      - name: Lane ${{ matrix.lane }}\n" (step ++ "      - name: Lane ${{ matrix.lane }}\n")

def inLaneJob (pat new : String) : Step := edAfter wf "  lane:\n" pat new
def inProveJob (pat new : String) : Step := edAfter wf "  prove:\n" pat new

def buildIf : String :=
  "    if: >-\n      github.event_name == 'push' ||\n" ++
  "      (github.event_name == 'workflow_dispatch' && github.ref == 'refs/heads/main') ||\n" ++
  "      (github.event_name == 'pull_request' &&\n       github.event.action != 'labeled' &&\n" ++
  "       github.event.action != 'unlabeled')\n"

def timeoutsWith (lane : String) : String :=
  "timeouts are [cancel-superseded 5\nrules 10\nbuild 30\nlane " ++ lane ++
    "\nprove 10\ngate 45\nscorecard-comment 5]"

def comment (text : String) : Step := ed wf "name: ci\n" s!"name: ci\n# {text}\n"

def gateHead : String := "  gate:\n    needs: [prove]\n    if: always()\n"
def scorecardIf : String := "      contains(fromJSON(needs.build.outputs.lanes), 'eval')"
def proveRunStep : String := "        run: .github/scripts/ci-lane.sh prove\n"
def uploadName : String := "      - name: Upload the merged cheat logs (none when build selected no cheat shard)\n"

/-- The script's assertions, in its order, each as the live workflow with one change. -/
def old : List (String × List Step × Want) :=
  [ ("the shell partition script is gone",
      [add "scripts/cheat-partition.sh" "#!/bin/sh\n"], .problem "cheat-partition.sh is still in the tree"),
    ("the lane matrix is the build job's selection",
      [ed wf "        lane: ${{ fromJSON(needs.build.outputs.lanes) }}" "        lane: [core, eval]"],
      .problem "the lane matrix is not the build job's selection"),
    ("CI still calls cheat-partition.sh", [comment "cheat-partition.sh"], .problem "CI still calls cheat-partition.sh"),
    ("a checkout is another pin", [ed wf pinned "uses: actions/checkout@v3"],
      .problem "checkout=4 persist-credentials=5, want 5 and 5"),
    ("a checkout persists its credentials",
      [ed wf "persist-credentials: false" "persist-credentials: true"],
      .problem "checkout=5 persist-credentials=4, want 5 and 5"),
    ("ci.yml has a top-level concurrency group",
      [ed wf "permissions: {}\n" "permissions: {}\nconcurrency:\n  group: x\n"],
      .problem "ci.yml has a top-level concurrency group"),
    ("a job timeout changed", [inLaneJob "timeout-minutes: 30" "timeout-minutes: 40"], .problem (timeoutsWith "40")),
    ("CI job list differs from the pinned jobs",
      [ed wf "  # The only required check." "  extra:\n    runs-on: ubuntu-24.04\n    steps:\n      - run: true\n\n  # The only required check."],
      .problem "CI job list differs from the pinned jobs"),
    ("gate has no needs", [ed wf gateHead "  gate:\n    if: always()\n"],
      .problem "gate must need exactly prove and run always(), so no path skips it and a skip would count as passed"),
    ("gate needs more", [ed wf gateHead "  gate:\n    needs: [prove, build]\n    if: always()\n"],
      .problem "gate must need exactly prove and run always(), so no path skips it and a skip would count as passed"),
    ("gate runs on success only", [ed wf gateHead "  gate:\n    needs: [prove]\n    if: success()\n"],
      .problem "gate must need exactly prove and run always(), so no path skips it and a skip would count as passed"),
    ("gate has no if", [ed wf gateHead "  gate:\n    needs: [prove]\n"],
      .problem "gate must need exactly prove and run always(), so no path skips it and a skip would count as passed"),
    ("a gate step is conditional",
      [ed wf "        run: .github/scripts/ci-trust.sh aggregate\n" "        if: success()\n        run: .github/scripts/ci-trust.sh aggregate\n"],
      .problem "a gate step is conditional or hides a failure"),
    ("a gate step hides a failure",
      [ed wf "        run: .github/scripts/ci-trust.sh aggregate\n" "        continue-on-error: true\n        run: .github/scripts/ci-trust.sh aggregate\n"],
      .problem "a gate step is conditional or hides a failure"),
    ("prove does not need rules", [ed wf "needs: [rules, build, lane]" "needs: [build, lane]"],
      .problem "prove must need rules, build and lane, run after a failed or cancelled one, and skip only with build"),
    ("prove does not need the lanes", [ed wf "needs: [rules, build, lane]" "needs: [rules, build]"],
      .problem "prove must need rules, build and lane, run after a failed or cancelled one, and skip only with build"),
    ("prove skips after a failure", [ed wf "if: always() && needs.build.result != 'skipped'" "if: success()"],
      .problem "prove must need rules, build and lane, run after a failed or cancelled one, and skip only with build"),
    ("prove's lane result is a constant", [ed wf "LANES: ${{ needs.lane.result }}" "LANES: success"],
      .problem "prove's step is not the exact env and the one script call"),
    ("prove's step calls another command", [ed wf proveRunStep "        run: .github/scripts/ci-lane.sh rules\n"],
      .problem "prove's step is not the exact env and the one script call"),
    ("prove has no such step", [ed wf MitosGate.Workflow.CiShape.proveName "Every job"],
      .problem "prove's step is not the exact env and the one script call"),
    ("prove sets a job result variable of its own",
      [inProve "      - name: Other\n        env:\n          BUILD: x\n        run: true\n"],
      .problem "prove sets a job result variable other than from needs"),
    ("prove does not download the gate-tests artifacts",
      [ed wf "pattern: gate-tests-*" "pattern: gate-tests-x*"], .problem "prove does not download the gate-tests artifacts"),
    ("prove does not download the cheat shard logs",
      [ed wf "pattern: cheat-shard-*" "pattern: cheat-shard-x*"], .problem "prove does not download the cheat shard logs"),
    ("ci.yml still calls gate-tests.py verify", [comment "gate-tests.py verify"],
      .problem "ci.yml still calls gate-tests.py verify"),
    ("a prove step is conditional",
      [ed wf uploadName (uploadName ++ "        if: success()\n")], .problem "a prove step is conditional or hides a failure"),
    ("a prove step hides a failure",
      [ed wf uploadName (uploadName ++ "        continue-on-error: true\n")],
      .problem "a prove step is conditional or hides a failure"),
    ("a prove step whose first key is if",
      [ed wf "      - uses: actions/download-artifact@d3f86a106a0bac45b974a628896c90dbdf5c8093 # v4.3.0\n        with:\n          pattern: cheat-shard-*"
        "      - if: false\n        uses: actions/download-artifact@d3f86a106a0bac45b974a628896c90dbdf5c8093 # v4.3.0\n        with:\n          pattern: cheat-shard-*"],
      .problem "a prove step is conditional or hides a failure"),
    ("prove does not download the lean-tests artifacts",
      [ed wf "pattern: lean-tests-*" "pattern: lean-tests-x*"], .problem "prove does not download the lean-tests artifacts"),
    ("prove does not keep the lean-tests artifacts apart",
      [ed wf "path: lean-test-logs" "path: logs"], .problem "prove does not keep the lean-tests artifacts apart"),
    ("prove does not download the run/ record",
      [ed wf "pattern: run-tests-*" "pattern: run-tests-x*"], .problem "prove does not download the run/ record"),
    ("prove does not keep the run/ record apart",
      [ed wf "path: run-test-logs" "path: logs"], .problem "prove does not keep the run/ record apart"),
    ("prove lost full history", [inProveJob "          fetch-depth: 0\n" ""],
      .problem "prove lost full history, so the run log cannot find its merge base"),
    ("prove does not upload cheat-logs", [ed wf "          name: cheat-logs\n" "          name: cheat-log\n"],
      .problem "prove does not upload cheat-logs"),
    ("prove builds Lean", [inProve "      - run: lake build\n"], .problem "prove builds or packs Lean"),
    ("prove packs Lean", [inProve "      - run: ldd x\n"], .problem "prove builds or packs Lean"),
    ("prove runs elan", [inProve "      - run: elan toolchain list\n"], .problem "prove builds or packs Lean"),
    ("prove sets LD_LIBRARY_PATH", [inProve "      - run: true\n        env:\n          LD_LIBRARY_PATH: x\n"],
      .problem "prove builds or packs Lean"),
    ("a lane step is named like the corpus step",
      [ed wf "      - name: Lane ${{ matrix.lane }}\n" "      - name: Cheat corpus is rejected\n"],
      .problem "a shard step is named like the corpus step"),
    ("a lane's evidence upload does not keep if: always()",
      [ed wf "        if: always()\n" "", ed wf "        if: always()\n" ""],
      .problem "a lane's evidence upload does not keep if: always()"),
    ("one evidence upload loses if: always()", [ed wf "        if: always()\n" ""],
      .problem "a lane step other than the two evidence uploads is conditional or hides a failure"),
    ("a lane step hides a failure",
      [inLaneJob "      - name: Lane ${{ matrix.lane }}\n" "      - name: Lane ${{ matrix.lane }}\n        continue-on-error: true\n"],
      .problem "a lane step other than the two evidence uploads is conditional or hides a failure"),
    ("a lane evidence upload that also hides a failure",
      [ed wf "        if: always()\n" "        if: always()\n        continue-on-error: true\n"],
      .problem "a lane step other than the two evidence uploads is conditional or hides a failure"),
    ("the lane step is not the bare call",
      [ed wf "run: .github/scripts/ci-lane.sh \"$LANE\"" "run: .github/scripts/ci-lane.sh \"$LANE\" || true"],
      .problem "the lane step is not the bare, unconditional ci-lane.sh call"),
    ("one evidence upload runs on success only", [ed wf "        if: always()\n" "        if: success()\n"],
      .problem "a lane step other than the two evidence uploads is conditional or hides a failure"),
    ("the lane step has another name",
      [ed wf "      - name: Lane ${{ matrix.lane }}\n" "      - name: Run the lane\n"],
      .problem "the lane step is not the bare, unconditional ci-lane.sh call"),
    ("a lane's evidence is not named after the lane",
      [ed wf "          name: ${{ matrix.lane }}\n" "          name: lane\n"],
      .problem "a lane's evidence is not named after the lane"),
    ("lane evidence can come from the tree",
      [ed wf "path: ${{ runner.temp }}/out" "path: .lake/cheats/"],
      .problem "lane evidence can come from the tree, and so from a cache"),
    ("the run/ record is not handed over as run-tests-0",
      [ed wf "name: run-tests-0" "name: run-tests-1"], .problem "the run/ record is not handed to prove as run-tests-0"),
    ("the run/ record can come from the tree",
      [ed wf "path: ${{ runner.temp }}/run-out" "path: run/.lake"],
      .problem "the run/ record can come from the tree, and so from a cache"),
    ("the lane evidence lost retention-days",
      [ed wf "          retention-days: 7\n" "", ed wf "          retention-days: 7\n" ""],
      .problem "the lane evidence lost short retention-days"),
    ("a lane stops the other lanes", [ed wf "fail-fast: false" "fail-fast: true"], .problem "a lane stops the other lanes"),
    ("the lanes lost full history", [inLaneJob "          fetch-depth: 0\n" ""], .problem "the lanes lost full history"),
    ("the lanes lost contents read", [inLaneJob "      contents: read" "      contents: write"],
      .problem "the lanes lost contents read"),
    ("a lane builds in YAML", [inLane "      - run: lake build\n"], .problem "a lane builds in YAML; it takes this run's tree"),
    ("CI still runs the serial suite loop", [comment "for t in gate/*-test.sh"],
      .problem "CI still runs the serial suite loop"),
    ("a job hides a failure",
      [edAfter wf "  rules:\n" "    runs-on: ubuntu-24.04\n" "    runs-on: ubuntu-24.04\n    continue-on-error: true\n"],
      .problem "a job hides a failure"),
    ("build carries no event rule", [ed wf buildIf ""], .problem "build carries no event rule"),
    ("lane has an if of its own removed",
      [ed wf "    needs: build\n    if: needs.build.outputs.lanes != '[]'\n" "    needs: build\n"],
      .problem "lane must need build, carry no event rule of its own, and run only when build selected a lane"),
    ("lane needs another job",
      [ed wf "    needs: build\n    if: needs.build.outputs.lanes != '[]'\n" "    needs: [build, rules]\n    if: needs.build.outputs.lanes != '[]'\n"],
      .problem "lane must need build, carry no event rule of its own, and run only when build selected a lane"),
    ("build lost the two commits that select diffs", [ed wf "          fetch-depth: 2\n" "          fetch-depth: 1\n"],
      .problem "build lost the two commits that select diffs"),
    ("the scorecard comment does not read build's selection",
      [ed wf "    needs: [build, prove]\n" "    needs: [prove]\n"],
      .problem "the scorecard comment does not read build's selection"),
    ("the scorecard comment is posted on every run", [ed wf scorecardIf "      true"],
      .problem "the scorecard comment is not posted only by a run that selected the eval lane"),
    ("rules needs another job too",
      [ed wf "    needs: [build]\n    if: ${{ !cancelled()" "    needs: [build, lane]\n    if: ${{ !cancelled()"],
      .problem "rules must follow build: run after a red build too, and be skipped with it on a label event"),
    ("rules is skipped after a red build",
      [ed wf "${{ !cancelled() && needs.build.result != 'skipped' }}" "${{ needs.build.result != 'skipped' }}"],
      .problem "rules must follow build: run after a red build too, and be skipped with it on a label event"),
    ("rules does not follow build",
      [ed wf "    needs: [build]\n    if: ${{ !cancelled() && needs.build.result != 'skipped' }}\n" ""],
      .problem "rules must follow build: run after a red build too, and be skipped with it on a label event"),
    ("the event rule was copied to another job", [comment "github.event.action != 'labeled' &&"],
      .problem "the event rule was copied to another job") ]

/-- What reading the tree changes: forms the script's lines did not match, and keys its lines did not see. -/
def tree : List (String × List Step × Want) :=
  [ ("a timeout written as a quoted number is accepted", [inLaneJob "timeout-minutes: 30" "timeout-minutes: '30'"], .ok),
    ("a checkout pinned by tag is counted", [ed wf pinned "uses: actions/checkout@v4"], .ok),
    ("gate with its keys in another order is accepted",
      [ed wf gateHead "  gate:\n    if: always()\n    needs: [prove]\n"], .ok),
    ("prove's step with its env in another order is accepted, the script having compared its text",
      [ed wf "          RULES: ${{ needs.rules.result }}\n          BUILD: ${{ needs.build.result }}\n"
        "          BUILD: ${{ needs.build.result }}\n          RULES: ${{ needs.rules.result }}\n"], .ok),
    ("rules with its keys in another order is accepted",
      [ed wf "    needs: [build]\n    if: ${{ !cancelled() && needs.build.result != 'skipped' }}\n"
        "    if: ${{ !cancelled() && needs.build.result != 'skipped' }}\n    needs: [build]\n"], .ok),
    ("gate's needs as a block list is accepted", [ed wf gateHead "  gate:\n    needs:\n      - prove\n    if: always()\n"], .ok),
    ("gate's needs as one name is refused", [ed wf gateHead "  gate:\n    needs: prove\n    if: always()\n"],
      .problem "gate must need exactly prove and run always(), so no path skips it and a skip would count as passed"),
    ("an empty if of build is refused, as the script's if: >- line was", [ed wf buildIf "    if:\n"],
      .problem "build carries no event rule"),
    ("a blank if of build is refused", [ed wf buildIf "    if: ' '\n"], .problem "build carries no event rule"),
    ("an if of build on one line is accepted, the folded form being no part of the tree",
      [ed wf buildIf "    if: github.event.action != 'labeled' && true\n"], .ok),
    ("a quoted download pattern is accepted", [ed wf "pattern: gate-tests-*" "pattern: \"gate-tests-*\""], .ok),
    ("a comment inside prove's step is accepted",
      [ed wf "          SELECTED: ${{ needs.build.outputs.lanes }}\n" "          # the selection\n          SELECTED: ${{ needs.build.outputs.lanes }}\n"], .ok),
    ("a comment about a lane build is accepted", [inLane "      # lake build is not run here\n"], .ok),
    ("an if line in a gate script is no key",
      [ed wf "        run: .github/scripts/ci-trust.sh aggregate\n" "        run: |\n          echo ok\n          if: no\n"], .ok),
    ("a gate step whose first key is if is refused",
      [ed wf "      - name: The labels route fails closed\n" "      - if: false\n        name: The labels route fails closed\n"],
      .problem "a gate step is conditional or hides a failure"),
    ("the matrix line outside strategy is refused, where the script matched its line anywhere in lane",
      [ed wf "    strategy:\n" ""], .problem "the lane matrix is not the build job's selection"),
    ("a key after the lane step's run is refused",
      [ed wf "run: .github/scripts/ci-lane.sh \"$LANE\"\n" "run: .github/scripts/ci-lane.sh \"$LANE\"\n        env:\n          BASH_ENV: x\n"],
      .problem "the lane step is not the bare, unconditional ci-lane.sh call"),
    ("an or on the scorecard's eval line is refused",
      [ed wf "'eval')" "'eval') || true"],
      .problem "the scorecard comment is not posted only by a run that selected the eval lane"),
    ("a scorecard condition that is only the eval line is accepted",
      [ed wf "      github.event_name == 'pull_request' &&\n      github.event.pull_request.head.repo.full_name == github.repository &&\n      needs.prove.result == 'success' &&\n" ""], .ok),
    ("the eval line that is not the last conjunct is refused",
      [ed wf "      needs.prove.result == 'success' &&\n      contains(fromJSON(needs.build.outputs.lanes), 'eval')"
        "      contains(fromJSON(needs.build.outputs.lanes), 'eval') &&\n      needs.prove.result == 'success'"],
      .problem "the scorecard comment is not posted only by a run that selected the eval lane"),
    ("a key named ldd is refused", [inProve "      - env:\n          ldd: x\n        run: true\n"],
      .problem "prove builds or packs Lean"),
    ("an upper-case ldd is refused", [inProve "      - run: LDD x\n"], .problem "prove builds or packs Lean"),
    ("a key that is named like lake build is refused", [inLane "      - env:\n          lake build: x\n        run: true\n"],
      .problem "a lane builds in YAML; it takes this run's tree"),
    ("a quoted key in ci.yml", [ed wf "on:\n  push:" "\"on\":\n  push:"],
      .problem ".github/workflows/ci.yml: refused at on: non-plain key"),
    ("a ci.yml the reader refuses", [ed wf "  workflow_dispatch:\n" "  workflow_dispatch: &a\n"],
      .problem ".github/workflows/ci.yml: refused at on.workflow_dispatch: anchor"),
    ("ci.yml is missing", [drop wf], .problem ".github/workflows/ci.yml is missing"),
    ("ci.yml is a directory", [drop wf, add "workflows/ci.yml/x.txt" "x\n"], .io) ]

def cases (live : Tree) : List (String × Except String Tree × Want) :=
  ("the live ci.yml is accepted", .ok live, .ok) ::
    (old ++ tree).map fun (name, steps, want) => (name, apply steps live, want)

def judge (root dir : System.FilePath) (want : Want) : IO String := do
  let out ← Workspace.runGate root #["workflow", "ci-shape", dir.toString] (some root) (timeoutMs := some childMs)
  let seen := s!"exit {out.exitCode}, stdout {repr (clip out.stdout)}, stderr {repr (clip out.stderr)}"
  if !noPanic out then return s!"PANIC: {seen}"
  if !out.stdout.isEmpty then return s!"stdout: {seen}"
  match want with
  | .ok => return if out.exitCode == 0 && out.stderr.isEmpty then "" else seen
  | .problem text =>
    let line := MitosGate.ciLine s!"workflow ci-shape: {text}" ++ "\n"
    return if out.exitCode == 1 && out.stderr == line then "" else s!"{seen}, want {repr line}"
  | .io =>
    return if out.exitCode == 2 && out.stderr == "workflow ci-shape: workflow file IO error\n" then "" else seen

/-- The two guards that an earlier guard hides, which the script held and could never reach: the first
problem is the earlier one, and the later one is in the list. -/
def hidden : List (String × Step × String) :=
  [ ("an if: always() on a prove step also trips the cheat-logs guard",
      ed wf uploadName (uploadName ++ "        if: always()\n"), "prove uploads cheat-logs on a failed corpus"),
    ("cheat-partition.sh in prove also trips the guard of prove",
      inProve "      - run: cheat-partition.sh\n", "prove still runs the shell script") ]

def run (ctx : Context) : CheckM Unit := do
  let root := ctx.root
  let live ← liveTree root
  IO.FS.withTempDir fun tmp => do
    for (name, t, want) in cases live do
      match t with
      | .error why => expect name false s!"the change failed: {why}"
      | .ok t =>
        if name != "the live ci.yml is accepted" && t == live then expect name false "the change leaves the tree as it was"
        else
          t.write (tmp / name)
          let why ← judge root (tmp / name) want
          expect name why.isEmpty why
    for (name, step, problem) in hidden do
      match step live with
      | .error why => expect name false s!"the change failed: {why}"
      | .ok t =>
        let text := t.lookup wf
        expect name ((MitosGate.Workflow.CiShape.problems text false).contains problem)
          s!"{repr (MitosGate.Workflow.CiShape.problems text false)}"
    for (name, args) in [("no root", #[]), ("two roots", #[tmp.toString, tmp.toString])] do
      let out ← Workspace.runGate root (#["workflow", "ci-shape"] ++ args) (some root) (timeoutMs := some childMs)
      expect s!"usage: {name}"
        (out.exitCode == 2 && out.stdout.isEmpty && Workspace.has out.stderr "usage:" && noPanic out)
        s!"exit {out.exitCode}, stdout {repr (clip out.stdout)}, stderr {repr (clip out.stderr)}"
    let empty := tmp / "empty-root"
    IO.FS.createDirAll empty
    let out ← Workspace.runGate root #["workflow", "ci-shape", empty.toString] (some root) (timeoutMs := some childMs)
    expect "a root without .github/workflows exits 2"
      (out.exitCode == 2 && out.stdout.isEmpty && Workspace.has out.stderr "IO error" && noPanic out)
      s!"exit {out.exitCode}, stdout {repr (clip out.stdout)}, stderr {repr (clip out.stderr)}"

def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.WorkflowCiShape
