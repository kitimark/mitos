module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Suite.WorkflowNoCache
public import MitosGateTest.Workspace

@[expose] public section

/-!
`mitos-gate workflow ci-shape` on the gate binary. The live `ci.yml` is accepted. Each case is a copy of
it with one change. A change that breaks one of the facts is rejected with exit 1 and that fact's text, and a
harmless one (a name, a timeout, one more step or report, the order of keys) is accepted. Every call checks
the exit code, that standard output is empty, the exact standard error and that no `PANIC` is on it.
-/

namespace MitosGateTest.Suite.WorkflowCiShape

open System (FilePath)
open MitosGateTest.Suite.WorkflowNoCache (childMs clip noPanic replaceOnce indexFrom)

abbrev Edit := String → Except String String

/-- The first `pat` after the first `anchor` replaced by `new`. -/
def after (anchor pat new : String) : Edit := fun s => do
  let cs := s.toList
  let some a := indexFrom cs anchor.toList 0 | .error s!"no {repr anchor}"
  let some i := indexFrom cs pat.toList a | .error s!"no {repr pat} after {repr anchor}"
  return String.ofList (cs.take i ++ new.toList ++ cs.drop (i + pat.length))

/-- The first `pat` replaced by `new`. -/
def ed (pat new : String) : Edit := after "" pat new

/-- A line put right after the header of a job. -/
def inJob (job line : String) : Edit := ed s!"\n  {job}:\n" s!"\n  {job}:\n    {line}\n"

def extraJob (more : String) : Edit :=
  ed "\n  gate:\n" s!"\n  extra:\n{more}    runs-on: ubuntu-24.04\n    steps:\n      - run: echo\n\n  gate:\n"

def gateMsg : String := "gate must always run, and pass only when prove succeeded"
def readsMsg : String := "prove must run ci-lane.sh prove on the result of each job it needs and on build's selection"
def lanesMsg : String := "the lanes must be the ones that build selects before it runs anything else"
def scriptsMsg : String := "rules and each lane must run ci-lane.sh, unconditionally and once"
def hiddenMsg : String := "a job or a step can hide a failure"
def freshMsg : String := "the evidence that prove reads must come from this run"
def onlyReadsMsg : String := "a deciding job must only read, and a checkout must not keep its credentials"
def needsMsg : String := "prove must need every job that is not a report"
def skipsMsg : String := "the skipped units must be the ones that the base commit's script chose in units-report"
def triggersMsg : String := "CI must run on every pull request and on every push to main"

def laneRun : String := "        run: .github/scripts/ci-lane.sh \"$LANE\"\n"
def proveRun : String := "        run: .github/scripts/ci-lane.sh prove\n"
def buildRun : String := "        run: .github/scripts/ci-lane.sh build\n"
def gateRun : String := "        run: test \"$PROVE\" = success\n"
def laneMatrix : String := "        lane: ${{ fromJSON(needs.build.outputs.lanes) }}\n"

/-- The changes, with the problem that each one is, or none for a harmless one. -/
def cases : List (String × Edit × Option String) :=
  [ ("no change", pure, none),
    -- gate needs prove
    ("gate needs nothing", after "\n  gate:\n" "    needs: [prove]\n" "", gateMsg),
    ("gate needs build", after "\n  gate:\n" "needs: [prove]" "needs: [build]", gateMsg),
    ("gate is skipped after a failure", after "\n  gate:\n" "if: always()" "if: success()", gateMsg),
    ("gate has no condition", after "\n  gate:\n" "    if: always()\n" "", gateMsg),
    ("gate tests a constant", ed "PROVE: ${{ needs.prove.result }}" "PROVE: success", gateMsg),
    ("gate tests nothing", ed gateRun "        run: true\n", gateMsg),
    ("the step of gate is conditional", ed gateRun ("        if: success()\n" ++ gateRun), gateMsg),
    -- prove needs every job
    ("prove does not need the lanes", ed "needs: [rules, build, lane, units-report]" "needs: [rules, build, units-report]", needsMsg),
    ("prove does not need rules", ed "needs: [rules, build, lane, units-report]" "needs: [build, lane, units-report]", needsMsg),
    ("a new job that nothing waits for", extraJob "", needsMsg),
    ("prove needs a new job and does not read its result", fun s => do
      ed "needs: [rules, build, lane, units-report]" "needs: [rules, build, lane, units-report, extra]" (← extraJob "" s), readsMsg),
    ("prove needs a new job and reads its result", fun s => do
      let s ← ed "needs: [rules, build, lane, units-report]" "needs: [rules, build, lane, units-report, extra]" (← extraJob "" s)
      ed "          RULES:" "          EXTRA: ${{ needs.extra.result }}\n          RULES:" s, none),
    ("the lane result is a constant", ed "LANES: ${{ needs.lane.result }}" "LANES: success", readsMsg),
    ("the rules result is a constant", ed "RULES: ${{ needs.rules.result }}" "RULES: success", readsMsg),
    ("the selection is a constant", ed "SELECTED: ${{ needs.build.outputs.lanes }}" "SELECTED: '[]'", readsMsg),
    ("the selection is missing", ed "          SELECTED: ${{ needs.build.outputs.lanes }}\n" "", readsMsg),
    ("prove runs another job's checks", ed proveRun "        run: .github/scripts/ci-lane.sh rules\n", readsMsg),
    ("the step of prove is conditional", ed proveRun ("        if: false\n" ++ proveRun), readsMsg),
    ("prove ignores the exit code", ed proveRun "        run: .github/scripts/ci-lane.sh prove || true\n", readsMsg),
    -- every lane is in the list
    ("the lanes are a constant list", ed laneMatrix "        lane: [core, eval, accept]\n", lanesMsg),
    ("a lane is left out", ed laneMatrix (laneMatrix ++ "        exclude:\n          - lane: core\n"), lanesMsg),
    ("every lane runs core", ed "LANE: ${{ matrix.lane }}" "LANE: core", lanesMsg),
    ("the selection is not the output", ed "lanes: ${{ steps.select.outputs.lanes }}" "lanes: '[]'", lanesMsg),
    ("nothing is selected", ed "        id: select\n        run: .github/scripts/ci-lane.sh select\n" "        id: select\n        run: true\n", lanesMsg),
    ("a command runs before the selection",
      ed "      - name: Choose the lanes by main's table" "      - run: lake build\n      - name: Choose the lanes by main's table", lanesMsg),
    ("build may be skipped", ed buildRun ("        if: failure()\n" ++ buildRun), lanesMsg),
    -- the script runs, and nothing hides a failure
    ("a lane does nothing", ed laneRun "        run: true\n", scriptsMsg),
    ("a lane is conditional", ed laneRun ("        if: false\n" ++ laneRun), scriptsMsg),
    ("a lane ignores the exit code", ed laneRun "        run: .github/scripts/ci-lane.sh \"$LANE\" || true\n", scriptsMsg),
    ("rules does nothing", ed "        run: .github/scripts/ci-lane.sh rules\n" "        run: true\n", scriptsMsg),
    ("a step goes on after a failure", ed "      - name: Restore matching example build outputs from main\n" "      - name: Restore matching example build outputs from main\n        continue-on-error: true\n", hiddenMsg),
    ("a job goes on after a failure", inJob "scorecard-comment" "Continue-On-Error : true", hiddenMsg),
    ("a hook runs before each shell", after "\n  lane:\n" "      LAKE_NO_CACHE: '1'\n" "      LAKE_NO_CACHE: '1'\n      BASH_ENV: /tmp/hook\n", hiddenMsg),
    ("a job replaces the shell", inJob "lane" "defaults:\n      run:\n        shell: true {0}", hiddenMsg),
    ("the file replaces the shell", ed "permissions: {}\n" "permissions: {}\ndefaults:\n  run:\n    shell: true {0}\n", hiddenMsg),
    ("a job runs in another image", inJob "prove" "container: alpine", hiddenMsg),
    ("a concurrency group cancels runs", ed "permissions: {}\n" "permissions: {}\nconcurrency: ci\n", hiddenMsg),
    -- the evidence is this run's
    ("the evidence comes from the restored tree", ed "path: ${{ runner.temp }}/out" "path: .lake/cheats/", freshMsg),
    ("the build has a constant identity", ed "attempt: ${{ github.run_attempt }}" "attempt: 1", freshMsg),
    ("prove takes another build's judgments", after "\n  prove:\n" "${{ needs.build.outputs.attempt }}" "1", freshMsg),
    -- permissions
    ("a lane may write", after "\n  lane:\n" "contents: read" "contents: write", onlyReadsMsg),
    ("rules may write everything", after "\n  rules:\n" "    permissions:\n      contents: read\n" "    permissions: write-all\n", onlyReadsMsg),
    ("a checkout keeps its credentials", ed "          persist-credentials: false\n" "", onlyReadsMsg),
    -- the skipped units
    ("the lanes skip a constant list", after "\n  lane:\n" "SKIP: ${{ needs.units-report.outputs.skip }}" "SKIP: gate-test/A.lean", skipsMsg),
    ("prove takes another list", after "\n  prove:\n" "SKIP: ${{ needs.units-report.outputs.skip }}" "SKIP: gate-test/A.lean", readsMsg),
    ("prove does not know the list", after "\n  prove:\n" "          SKIP: ${{ needs.units-report.outputs.skip }}\n" "", readsMsg),
    ("the pull request's own script chooses", ed "          git checkout --quiet --detach HEAD^1\n" "", skipsMsg),
    ("the pull request's code runs before the choice", ed "      - name: Put the pull request's files aside" "      - run: lake build\n      - name: Put the pull request's files aside", skipsMsg),
    ("the pull request's own action runs before the choice", ed "      - name: Put the pull request's files aside" "      - uses: ./.github/actions/setup\n      - name: Put the pull request's files aside", skipsMsg),
    ("another commit is checked out", after "\n  units-report:\n" "          fetch-depth: 2\n" "          fetch-depth: 2\n          ref: topic\n", skipsMsg),
    ("a run on main skips too", after "\n  units-report:\n" "    if: github.event_name == 'pull_request'\n" "", skipsMsg),
    ("the job may write", after "\n  units-report:\n" "actions: read" "actions: write", onlyReadsMsg),
    ("no step names the ledger", ed "Ledger ${{ steps.skip.outputs.ledger || 'none' }}" "Done", skipsMsg),
    ("no job names the commit", ed "    name: units-report (${{ github.sha }})\n" "", skipsMsg),
    -- the triggers
    ("a pull request's new head runs nothing", ed "types: [opened, synchronize, reopened]" "types: [opened, reopened]", triggersMsg),
    ("some pull requests run nothing", ed "  pull_request:\n" "  pull_request:\n    paths-ignore: [docs/**]\n", triggersMsg),
    ("main runs nothing", ed "  push:\n    branches: [main]\n" "", triggersMsg),
    -- harmless changes
    ("other names and timeouts", fun s => do
      ed "Every job succeeded, and every lane family build selected has its evidence" "Another name"
        (← after "\n  lane:\n" "timeout-minutes: 30" "timeout-minutes: 45" s), none),
    ("one more variable", after "\n  lane:\n" "      LAKE_NO_CACHE: '1'\n" "      LAKE_NO_CACHE: '1'\n      DATA: harmless\n", none),
    ("one more step in a lane", ed laneRun (laneRun ++ "      - run: df -h\n"), none),
    ("other downloads, whose missing files prove refuses", ed "pattern: lean-tests-*" "pattern: lean-*", none),
    ("another condition of the lanes, whose skip prove refuses", after "\n  lane:\n" "needs.build.outputs.lanes != '[]'" "needs.build.outputs.lanes != '[ ]'", none),
    ("another order of keys", ed "    needs: [prove]\n    if: always()\n" "    if: always()\n    needs:\n      - prove\n", none),
    ("a file that the reader refuses", ed "  rules:\n" "  rules: &rules\n", ".github/workflows/ci.yml: refused at jobs.rules: anchor") ]

def run (ctx : Context) : CheckM Unit := do
  let root := ctx.root
  let live ← IO.FS.readFile (root / ".github" / "workflows" / "ci.yml")
  IO.FS.withTempDir fun tmp => do
    for (name, edit, want) in cases do
      match edit live with
      | .error why => expect name false s!"the change failed: {why}"
      | .ok text =>
        Workspace.writeFile (tmp / name) ".github/workflows/ci.yml" text
        let out ← Workspace.runGate root #["workflow", "ci-shape", (tmp / name).toString] (some root) (timeoutMs := some childMs)
        let err := (want.map fun w => s!"workflow ci-shape: {w}\n").getD ""
        expect name
          (out.exitCode == (if want.isSome then 1 else 0) && out.stdout.isEmpty && out.stderr == err &&
            noPanic out && (text != live || name == "no change"))
          s!"exit {out.exitCode}, stdout {repr (clip out.stdout)}, stderr {repr (clip out.stderr)}, want {repr err}"
    for (name, args) in [("no root", #[]), ("two roots", #[tmp.toString, tmp.toString])] do
      let out ← Workspace.runGate root (#["workflow", "ci-shape"] ++ args) (some root) (timeoutMs := some childMs)
      expect s!"usage: {name}"
        (out.exitCode == 2 && out.stdout.isEmpty && Workspace.has out.stderr "usage:" && noPanic out)
        s!"exit {out.exitCode}, stdout {repr (clip out.stdout)}, stderr {repr (clip out.stderr)}"
    let out ← Workspace.runGate root #["workflow", "ci-shape", (tmp / "none").toString] (some root) (timeoutMs := some childMs)
    expect "a root without ci.yml exits 2"
      (out.exitCode == 2 && out.stdout.isEmpty && out.stderr == "workflow ci-shape: ci.yml cannot be read\n" && noPanic out)
      s!"exit {out.exitCode}, stdout {repr (clip out.stdout)}, stderr {repr (clip out.stderr)}"

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.WorkflowCiShape
