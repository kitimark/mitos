module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
`mitos-gate workflow pins` on the gate binary, and the cleanup step of the setup action: the cases
of the retired `gate/workflow-pins-test.sh`, `workflow-pins-check.py`, `cache-logs-test.sh` and
`cache-logs-mutations.py`.

`pins <repo-root>` reads `<repo-root>/.github/workflows/`. Each case copies the live workflows into
a scratch root, changes one file (or adds or removes one), and expects the live bundle's silence
(exit 0, nothing on either stream) or exactly one refusal: exit 1 and `workflow pins: refused
<rule>` on standard error, or the reader's or the filesystem's refusal at its own exit code. Every
call checks the exit code, that standard output is empty, that standard error is exactly the
refusal and nothing for an accepted bundle, and that no `PANIC` is on it. A change that must stay
accepted (a harmless comment, a reordered key, a quoted scalar) is a case that exits 0.

The cleanup step of `.github/actions/setup/action.yml` is read through `workflow get` and `each`:
one step with the name, `if: always()`, a step before it named `Unpack the tree`, and a command.
That command runs under `.github/scripts/cache-logs.test.sh` (bash, which stays a script because
the code under test is bash) in its three scenarios. Seven one-step changes of the action are each
parsed (exit 0) and refused by that check, with the reason of the first failing stage.
-/

namespace MitosGateTest.Suite.WorkflowPins

open System (FilePath)

/-- The bound on one `workflow` call, as the script gave `subprocess.run`. -/
def childMs : Nat := 30000

def wf (root : FilePath) (args : Array String) : IO IO.Process.Output :=
  Workspace.runGate root (#["workflow"] ++ args) (some root) (timeoutMs := some childMs)

def noPanic (r : IO.Process.Output) : Bool := !Workspace.has r.stderr "PANIC"

/-- The first 300 characters of `s`, for a failure's detail. -/
def clip (s : String) : String := if s.length > 300 then String.ofList (s.toList.take 300) ++ "..." else s

/-- `text` with its `occurrence`th (from 0, non-overlapping) `old` replaced by `new`, and none when
the anchor is missing (the old script's `mutation anchor missing`). -/
def change (text old new : String) (occurrence : Nat := 0) : Option String :=
  let parts := text.splitOn old
  if parts.length > occurrence + 1 then
    some (old.intercalate (parts.take (occurrence + 1)) ++ new ++
      old.intercalate (parts.drop (occurrence + 1)))
  else none

/-- `s` without its first `n` characters. -/
def dropS (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)

/-- `s` without its last `n` characters. -/
def dropEnd (s : String) (n : Nat) : String := String.ofList (s.toList.take (s.length - n))

def removePrefix (s p : String) : String := if s.startsWith p then dropS s p.length else s

/-- The line is a job header of a workflow: two spaces, a name, a colon and spaces. -/
def isJobHeader (l : String) : Bool :=
  let r := (dropS l 2).toList
  let name := r.takeWhile fun c => c.isAlphanum || c == '_' || c == '-'
  let rest := r.drop name.length
  l.startsWith "  " && !name.isEmpty && rest.head? == some ':' &&
    (rest.drop 1).all fun c => c == ' ' || c == '\t'

/-- `s` without the `steps:` of the job `job`, up to the next job header or comment at job level;
none when the job, its steps or the next header is missing, or a job header goes. -/
def removeSteps (s job : String) : Option String :=
  let lines := s.splitOn "\n"
  match lines.findIdx? (·.endsWith s!"  {job}:") with
  | none => none
  | some i =>
    match (lines.drop i).findIdx? (·.endsWith "    steps:") with
    | none => none
    | some d =>
      let j := i + d
      match (lines.drop j).findIdx? fun l => isJobHeader l || l.startsWith "  # " with
      | none => none
      | some k =>
        let kept := lines.take j ++ lines.drop (j + k)
        if kept.filter isJobHeader == lines.filter isJobHeader then some ("\n".intercalate kept)
        else none

/-- The workflows of the repository, copied into `tmp / name` as a repository root. -/
def bundle (root tmp : FilePath) (name : String) : IO FilePath := do
  let dir := tmp / name
  let from_ := root / ".github" / "workflows"
  for e in ← from_.readDir do
    MitosGate.copyFile e.path (dir / ".github" / "workflows" / e.fileName)
  return dir

/-- `workflow pins dir` exits `status` (0 when `reason` is none) with nothing on standard output
and exactly `workflow pins: <reason>` (nothing when none) on standard error. -/
def check (root dir : FilePath) (name : String) (reason : Option String := none) (status : UInt32 := 1) :
    CheckM Unit := do
  let out ← wf root #["pins", dir.toString]
  let wantCode := if reason.isSome then status else 0
  let wantErr := match reason with
    | some r => s!"workflow pins: {r}\n"
    | none => ""
  expect name
    (out.exitCode == wantCode && out.stdout.isEmpty && out.stderr == wantErr && noPanic out)
    (s!"exit {out.exitCode}, want {wantCode}; stdout {repr (clip out.stdout)}; " ++
      s!"stderr {repr (clip out.stderr)}, want {repr wantErr}")

def refused (rule : String) : Option String := some ("refused " ++ rule)

/-- A copy of the workflows with `file` rewritten by `mutate`; a mutation whose anchor is missing
fails the case. -/
def mutated (root tmp : FilePath) (name file : String) (mutate : String → Option String)
    (reason : Option String) : CheckM Unit := do
  let dir ← bundle root tmp name
  let path := dir / ".github" / "workflows" / file
  match mutate (← IO.FS.readFile path) with
  | none => expect name false "mutation anchor missing"
  | some text =>
    IO.FS.writeFile path text
    check root dir name reason

/-- A copy of the workflows with `file` rewritten by `mutate`, which must stay accepted. -/
def kept (root tmp : FilePath) (name file : String) (mutate : String → Option String) : CheckM Unit :=
  mutated root tmp name file mutate none

/-- A copy of the workflows plus the file `file` holding `text`. -/
def added (root tmp : FilePath) (name file text : String) (reason : Option String) :
    CheckM Unit := do
  let dir ← bundle root tmp name
  IO.FS.writeFile (dir / ".github" / "workflows" / file) text
  check root dir name reason

/-! ## The mint step that the pins admit nowhere else -/

def mint : String :=
  "jobs:\n  check:\n    environment: trusted\n    steps:\n" ++
  "      - uses: actions/create-github-app-token@64ab729a6294000f5aa4a4bc0b73d1f32bc45510\n" ++
  "        with:\n          permission-contents: read\n"

def mintCases : List (String × String × String) :=
  [ ("mint-extra-plain", mint, "mint.inventory"),
    ("mint-step-shape", mint.replace "      - uses:" "      - id: {}\n        uses:", "mint.shape"),
    ("mint-outside-trusted", mint.replace "    environment: trusted\n" "", "mint.authority"),
    ("mint-floating", mint.replace "@64ab729a6294000f5aa4a4bc0b73d1f32bc45510" "@v1", "mint.authority"),
    ("mint-extra-scope",
      mint.replace "          permission-contents:" "          owner: other\n          permission-contents:",
      "mint.authority"),
    ("mint-permission-outside",
      mint.replace "        with:" "        env:\n          permission-contents: write\n        with:",
      "mint.authority"),
    ("mint-no-permission", mint.replace "          permission-contents: read" "          app-id: app",
      "mint.authority"),
    ("mint-wrong-type", mint.replace "          permission-contents: read" "          permission-contents: {}",
      "mint.authority"),
    ("mint-unsupported-permission", mint.replace "permission-contents: read" "permission-issues: write",
      "mint.authority"),
    ("mint-administration", mint.replace "permission-contents: read" "permission-administration: read",
      "mint.authority"),
    ("mint-administration-write", mint.replace "permission-contents: read" "permission-administration: write",
      "mint.authority") ]

def closedMints : List (String × String) :=
  [ ("root-env", "env:\n  INPUT_PERMISSION_ADMINISTRATION: write\n" ++ mint),
    ("job-env", mint.replace "    environment:"
      "    env:\n      INPUT_PERMISSION_ADMINISTRATION: write\n    environment:"),
    ("step-env", mint.replace "        with:"
      "        env:\n          INPUT_PERMISSION_ADMINISTRATION: write\n        with:"),
    ("earlier-env-file", mint.replace "      - uses:"
      ("      - run: echo \"INPUT_PERMISSION_ADMINISTRATION=write\" >> \"$GITHUB_ENV\"\n      - uses:")),
    ("underscore-with", mint.replace "        with:" "        with:\n          permission_administration: write") ]

/-- The landing workflow: one change each, every one refused as `mint.land`. -/
def landPublish : List (String × String × String) :=
  [ ("scope", "permission-workflows: write",
      "permission-workflows: write\n          permission-pull-requests: write"),
    ("contents-only", "permission-contents: write\n          permission-workflows: write", "permission-contents: write"),
    ("repository", "permission-contents: write", "permission-contents: write\n          owner: kitimark"),
    ("unguarded-mint", "if: steps.prepare.outputs.push == 'true'", "if: always()"),
    ("trust", "environment: trusted", "environment: untrusted"),
    ("key", "secrets.PR_UPDATER_APP_KEY", "secrets.OTHER_APP_KEY"),
    ("consumer", "LAND_PUSH_TOKEN:", "GH_APP_TOKEN:"),
    ("checkout", "persist-credentials: false", "persist-credentials: true"),
    ("root-env", "permissions: {}", "env:\n  INPUT_PERMISSION_ADMINISTRATION: write\npermissions: {}"),
    ("issue-read-only", "      issues: write", "      issues: read"),
    ("issue-write-outside-job", "permissions: {}", "permissions:\n  issues: write"),
    ("issue-write-on-app", "permission-contents: write",
      "permission-contents: write\n          permission-issues: write"),
    ("report-on-success", "if: failure() && !cancelled()", "if: always()"),
    ("report-token", "GH_TOKEN: ${{ github.token }}\n          MINT_OUTCOME",
      "GH_TOKEN: ${{ steps.app.outputs.token }}\n          MINT_OUTCOME"),
    ("merge-identity",
      "GH_TOKEN: ${{ github.token }}\n        run: python3 -IB .github/scripts/land-command/land.py merge",
      "GH_TOKEN: ${{ steps.app.outputs.token }}\n        run: python3 -IB .github/scripts/land-command/land.py merge"),
    ("label-environment", "  mark:\n", "  mark:\n    environment: trusted\n"),
    ("label-queue", "  mark:\n", "  mark:\n    concurrency: land-owner-commands\n"),
    ("label-permission", "      contents: read\n      pull-requests: write",
      "      contents: write\n      pull-requests: write"),
    ("label-blocks-land", "  land:\n", "  land:\n    needs: mark\n"),
    ("unmark-early", "needs: [mark, land]", "needs: [mark]"),
    ("unmark-only-on-success", "always() && github.repository", "github.repository"),
    ("hold-trigger", "github.event.comment.body, '/hold')", "github.event.comment.body, 'hold')"),
    ("label-phase", "label.py hold", "label.py unmark"),
    ("turn-label-stops-land", "        continue-on-error: true\n        timeout-minutes: 1\n", "        timeout-minutes: 1\n"),
    ("turn-label-unbounded", "        timeout-minutes: 1\n", ""),
    ("turn-label-token", "GH_TOKEN: ${{ github.token }}\n        run: python3 -IB .github/scripts/land-command/label.py now",
      "GH_TOKEN: ${{ secrets.PR_UPDATER_APP_KEY }}\n        run: python3 -IB .github/scripts/land-command/label.py now"),
    ("conflict-output", "steps.prepare.outputs.conflict", "steps.prepare.outputs.push"),
    ("conflict-source", "needs.land.outputs.conflict", "github.event.comment.body") ]

/-! ## The CI workflow -/

def ciTypes : String := "[opened, synchronize, reopened]"
def ciPush : String := "  push:\n    branches: [main]\n"
def ciPr : String := "  pull_request:\n    types: " ++ ciTypes ++ "\n"
def ciDispatch : String := "  workflow_dispatch:\n"
def ciOn : String := "on:\n" ++ ciPush ++ ciPr ++ ciDispatch

def activities : List String := ["opened", "synchronize", "reopened"]

/-- Each change of the `on:` block that `ci.trigger` refuses. -/
def triggerMutations : List (String × String) :=
  [ ("label-only", ciOn.replace ciTypes "[labeled, unlabeled]"),
    ("labels-restored", ciOn.replace ciTypes "[opened, synchronize, reopened, labeled, unlabeled]"),
    ("on-absent", ""), ("on-empty", "on: {}\n"),
    ("on-scalar", "on: push\n"), ("on-sequence", "on: [push, pull_request]\n"),
    ("on-sequence-dispatch", "on: [push, pull_request, workflow_dispatch]\n"),
    ("push-absent", "on:\n" ++ ciPr ++ ciDispatch), ("pr-absent", "on:\n" ++ ciPush ++ ciDispatch),
    ("dispatch-absent", "on:\n" ++ ciPush ++ ciPr),
    ("dispatch-empty-map", ciOn.replace "  workflow_dispatch:\n" "  workflow_dispatch: {}\n"),
    ("dispatch-scalar", ciOn.replace "  workflow_dispatch:\n" "  workflow_dispatch: main\n"),
    ("dispatch-inputs", ciOn ++ "    inputs:\n      ref:\n        type: string\n"),
    ("dispatch-branches", ciOn ++ "    branches: [main]\n"),
    ("wrong-main", ciOn.replace "[main]" "[other]"),
    ("main-absent", ciOn.replace "[main]" "[]"),
    ("extra-branch", ciOn.replace "[main]" "[main, other]"),
    ("branch-scalar", ciOn.replace "[main]" "main"),
    ("push-default", ciOn.replace ciPush "  push:\n"),
    ("pr-default", ciOn.replace ciPr "  pull_request:\n"),
    ("pr-empty", ciOn.replace ciPr "  pull_request: {}\n"),
    ("pr-scalar", ciOn.replace ciPr "  pull_request: opened\n"),
    ("pr-sequence", ciOn.replace ciPr "  pull_request: [opened]\n"),
    ("extra-event", ciOn ++ "  merge_group:\n"),
    ("extra-schedule", ciOn ++ "  schedule:\n    - cron: '0 0 * * *'\n") ] ++
  activities.map (fun a =>
    ("missing-" ++ a, ciOn.replace ciTypes ("[" ++ ", ".intercalate (activities.filter (· != a)) ++ "]"))) ++
  [ ("types-empty", ciOn.replace ciTypes "[]"),
    ("types-scalar", ciOn.replace ciTypes "opened"),
    ("types-map", ciOn.replace ciTypes "{}"),
    ("types-nontext", ciOn.replace ciTypes
      "\n      - opened\n      - synchronize\n      - reopened\n      - other: value"),
    ("types-duplicate", ciOn.replace ciTypes "[opened, opened, reopened]"),
    ("types-extra", ciOn.replace ciTypes "[opened, synchronize, reopened, edited]") ]

/-- The filter keys that the `push` and `pull_request` triggers must not carry. -/
def triggerFilters : List (String × List String) :=
  [ ("push", ["paths", "paths-ignore", "branches-ignore", "tags", "tags-ignore"]),
    ("pull_request", ["paths", "paths-ignore", "branches", "branches-ignore"]) ]

def laneStep : String :=
  "      - name: Lane ${{ matrix.lane }}\n        run: .github/scripts/ci-lane.sh \"$LANE\"\n"
def buildStep : String :=
  "      - name: Build the gate once, and pack the tree\n        run: .github/scripts/ci-lane.sh build\n"
def selectStep : String :=
  "      - name: Choose the lanes by main's table, before any code of the pull request runs\n" ++
  "        id: select\n        run: .github/scripts/ci-lane.sh select\n"

def mainDispatch : String := "(github.event_name == 'workflow_dispatch' && github.ref == 'refs/heads/main')"
def ciIf : String :=
  "    if: >-\n      github.event_name == 'push' ||\n      " ++ mainDispatch ++ " ||\n" ++
  "      github.event_name == 'pull_request'\n"

def buildEnv : String := "    env:\n      LAKE_NO_CACHE: '1'\n    outputs:\n"
def laneEnv : String :=
  "    env:\n      LAKE_NO_CACHE: '1'\n      LANE: ${{ matrix.lane }}\n      MITOS_BUILD_ATTEMPT: ${{ needs.build.outputs.attempt }}\n"

/-- The name, the key and the value of each change to an environment or a step's control. -/
def envChanges (indent : String) : List (String × String × String) :=
  [ ("bash-hook", "env",
      "\n" ++ indent ++ "BASH_ENV: $(printf 'exit 0\\n' > /tmp/workflow-pin-hook)/tmp/workflow-pin-hook"),
    ("node-options", "env", "\n" ++ indent ++ "NODE_OPTIONS: --require=/tmp/hook"),
    ("harmless", "env", "\n" ++ indent ++ "DATA: harmless"),
    ("empty", "env", "{}"),
    ("case", "EnV", "\n" ++ indent ++ "DATA: harmless") ]

/-! ## The nightly workflow -/

def guard : String := "if [ -f core/Mitos/Proofs/Resolver.lean ]; then"
def judged : String := "        run: lake exe mitos-gate core --paranoid\n"
def skipped : String :=
  "        run: |\n          " ++ guard ++ "\n            lake exe mitos-gate core --paranoid\n" ++
  "          else\n            echo \"No implementation yet (core/Mitos/Proofs/Resolver.lean); Challenge not judged.\"\n" ++
  "          fi\n"
def comparatorName : String := "Core implementation proves the approved Challenge (paranoid)"
def judge : String := "      - name: " ++ comparatorName ++ "\n" ++ judged
def canary : String := "          lake exe mitos-gate core\n"
def canaryHead : String := "        shell: bash\n        run: |\n          set -euo pipefail\n          trap"

def judgeMutations : List (String × String) :=
  [ ("file-guard", judge.replace judged skipped),
    ("one-line-guard", (judge.replace "run: " ("run: " ++ guard ++ " ")).replace "--paranoid" "--paranoid; fi"),
    ("missing", ""),
    ("if", judge.replace judged
      ("        if: hashFiles('core/Mitos/Proofs/Resolver.lean') != ''\n" ++ judged)),
    ("continue", judge ++ "        continue-on-error: true\n"),
    ("masked", judge.replace "--paranoid" "--paranoid || true"),
    ("not-paranoid", judge.replace " --paranoid" ""),
    ("shell", judge ++ "        shell: bash -c true {0}\n"),
    ("directory", judge ++ "        working-directory: eval\n"),
    ("env", judge ++ "        env:\n          BASH_ENV: /tmp/hook\n") ]

def canaryMutations : List (String × String × String) :=
  [ ("file-guard", canary, "          " ++ guard ++ " lake exe mitos-gate core; fi\n"),
    ("block-guard", canary, "          " ++ guard ++ "\n  " ++ canary ++ "          fi\n"),
    ("early-exit", canary, "          [ -f core/Mitos/Proofs/Resolver.lean ] || exit 0\n" ++ canary),
    ("masked", canary, canary.replace "core\n" "core || true\n"),
    ("missing", canary, ""),
    ("no-errexit", "          set -euo pipefail\n          trap", "          set -uo pipefail\n          trap"),
    ("trap", "tripwires).\\n\" \"$VERSION\"", "tripwires).\\n\"; exit 0 #\"$VERSION\""),
    ("shell", canaryHead, canaryHead.replace "shell: bash" "shell: sh"),
    ("if", canaryHead,
      "        if: hashFiles('core/Mitos/Proofs/Resolver.lean') != ''\n" ++ canaryHead),
    ("continue", canaryHead, "        continue-on-error: true\n" ++ canaryHead) ]

/-! ## The ci.yml cases -/

def ciCases (root tmp : FilePath) : CheckM Unit := do
  let m := mutated root tmp
  let k := kept root tmp
  for (name, trigger) in triggerMutations do
    m ("ci-trigger-" ++ name) "ci.yml" (change · ciOn trigger) (refused "ci.trigger")
  for (event, keys) in triggerFilters do
    for key in keys do
      let head := "  " ++ event ++ ":\n"
      m ("ci-trigger-" ++ event ++ "-" ++ key) "ci.yml"
        (change · ciOn (change ciOn head (head ++ "    " ++ key ++ ": [never-match]\n")).get!)
        (refused "ci.trigger")
  k "safe-ci-trigger-activity-order" "ci.yml"
    (change · ciTypes "[reopened, synchronize, opened]")
  k "safe-ci-trigger-map-order" "ci.yml" (change · ciOn ("on:\n" ++ ciDispatch ++ ciPr ++ ciPush))

  for (stepName, step) in [("build", buildStep), ("lane", laneStep), ("select", selectStep)] do
    let sched := refused "ci.schedule"
    m s!"ci-{stepName}-duplicate" "ci.yml" (change · step (step ++ step))
      (if stepName == "select" then refused "mint.shape" else sched)
    m s!"ci-{stepName}-missing" "ci.yml" (change · step "") sched
    m s!"ci-{stepName}-skipped" "ci.yml"
      (change · step (step.replace "        run:" "        if: false\n        run:")) sched
    m s!"ci-{stepName}-masked" "ci.yml" (change · step (dropEnd step 1 ++ " || true\n")) sched
    m s!"ci-{stepName}-continue" "ci.yml" (change · step (step ++ "        continue-on-error: true\n")) sched
  let sched := refused "ci.schedule"
  m "native-shadow-download" "ci.yml"
    (change · "path: lean-test-logs" "path: gate-test-logs") sched
  m "native-merged" "ci.yml" (change · "merge-multiple: false" "merge-multiple: true") sched
  m "native-artifact-skipped" "ci.yml" (change · "pattern: gate-tests-*" "pattern: gate-tests-0") sched
  m "native-wrong-destination" "ci.yml" (change · "path: gate-test-logs" "path: other-logs") sched
  m "ci-lane-other-lane" "ci.yml" (change · laneStep (laneStep.replace "\"$LANE\"" "core")) sched
  m "ci-select-after-build" "ci.yml" (change · (selectStep ++ buildStep) (buildStep ++ selectStep)) sched
  m "ci-select-other-id" "ci.yml" (change · selectStep (selectStep.replace "id: select" "id: choose")) sched
  m "ci-select-without-id" "ci.yml" (change · selectStep (selectStep.replace "        id: select\n" "")) sched
  m "ci-select-other-verb" "ci.yml"
    (change · selectStep (selectStep.replace "ci-lane.sh select" "ci-lane.sh rules")) sched
  k "safe-ci-select-name" "ci.yml"
    (change · selectStep (selectStep.replace "Choose the lanes by main's table, before any code of the pull request runs"
      "A harmless name"))
  k "safe-ci-select-key-order" "ci.yml"
    (change · selectStep "      - run: .github/scripts/ci-lane.sh select\n        id: select\n        name: A harmless name\n")
  for (name, replacement) in
      [ ("false", "    if: false\n"), ("absent", ""), ("map", "    if:\n      nested: false\n"),
        ("or", ciIf.replace "github.event_name == 'pull_request'" "github.event_name == 'pull_request' || true"),
        ("dispatch-any-ref", ciIf.replace mainDispatch "github.event_name == 'workflow_dispatch'"),
        ("dispatch-other-ref", ciIf.replace "'refs/heads/main'" "'refs/heads/other'"),
        ("dispatch-ref-or", ciIf.replace "'workflow_dispatch' &&" "'workflow_dispatch' ||"),
        ("dispatch-dropped", ciIf.replace ("      " ++ mainDispatch ++ " ||\n") "") ] do
    m ("ci-job-if-" ++ name) "ci.yml" (change · ciIf replacement) sched
  for job in ["build", "lane"] do
    for (key, value) in [("continue-on-error", "true"),
        ("defaults", "\n      run:\n        shell: true {0}"), ("container", "alpine"), ("DEFAULTS", "{}")] do
      m s!"ci-{job}-{key}" "ci.yml"
        (change · s!"  {job}:\n" s!"  {job}:\n    {key}: {value}\n") sched
  m "ci-build-strategy" "ci.yml"
    (change · "  build:\n" "  build:\n    strategy:\n      matrix:\n        skip: [true]\n") sched
  let laneIf := "    if: needs.build.outputs.lanes != '[]'\n"
  for (name, replacement) in
      [ ("absent", ""), ("false", "    if: false\n"), ("always", "    if: always()\n"),
        ("wider", "    if: needs.build.outputs.lanes != '[]' || true\n"),
        ("other-text", "    if: needs.build.outputs.lanes != '[ ]'\n"),
        ("other-output", laneIf.replace "outputs.lanes" "outputs.other"),
        ("map", "    if:\n      nested: false\n") ] do
    m ("ci-lane-if-" ++ name) "ci.yml" (change · laneIf replacement) sched
  let outputsText := "    outputs:\n      lanes: ${{ steps.select.outputs.lanes }}\n      attempt: ${{ github.run_attempt }}\n"
  m "ci-lane-wrong-attempt" "ci.yml"
    (change · laneEnv (laneEnv.replace "needs.build.outputs.attempt" "github.run_attempt")) sched
  for (name, replacement) in
      [ ("absent", ""), ("other-step", outputsText.replace "steps.select" "steps.build"),
        ("stale-attempt", outputsText.replace "${{ github.run_attempt }}" "1"),
        ("other-name", outputsText.replace "outputs.lanes" "outputs.other"),
        ("constant", outputsText.replace "${{ steps.select.outputs.lanes }}" "[]"),
        ("extra", outputsText ++ "      more: ${{ steps.select.outputs.lanes }}\n") ] do
    m ("ci-build-outputs-" ++ name) "ci.yml" (change · outputsText replacement) sched
  for (name, needs) in [("other", "    needs: [build, rules]\n"), ("absent", ""), ("list", "    needs: [rules]\n")] do
    m ("ci-lane-needs-" ++ name) "ci.yml" (change · "    needs: build\n" needs) sched
  let matrixLine := "        lane: ${{ fromJSON(needs.build.outputs.lanes) }}\n"
  for (name, replacement) in
      [ ("list", "        lane: [core, eval]\n"),
        ("core-only", "        lane: ${{ fromJSON('[\"core\"]') }}\n"),
        ("other-output", matrixLine.replace "outputs.lanes" "outputs.other"),
        ("other-job", matrixLine.replace "needs.build" "needs.rules"),
        ("plain-text", "        lane: needs.build.outputs.lanes\n"),
        ("absent", "") ] do
    m ("ci-lane-matrix-" ++ name) "ci.yml" (change · matrixLine replacement) sched
  m "ci-lane-matrix-exclude" "ci.yml"
    (change · "      matrix:\n        lane:" "      matrix:\n        exclude:\n          - lane: core\n        lane:") sched
  m "ci-lane-matrix-include" "ci.yml"
    (change · "      matrix:\n        lane:" "      matrix:\n        include:\n          - lane: core\n        lane:") sched
  for key in ["defaults", "DeFaUlTs"] do
    m ("ci-global-" ++ key) "ci.yml"
      (change · "permissions: {}" (key ++ ":\n  run:\n    shell: true {0}\npermissions: {}")) sched

  -- an environment inherited by every job, or set on a job or a step
  for (name, key, value) in envChanges "  " do
    m ("ci-inherited-env-" ++ name) "ci.yml"
      (change · "permissions: {}" (key ++ ": " ++ value ++ "\npermissions: {}")) sched
    for (job, env) in [("build", buildEnv), ("lane", laneEnv)] do
      let mut_ : String → Option String :=
        if name == "empty" then
          (change · env (if env == buildEnv then "    env: {}\n" ++ "    outputs:\n" else "    env: {}\n"))
        else if name == "case" then (change · env (env.replace "    env:\n" "    EnV:\n"))
        else (change · env (env.replace "      LAKE_NO_CACHE: '1'\n"
          ("      LAKE_NO_CACHE: '1'" ++ value.replace "\n  " "\n      " ++ "\n")))
      m s!"ci-{job}-env-{name}" "ci.yml" mut_ sched
  for (job, env) in [("build", buildEnv), ("lane", laneEnv)] do
    m s!"ci-{job}-env-missing" "ci.yml"
      (change · env (env.replace "    env:\n      LAKE_NO_CACHE: '1'\n"
        (if env == buildEnv then "" else "    env:\n"))) sched
    m s!"ci-{job}-env-zero" "ci.yml"
      (change · env (env.replace "LAKE_NO_CACHE: '1'" "LAKE_NO_CACHE: '0'")) sched
  for (stepName, step) in [("build", buildStep), ("lane", laneStep)] do
    for (name, key, value) in envChanges "          " do
      m s!"ci-{stepName}-step-env-{name}" "ci.yml"
        (change · step (step.replace "        run:" ("        " ++ key ++ ": " ++ value ++ "\n        run:"))) sched
  m "ci-step-unknown-control" "ci.yml"
    (change · buildStep (buildStep.replace "        run:" "        unknown-control: true\n        run:")) sched
  m "ci-step-name-shape" "ci.yml"
    (change · buildStep (buildStep.replace "name: Build the gate once, and pack the tree"
      "name:\n          nested: Build the gate once, and pack the tree")) sched
  k "safe-ci-step-name" "ci.yml"
    (change · laneStep (laneStep.replace "Lane ${{ matrix.lane }}" "A harmless lane name"))
  k "safe-ci-step-order" "ci.yml"
    (change · buildStep "      - run: .github/scripts/ci-lane.sh build\n        name: Build the gate once, and pack the tree\n")
  for job in ["build", "lane"] do
    m s!"ci-{job}-steps-absent" "ci.yml" (removeSteps · job) (refused "ci.steps")
    m s!"ci-{job}-steps-and-trigger-absent" "ci.yml"
      (fun s => (removeSteps s job).bind (change · ciOn "")) (refused "ci.steps")

/-! ## The remaining workflows -/

def otherCases (root tmp : FilePath) : CheckM Unit := do
  let m := mutated root tmp
  let k := kept root tmp
  let judgeRule := "nightly.comparator"
  for (name, replacement) in judgeMutations do
    m (judgeRule ++ "-" ++ name) "nightly.yml" (change · judge replacement) (refused judgeRule)
  k ("safe-" ++ judgeRule ++ "-name") "nightly.yml" (change · judge ("      - name: Judge\n" ++ judged))
  k ("safe-" ++ judgeRule ++ "-shell") "nightly.yml" (change · judge (judge ++ "        shell: bash\n"))
  for (name, old, replacement) in canaryMutations do
    m ("nightly.canary-" ++ name) "nightly.yml" (change · old replacement) (refused "nightly.canary")
  k "safe-nightly.canary-later-line" "nightly.yml"
    (change · (canary ++ "          lake exe mitos-gate accept --all --judge\n") (canary ++ "          true\n"))
  m "owner-ping-drift" "owner-ping.yml"
    (change · "name: Comment with the first line of the latest catch-up" "name: different" 1)
    (refused "owner-ping.steps")
  m "owner-ping-anchor" "owner-ping.yml"
    (change · "      - name: Comment" "      - &ping\n        name: Comment") (some "reader-refusal")
  k "bench-comment" "bench.yml" (fun s => some ("# harmless comment\n" ++ s))
  for (name, before, after) in [
      ("event", "[created]", "[created, edited]"),
      ("owner", "31288625", "31288626"),
      ("source", "ref: ${{ github.sha }}", "ref: ${{ github.event.issue.number }}"),
      ("persist", "persist-credentials: false", "persist-credentials: true"),
      ("worker-write", "contents: read", "contents: write"),
      ("publisher-write", "pull-requests: write", "pull-requests: write\n      checks: write"),
      ("publisher-issues", "pull-requests: write", "pull-requests: write\n      issues: write"),
      ("publisher-read", "pull-requests: write", "pull-requests: read"),
      ("failure-status", "exit \"$status\"", "exit 0"),
      ("raw-output", " >/dev/null 2>&1", ""),
      ("publisher-branch", "BENCH_BASE: ${{ github.sha }}", "BENCH_BASE: ${{ github.ref }}"),
      ("app-key", "GH_TOKEN: ${{ github.token }}", "GH_TOKEN: ${{ secrets.PR_UPDATER_APP_KEY }}"),
      ("retry", "github.run_attempt == 1", "github.run_attempt >= 1"),
      ("queue", "group: bench-sample", "group: land-owner-commands"),
      ("limit", "timeout-minutes: 90", "timeout-minutes: 91"),
      ("recheck", "dispatch.py recheck", "dispatch.py filter"),
      ("workload", "--profile sample", "--profile full"),
      ("bundle", "/bench.json", "/**"),
      ("digest", "needs.measure.outputs.digest", "needs.measure.outputs.head"),
      ("mutable-upload", "ea165f8d65b6e75b540449e92b4886f43607fa02", "v4")] do
    m ("bench-" ++ name) "bench.yml" (change · before after) (refused "bench")
  k "safe-comment" "land-command.yml" (fun s => some ("# harmless comment\n" ++ s))
  k "safe-quoted-value" "land-command.yml" (change · "    timeout-minutes: 45" "    timeout-minutes: '45'")
  let sentinel := tmp / "must-not-execute"
  k "safe-log-data" "ci.yml"
    (change · "name: Build the gate once, and pack the tree" s!"name: \"##[error]data $(touch {sentinel.toString})\"")
  expect "safe-log-data: a workflow scalar is data, never run" (!(← sentinel.pathExists))
    s!"{sentinel} was created"
  for (name, before, after) in landPublish do
    m ("land-publish-" ++ name) "land-command.yml" (change · before after) (refused "mint.land")

/-! ## The cleanup step of the setup action -/

def cleanupName : String := "Drop restored cheat and mutant logs"
def cleanupRun : String := "rm -rf .lake/cheats .lake/mutants"
def cleanupStep : String :=
  s!"    - name: {cleanupName}\n      if: always()\n      shell: bash\n      run: {cleanupRun}\n"
def predecessorName : String := "Unpack the tree"

/-- The step index in `path`, which ends `.steps[<n>].name`. -/
def stepIndex (path : String) : Option Nat :=
  if !path.endsWith "].name" then none else
    let r := dropEnd path 6
    let digits := String.ofList (r.toList.reverse.takeWhile Char.isDigit).reverse
    if digits.isEmpty || !(dropEnd r digits.length).endsWith ".steps[" then none else digits.toNat?

/-- What `$(workflow get file selector)` gives: its output without trailing newlines, whatever the
exit code. -/
def getText (root file : FilePath) (selector : String) : IO String := do
  return Workspace.chomp (← wf root #["get", file.toString, selector]).stdout

/-- The cleanup step of `file` is the only one of its name, runs `always()`, follows
`Unpack the tree`, and has a command. The command, or the first thing that is wrong. -/
def selectorStage (root file : FilePath) : IO (Except String String) := do
  let sel := s!"runs.steps[name={cleanupName}]"
  if (← getText root file (sel ++ ".name")) != cleanupName then return .error "needs one cleanup"
  if (← getText root file (sel ++ ".if")) != "always()" then
    return .error "skips cleanup after failure or cancellation"
  let each ← wf root #["each", file.toString, sel ++ ".name"]
  if each.exitCode != 0 then return .error s!"workflow each exited {each.exitCode}"
  let some index := stepIndex ((Workspace.chomp each.stdout).splitOn "\t").head!
    | return .error "has no cleanup index"
  if index == 0 then return .error "cleanup has no predecessor"
  if (← getText root file s!"runs.steps[{index - 1}].name") != predecessorName then
    return .error "cleanup is not immediately after restore/setup"
  let get ← wf root #["get", file.toString, sel ++ ".run"]
  let command := Workspace.chomp get.stdout
  if get.exitCode != 0 || command.isEmpty then return .error "has no cleanup command"
  return .ok command

/-- `.github/scripts/cache-logs.test.sh` on `command`, which it runs in three scenarios. -/
def scenarios (root tmp file : FilePath) (tag command : String) : IO IO.Process.Output := do
  let script := tmp / s!"clear-{tag}.sh"
  IO.FS.writeFile script (command ++ "\n")
  Workspace.runProc (root / ".github" / "scripts" / "cache-logs.test.sh").toString
    #[file.fileName.getD "", "setup", script.toString] (some root) (timeoutMs := some 120000)

/-- The seven changes of the cleanup step, each with the fragment of the first refusal. -/
def cleanupMutations : List (String × String × String) :=
  [ ("missing", "", "needs one cleanup"),
    ("condition", cleanupStep.replace "always()" "success()", "skips cleanup after failure or cancellation"),
    ("moved", "    - run: echo intervening\n      shell: bash\n\n" ++ cleanupStep,
      "cleanup is not immediately after restore/setup"),
    ("duplicated", cleanupStep ++ "\n" ++ cleanupStep, "needs one cleanup"),
    ("no-run", cleanupStep.replace s!"      run: {cleanupRun}\n" "", "has no cleanup command"),
    ("retains-logs", cleanupStep.replace cleanupRun "true", "/restored-cache retains restored logs"),
    ("removes-build", cleanupStep.replace cleanupRun "rm -rf .lake core/.lake",
      "/restored-cache removed build cache") ]

def cacheLogs (root tmp : FilePath) : CheckM Unit := do
  let action := root / ".github" / "actions" / "setup" / "action.yml"
  match ← selectorStage root action with
  | .error e => expect "cache-logs: the setup action's cleanup is immediate and unconditional" false e
  | .ok command =>
    expect "cache-logs: the setup action's cleanup is immediate and unconditional" true
    let out ← scenarios root tmp action "live" command
    expect "cache-logs: the cleanup command passes its three scenarios"
      (out.exitCode == 0 && out.stderr.isEmpty && noPanic out &&
        ["restored-cache", "success", "cold-cache"].all fun s =>
          Workspace.has out.stdout s!"action.yml/setup/{s}\n")
      s!"exit {out.exitCode}, stdout {repr (clip out.stdout)}, stderr {repr (clip out.stderr)}"
  let source ← IO.FS.readFile action
  let parts := source.splitOn cleanupStep
  if parts.length != 2 then
    expect "cache-logs: the cleanup step occurs once in the setup action" false s!"{parts.length - 1} times"
    return
  for (mutation, replacement, why) in cleanupMutations do
    let file := tmp / s!"setup-{mutation}.yml"
    IO.FS.writeFile file (parts[0]! ++ replacement ++ parts[1]!)
    let parsed ← wf root #["parse", file.toString]
    let name := s!"cache-logs rejects setup/{mutation}"
    unless parsed.exitCode == 0 && noPanic parsed do
      expect name false s!"parse exited {parsed.exitCode}: {clip parsed.stderr}"
      continue
    let refusal ← match ← selectorStage root file with
      | .error e => pure e
      | .ok command =>
        let out ← scenarios root tmp file mutation command
        pure (if out.exitCode == 0 then "" else "FAIL " ++ out.stderr)
    expect name (Workspace.has refusal why) s!"refused with {repr (clip refusal)}, want {repr why}"

def run (ctx : Context) : CheckM Unit := do
  let root := ctx.root
  IO.FS.withTempDir fun tmp => do
    check root root "the live workflows are accepted"
    -- the retired landing workflow, under three names and as a display name
    for name in ["land.yml", "land.yaml", "Land.YML"] do
      added root tmp ("retired-" ++ name) name "jobs: {}\n" (refused "retired land workflow")
    added root tmp "retired-display-name" "report.yaml"
      "name: \"land\"\npermissions:\n  issues: write\njobs:\n  report:\n    steps:\n      - run: true\n"
      (refused "retired land workflow")
    -- the app-token mint
    for (name, text, rule) in mintCases do
      added root tmp name "extra.yaml" text (refused rule)
    for (name, text) in closedMints do
      added root tmp ("mint-closed-" ++ name) "extra.yml" text (refused "mint.inventory")
    for file in ["ci.yml", "owner-ping.yml"] do
      mutated root tmp ("mint-in-" ++ file) file (fun s => some (s ++ removePrefix mint "jobs:"))
        (refused "mint.inventory")
    added root tmp "mint-retired-updater" "update-prs.yml" mint (refused "mint.inventory")
    added root tmp "safe-nonmint-workflow" "extra.yaml" "jobs:\n  check:\n    steps:\n      - run: true\n" none
    ciCases root tmp
    otherCases root tmp
    -- a required workflow that is missing, a directory where a file is expected, no directory
    for name in ["land-command.yml", "ci.yml", "owner-ping.yml", "nightly.yml", "bench.yml"] do
      let dir ← bundle root tmp ("missing-" ++ name)
      IO.FS.removeFile (dir / ".github" / "workflows" / name)
      check root dir ("missing-" ++ name) (some "required workflow missing") 2
    let io ← bundle root tmp "file-io"
    IO.FS.createDir (io / ".github" / "workflows" / "bad.yaml")
    check root io "file-io" (some "workflow file IO error") 2
    check root (tmp / "absent-##[error]path") "absent-##[error]path" (some "workflow directory IO error") 2
    added root tmp "reader-refusal" "extra.yml" "jobs:\n  bad:\n    steps:\n      - run: *alias\n"
      (some "reader-refusal")
    -- a bad argument list
    for args in [#["pins"], #["pins", root.toString, "extra"]] do
      let out ← wf root args
      expect s!"usage: workflow {" ".intercalate args.toList}"
        (out.exitCode == 2 && out.stdout.isEmpty && noPanic out)
        s!"exit {out.exitCode}, stdout {repr (clip out.stdout)}, stderr {repr (clip out.stderr)}"
    cacheLogs root tmp
    -- the same call again gives the same answer
    for i in [0:25] do
      check root root s!"the live workflows are accepted again, call {i + 2}"

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.WorkflowPins
