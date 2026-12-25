module

public import MitosGate.Workflow.PinNode
import all MitosGate.Workflow.PinNode

@[expose] public section

namespace MitosGate.Workflow.CiPins

open Yaml PinNode

def buildCommand : String := ".github/scripts/ci-lane.sh build"

def selectCommand : String := ".github/scripts/ci-lane.sh select"

def laneCommand : String := ".github/scripts/ci-lane.sh \"$LANE\""

private def lower (s : String) : String :=
  String.ofList (s.toList.map fun c =>
    if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c)

private def runIs (step : Node) (command : String) : Bool :=
  match step with
  | .map entries => entries.any fun (key, value) => lower key == "run" &&
      match value with | .text text => text == command | _ => false
  | _ => false

private def commandIndices (steps : List Node) (command : String) : List Nat :=
  (steps.zipIdx.filter fun (step, _) => runIs step command).map Prod.snd

/-- A step that always runs its command: only `name`, `run` and `id` keys, all text. An `id` names
the step's outputs and changes nothing about whether or how it runs. -/
private def unconditional (step : Node) : Bool :=
  match step with
  | .map entries =>
    (match step.get? [.key "run"] with | some (.text _) => true | _ => false) &&
    entries.all (fun (key, value) =>
      ["name", "run", "id"].contains key && match value with | .text _ => true | _ => false)
  | _ => false

private def runsOnce (steps : List Node) (command : String) : Bool :=
  match commandIndices steps command with
  | [i] => (steps[i]?).map unconditional |>.getD false
  | _ => false

private def idIs (step : Node) (id : String) : Bool :=
  match step.get? [.key "id"] with | some (.text t) => t == id | _ => false

/-- The build job selects the lanes once, as the step `select`, before it runs any code of the
pull request (the build command compiles it). -/
private def selectsFirst (steps : List Node) : Bool :=
  runsOnce steps selectCommand && runsOnce steps buildCommand &&
  match commandIndices steps selectCommand, commandIndices steps buildCommand with
  | [i], [j] => decide (i < j) && ((steps[i]?).map (idIs · "select") |>.getD false)
  | _, _ => false

def buildPath : List Seg := [.key "jobs", .key "build"]

def lanePath : List Seg := [.key "jobs", .key "lane"]

def conditionPath : List Seg := buildPath ++ [.key "if"]

def condition : String :=
  "github.event_name == 'push' || (github.event_name == 'workflow_dispatch' && github.ref == 'refs/heads/main') || github.event_name == 'pull_request'"

private def approvedCondition (ci : Doc) : Bool :=
  decide (ci.scalarAt? conditionPath = some (.text condition))

def laneEnv : Node := .map [("LAKE_NO_CACHE", .text "1"), ("LANE", .text "${{ matrix.lane }}"),
  ("MITOS_BUILD_ATTEMPT", .text "${{ needs.build.outputs.attempt }}")]

def buildOutputs : Node := .map [("lanes", .text "${{ steps.select.outputs.lanes }}"),
  ("impl_changed", .text "${{ steps.select.outputs.impl_changed }}"),
  ("attempt", .text "${{ github.run_attempt }}")]

def laneCondition : String := "needs.build.outputs.lanes != '[]'"

/-- Keep the wildcard so a surplus shard reaches the verifier instead of being
silently left behind. Download each matching artifact to its own directory. -/
def nativeDownload : Node :=
  .map [("uses", .text "actions/download-artifact@d3f86a106a0bac45b974a628896c90dbdf5c8093"),
    ("with", .map [("pattern", .text "gate-tests-*"), ("merge-multiple", .text "false"),
      ("path", .text "gate-test-logs")])]

def nativeSteps (ci : Doc) : List Node :=
  let steps := (seqAt? ci [.key "jobs", .key "prove", .key "steps"]).getD []
  steps.filter fun step =>
    (match step.get? [.key "with", .key "pattern"] with
      | some (.text "gate-tests-*") => true
      | _ => false) ||
    (match step.get? [.key "with", .key "path"] with
      | some (.text "gate-test-logs") => true
      | _ => false)

def nativeEvidence (ci : Doc) : Bool :=
  match nativeSteps ci with
  | [step] => same step nativeDownload
  | _ => false

theorem nativeEvidence_iff (ci : Doc) :
    nativeEvidence ci = true ↔
      ∃ step, nativeSteps ci = [step] ∧ same step nativeDownload = true := by
  unfold nativeEvidence
  cases nativeSteps ci with
  | nil => simp
  | cons s rest => cases rest <;> simp

private def jobControls (ci : Doc) : Bool :=
  nativeEvidence ci &&
  keysAt ci buildPath
    ["if", "runs-on", "timeout-minutes", "permissions", "env", "outputs", "steps"] &&
  nodeAt ci (buildPath ++ [.key "env"]) (.map [("LAKE_NO_CACHE", .text "1")]) &&
  nodeAt ci (buildPath ++ [.key "outputs"]) buildOutputs &&
  keysAt ci lanePath
    ["needs", "if", "runs-on", "timeout-minutes", "permissions", "strategy", "env", "steps"] &&
  nodeAt ci (lanePath ++ [.key "needs"]) (.text "build") &&
  nodeAt ci (lanePath ++ [.key "if"]) (.text laneCondition) &&
  nodeAt ci (lanePath ++ [.key "env"]) laneEnv &&
  match mapAt? ci [] with
  | some entries => entries.all fun (key, _) => !["defaults", "env"].contains (lower key)
  | none => false

def matrixPath : List Seg := lanePath ++ [.key "strategy", .key "matrix"]

/-- The matrix is exactly the build job's selection. Which lanes that holds is CiSelect's to say
(`CiSelect.select_shared`: a core/ change selects every lane, core's included). -/
def selectedLanes : Node := .text "${{ fromJSON(needs.build.outputs.lanes) }}"

private def selectedMatrix (ci : Doc) : Bool :=
  keysAt ci matrixPath ["lane"] && nodeAt ci (matrixPath ++ [.key "lane"]) selectedLanes

private def prTypes : List String :=
  ["opened", "synchronize", "reopened"]

private def textSequence? : List Node → Option (List String)
  | [] => some []
  | .text value :: rest => (textSequence? rest).map (value :: ·)
  | _ => none

private def exactTextSet (actual expected : List String) : Bool :=
  actual.length == expected.length && expected.all actual.contains

def dispatchPath : List Seg := [.key "on", .key "workflow_dispatch"]

private def approvedTriggers (ci : Doc) : Bool :=
  keysAt ci [.key "on"] ["push", "pull_request", "workflow_dispatch"] &&
  keysAt ci [.key "on", .key "push"] ["branches"] &&
  nodeAt ci [.key "on", .key "push", .key "branches"] (.seq [.text "main"]) &&
  keysAt ci [.key "on", .key "pull_request"] ["types"] &&
  decide (textAt? ci dispatchPath = some "") &&
  match seqAt? ci [.key "on", .key "pull_request", .key "types"] >>= textSequence? with
  | some types => exactTextSet types prTypes
  | none => false

def TriggerCoverage (ci : Doc) : Prop :=
  keysAt ci [.key "on"] ["push", "pull_request", "workflow_dispatch"] = true ∧
  keysAt ci [.key "on", .key "push"] ["branches"] = true ∧
  nodeAt ci [.key "on", .key "push", .key "branches"] (.seq [.text "main"]) = true ∧
  keysAt ci [.key "on", .key "pull_request"] ["types"] = true ∧
  textAt? ci dispatchPath = some "" ∧
  ∃ types : List String,
    seqAt? ci [.key "on", .key "pull_request", .key "types"] =
      some (types.map Node.text) ∧ types.length = 3 ∧
    "opened" ∈ types ∧ "synchronize" ∈ types ∧ "reopened" ∈ types

private theorem textSequence?_sound (h : textSequence? nodes = some types) :
    nodes = types.map Node.text := by
  induction nodes generalizing types with
  | nil => simpa [textSequence?] using h
  | cons node rest ih =>
    cases node with
    | text value =>
      cases hs : textSequence? rest with
      | none => simp [textSequence?, hs] at h
      | some values =>
        simp [textSequence?, hs] at h
        subst types
        simp [ih hs]
    | seq _ => simp [textSequence?] at h
    | map _ => simp [textSequence?] at h

private theorem approvedTriggers_sound (h : approvedTriggers ci = true) :
    TriggerCoverage ci := by
  simp only [approvedTriggers, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ho, hp⟩, hb⟩, hr⟩, hw⟩, ht⟩ := h
  cases hs : seqAt? ci [.key "on", .key "pull_request", .key "types"] with
  | none => simp [hs] at ht
  | some nodes =>
    cases hd : textSequence? nodes with
    | none => simp [hs, hd] at ht
    | some types =>
      refine ⟨ho, hp, hb, hr, hw, types, ?_, ?_⟩
      · simpa [textSequence?_sound hd] using hs
      · simpa [hs, hd, exactTextSet, prTypes] using ht

@[no_expose]
def check (ci : Doc) : Except String Unit :=
  match seqAt? ci (buildPath ++ [.key "steps"]), seqAt? ci (lanePath ++ [.key "steps"]) with
  | some buildSteps, some laneSteps =>
    if !approvedTriggers ci then .error "ci.trigger"
    else if approvedCondition ci && jobControls ci && selectedMatrix ci &&
        selectsFirst buildSteps && runsOnce laneSteps laneCommand then .ok ()
    else .error "ci.schedule"
  | _, _ => .error "ci.steps"

@[no_expose]
def holds (ci : Doc) : Prop :=
  TriggerCoverage ci ∧
  ci.scalarAt? conditionPath = some (.text condition) ∧ jobControls ci = true ∧
  selectedMatrix ci = true ∧
  (∃ steps, seqAt? ci (buildPath ++ [.key "steps"]) = some steps ∧
    selectsFirst steps = true) ∧
  ∃ steps, seqAt? ci (lanePath ++ [.key "steps"]) = some steps ∧
    runsOnce steps laneCommand = true

theorem check_sound (h : check ci = .ok ()) : holds ci := by
  unfold check at h
  cases hb : seqAt? ci (buildPath ++ [.key "steps"]) with
  | none => simp [hb] at h
  | some buildSteps =>
    cases hl : seqAt? ci (lanePath ++ [.key "steps"]) with
    | none => simp [hb, hl] at h
    | some laneSteps =>
      simp only [hb, hl] at h
      split at h
      · contradiction
      · next ht =>
        split at h
        · next hc =>
          simp only [Bool.and_eq_true] at hc
          obtain ⟨⟨⟨⟨hcond, hjob⟩, hmatrix⟩, hbuild⟩, hlane⟩ := hc
          exact ⟨approvedTriggers_sound (by simpa using ht),
            by simpa [approvedCondition] using hcond, hjob, hmatrix,
            ⟨buildSteps, hb, hbuild⟩, laneSteps, hl, hlane⟩
        · contradiction

theorem check_triggers (h : check ci = .ok ()) : TriggerCoverage ci := (check_sound h).1

theorem check_condition (h : check ci = .ok ()) :
    ci.scalarAt? conditionPath = some (.text condition) := (check_sound h).2.1

private def runStep (command : String) : Node := .map [("run", .text command)]

example : runsOnce [runStep laneCommand] laneCommand = true := by decide +kernel
example : runsOnce [.map [("name", .text "Lane ${{ matrix.lane }}"), ("run", .text laneCommand)]]
    laneCommand = true := by decide +kernel
example : runsOnce [runStep laneCommand, runStep laneCommand] laneCommand = false := by
  decide +kernel
example : runsOnce [] laneCommand = false := by decide +kernel
example : runsOnce [.map [("run", .text laneCommand), ("if", .text "false")]] laneCommand =
    false := by decide +kernel
example : runsOnce [.map [("run", .text laneCommand), ("continue-on-error", .text "true")]]
    laneCommand = false := by decide +kernel
example : runsOnce [.map [("run", .text laneCommand), ("env", .map [("BASH_ENV", .text "x")])]]
    laneCommand = false := by decide +kernel
example : runsOnce [runStep (laneCommand ++ " || true")] laneCommand = false := by
  decide +kernel
example : selectsFirst [.map [("id", .text "select"), ("run", .text selectCommand)],
    runStep buildCommand] = true := by decide +kernel
example : selectsFirst [runStep buildCommand,
    .map [("id", .text "select"), ("run", .text selectCommand)]] = false := by decide +kernel
example : selectsFirst [runStep selectCommand, runStep buildCommand] = false := by decide +kernel
example : exactTextSet prTypes prTypes = true := by decide +kernel
example : exactTextSet ["reopened", "synchronize", "opened"]
    prTypes = true := by decide +kernel
example : exactTextSet ["opened", "reopened"] prTypes = false := by
  decide +kernel
example : exactTextSet ["opened", "opened", "reopened"]
    prTypes = false := by decide +kernel
example : textSequence? [.text "opened", .map []] = none := by decide +kernel

end MitosGate.Workflow.CiPins
