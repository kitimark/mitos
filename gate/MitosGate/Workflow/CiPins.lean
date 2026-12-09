module

public import MitosGate.Workflow.PinNode
import all MitosGate.Workflow.PinNode

@[expose] public section

namespace MitosGate.Workflow.CiPins

open Yaml PinNode

def buildCommand : String := ".github/scripts/ci-lane.sh build"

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

private def unconditional (step : Node) : Bool :=
  match step with
  | .map entries =>
    (match step.get? [.key "run"] with | some (.text _) => true | _ => false) &&
    entries.all (fun (key, value) =>
      ["name", "run"].contains key && match value with | .text _ => true | _ => false)
  | _ => false

private def runsOnce (steps : List Node) (command : String) : Bool :=
  match commandIndices steps command with
  | [i] => (steps[i]?).map unconditional |>.getD false
  | _ => false

def buildPath : List Seg := [.key "jobs", .key "build"]

def lanePath : List Seg := [.key "jobs", .key "lane"]

def conditionPath : List Seg := buildPath ++ [.key "if"]

def condition : String :=
  "github.event_name == 'push' || (github.event_name == 'workflow_dispatch' && github.ref == 'refs/heads/main') || (github.event_name == 'pull_request' &&\n github.event.action != 'labeled' &&\n github.event.action != 'unlabeled')"

private def approvedCondition (ci : Doc) : Bool :=
  decide (ci.scalarAt? conditionPath = some (.text condition))

def laneEnv : Node := .map [("LAKE_NO_CACHE", .text "1"), ("LANE", .text "${{ matrix.lane }}"),
  ("EVENT_NAME", .text "${{ github.event_name }}"), ("BASE_REF", .text "${{ github.base_ref }}")]

private def jobControls (ci : Doc) : Bool :=
  keysAt ci buildPath ["if", "runs-on", "timeout-minutes", "permissions", "env", "steps"] &&
  nodeAt ci (buildPath ++ [.key "env"]) (.map [("LAKE_NO_CACHE", .text "1")]) &&
  keysAt ci lanePath
    ["needs", "runs-on", "timeout-minutes", "permissions", "strategy", "env", "steps"] &&
  nodeAt ci (lanePath ++ [.key "needs"]) (.text "build") &&
  nodeAt ci (lanePath ++ [.key "env"]) laneEnv &&
  match mapAt? ci [] with
  | some entries => entries.all fun (key, _) => !["defaults", "env"].contains (lower key)
  | none => false

def matrixPath : List Seg := lanePath ++ [.key "strategy", .key "matrix"]

private def isCore : Node → Bool
  | .text "core" => true
  | _ => false

private def coreLane (ci : Doc) : Bool :=
  keysAt ci matrixPath ["lane"] &&
  match seqAt? ci (matrixPath ++ [.key "lane"]) with
  | some lanes => lanes.any isCore
  | none => false

private def prTypes : List String :=
  ["opened", "synchronize", "reopened", "labeled", "unlabeled"]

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
      some (types.map Node.text) ∧ types.length = 5 ∧
    "opened" ∈ types ∧ "synchronize" ∈ types ∧ "reopened" ∈ types ∧
    "labeled" ∈ types ∧ "unlabeled" ∈ types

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
    else if approvedCondition ci && jobControls ci && coreLane ci &&
        runsOnce buildSteps buildCommand && runsOnce laneSteps laneCommand then .ok ()
    else .error "ci.schedule"
  | _, _ => .error "ci.steps"

@[no_expose]
def holds (ci : Doc) : Prop :=
  TriggerCoverage ci ∧
  ci.scalarAt? conditionPath = some (.text condition) ∧ jobControls ci = true ∧
  coreLane ci = true ∧
  (∃ steps, seqAt? ci (buildPath ++ [.key "steps"]) = some steps ∧
    runsOnce steps buildCommand = true) ∧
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
          obtain ⟨⟨⟨⟨hcond, hjob⟩, hcore⟩, hbuild⟩, hlane⟩ := hc
          exact ⟨approvedTriggers_sound (by simpa using ht),
            by simpa [approvedCondition] using hcond, hjob, hcore,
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
example : isCore (.text "core") = true := by decide +kernel
example : isCore (.text "eval") = false := by decide +kernel
example : exactTextSet prTypes prTypes = true := by decide +kernel
example : exactTextSet ["unlabeled", "labeled", "reopened", "synchronize", "opened"]
    prTypes = true := by decide +kernel
example : exactTextSet ["opened", "reopened", "labeled", "unlabeled"] prTypes = false := by
  decide +kernel
example : exactTextSet ["opened", "opened", "reopened", "labeled", "unlabeled"]
    prTypes = false := by decide +kernel
example : textSequence? [.text "opened", .map []] = none := by decide +kernel

end MitosGate.Workflow.CiPins
