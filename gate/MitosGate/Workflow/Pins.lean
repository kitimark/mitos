import MitosGate.Yaml
import MitosGate.Workflow.ProtectionPins
import MitosGate.Workflow.AppTokenPins
import MitosGate.Workflow.LandCommandPins
import MitosGate.Workflow.CiPins
import MitosGate.Workflow.ComparatorPins
import MitosGate.Util

namespace MitosGate.Workflow.Pins

open Yaml PinNode

structure Inputs where
  protection : Doc
  ci : Doc
  land : Doc
  updater : Doc
  record : Doc
  ownerPing : Doc
  nightly : Doc
  otherWorkflows : List Doc

def Inputs.unprivilegedWorkflows (i : Inputs) : List Doc :=
  [i.ci, i.ownerPing, i.nightly] ++ i.otherWorkflows

private def ownerPingOk (d : Doc) : Bool :=
  match seqAt? d [.key "jobs", .key "issue", .key "steps"],
      seqAt? d [.key "jobs", .key "pr", .key "steps"] with
  | some [issue], some [pr] =>
    same issue pr &&
    keysAt d [.key "jobs", .key "issue", .key "steps", .idx 0] ["name", "env", "run"] &&
    (match textAt? d [.key "jobs", .key "issue", .key "steps", .idx 0, .key "run"] with
      | some command => !command.isEmpty
      | none => false) &&
    (match mapAt? d [.key "jobs", .key "issue", .key "steps", .idx 0, .key "env"] with
      | some env => !env.isEmpty
      | none => false)
  | _, _ => false

def holds (i : Inputs) : Prop :=
  LandCommandPins.holds i.land = true ∧ ProtectionPins.holds i.protection ∧
    AppTokenPins.holds i.protection i.updater i.record i.unprivilegedWorkflows ∧
    CiPins.holds i.ci ∧ ownerPingOk i.ownerPing = true ∧ ComparatorPins.holds i.ci i.nightly

def check (i : Inputs) : Except String Unit :=
  if !LandCommandPins.holds i.land then .error "mint.land" else
  match ProtectionPins.check i.protection,
      AppTokenPins.check i.protection i.updater i.record i.unprivilegedWorkflows, CiPins.check i.ci with
  | .error rule, _, _ => .error rule
  | _, .error rule, _ => .error rule
  | _, _, .error rule => .error rule
  | .ok (), .ok (), .ok () =>
    if ownerPingOk i.ownerPing then ComparatorPins.check i.ci i.nightly
    else .error "owner-ping.steps"

theorem check_sound (h : check i = .ok ()) : holds i := by
  unfold check at h
  split at h
  · contradiction
  next good =>
    refine ⟨by simpa using good, ?_⟩
    cases hp : ProtectionPins.check i.protection <;>
      cases hm : AppTokenPins.check i.protection i.updater i.record i.unprivilegedWorkflows <;>
      cases hc : CiPins.check i.ci <;>
      simp_all
    rename_i up um uc
    cases up; cases um; cases uc
    split at h
    · next ho =>
      exact ⟨ProtectionPins.check_sound hp, AppTokenPins.check_sound hm,
        CiPins.check_sound hc, ho, ComparatorPins.check_sound h⟩
    · simp at h

theorem check_no_unprivileged_mint (h : check i = .ok ()) :
    AppTokenPins.mintCount i.unprivilegedWorkflows = 0 :=
  (check_sound h).2.2.1.2.2.2.2.2

private def requiredNames : List String :=
  ["land-command.yml", "land-protection.yml", "ci.yml", "update-prs.yml", "record.yml", "owner-ping.yml", "nightly.yml"]

def run (root : System.FilePath) : IO UInt32 := do
  let directory := root / ".github" / "workflows"
  let entries ← try directory.readDir catch _ =>
    IO.eprintln "workflow pins: workflow directory IO error"
    return 2
  let mut files : List (String × Doc) := []
  for entry in entries.qsort (·.fileName < ·.fileName) do
    if ["land.yml", "land.yaml"].contains entry.fileName.toLower then
      IO.eprintln "workflow pins: refused retired land workflow"
      return 1
    if entry.path.extension == some "yml" || entry.path.extension == some "yaml" then
      let source ← try IO.FS.readFile entry.path catch _ =>
        IO.eprintln "workflow pins: workflow file IO error"
        return 2
      match Yaml.read source with
      | .error _ =>
        IO.eprintln "workflow pins: reader-refusal"
        return 1
      | .ok doc =>
        if textAt? doc [.key "name"] == some "land" then
          IO.eprintln "workflow pins: refused retired land workflow"
          return 1
        files := files ++ [(entry.fileName, doc)]
  if requiredNames.any (fun name => (files.lookup name).isNone) then
    IO.eprintln "workflow pins: required workflow missing"
    return 2
  let some protection := files.lookup "land-protection.yml" | return 2
  let some ci := files.lookup "ci.yml" | return 2
  let some land := files.lookup "land-command.yml" | return 2
  let some updater := files.lookup "update-prs.yml" | return 2
  let some record := files.lookup "record.yml" | return 2
  let some ownerPing := files.lookup "owner-ping.yml" | return 2
  let some nightly := files.lookup "nightly.yml" | return 2
  let inputs : Inputs := ⟨protection, ci, land, updater, record, ownerPing, nightly,
    (files.filter fun entry => !requiredNames.contains entry.1).map Prod.snd⟩
  match check inputs with
  | .ok () => return 0
  | .error rule =>
    IO.eprintln (ciLine ("workflow pins: refused " ++ rule))
    return 1

end MitosGate.Workflow.Pins
