module

public import MitosGate.Yaml
public import MitosGate.Workflow.AppTokenPins
public import MitosGate.Workflow.LandCommandPins
public import MitosGate.Workflow.CiPins
public import MitosGate.Workflow.ComparatorPins
public import MitosGate.Util
import all MitosGate.Workflow.AppTokenPins

public section

namespace MitosGate.Workflow.Pins

open Yaml PinNode

structure Inputs where
  ci : Doc
  land : Doc
  nightly : Doc
  canary : Doc
  otherWorkflows : List Doc

def Inputs.unprivilegedWorkflows (i : Inputs) : List Doc :=
  [i.ci, i.nightly, i.canary] ++ i.otherWorkflows

def holds (i : Inputs) : Prop :=
  LandCommandPins.holds i.land = true ∧
    AppTokenPins.holds i.land i.unprivilegedWorkflows ∧
    CiPins.holds i.ci ∧ ComparatorPins.holds i.nightly i.canary

def check (i : Inputs) : Except String Unit :=
  if !LandCommandPins.holds i.land then .error "mint.land" else
  match AppTokenPins.check i.land i.unprivilegedWorkflows, CiPins.check i.ci with
  | .error rule, _ => .error rule
  | _, .error rule => .error rule
  | .ok (), .ok () => ComparatorPins.check i.nightly i.canary

theorem check_sound (h : check i = .ok ()) : holds i := by
  unfold check at h
  split at h
  · contradiction
  next good =>
    refine ⟨by simpa using good, ?_⟩
    cases hm : AppTokenPins.check i.land i.unprivilegedWorkflows <;>
      cases hc : CiPins.check i.ci <;>
      simp_all
    rename_i um uc
    cases um; cases uc
    exact ⟨AppTokenPins.check_sound hm, CiPins.check_sound hc, ComparatorPins.check_sound h⟩

theorem check_no_unprivileged_mint (h : check i = .ok ()) :
    AppTokenPins.mintCount i.unprivilegedWorkflows = 0 :=
  (check_sound h).2.1.2.2.2

private def requiredNames : List String :=
  ["land-command.yml", "ci.yml", "nightly.yml", "canary.yml"]

def run (root : System.FilePath) : IO UInt32 := do
  let directory := root / ".github" / "workflows"
  let entries ← try directory.readDir catch _ =>
    IO.eprintln "workflow pins: workflow directory IO error"
    return 2
  let mut files : List (String × Doc) := []
  for entry in entries.qsort (·.fileName < ·.fileName) do
    if entry.path.extension == some "yml" || entry.path.extension == some "yaml" then
      let source ← try IO.FS.readFile entry.path catch _ =>
        IO.eprintln "workflow pins: workflow file IO error"
        return 2
      match Yaml.read source with
      | .error _ =>
        IO.eprintln "workflow pins: reader-refusal"
        return 1
      | .ok doc =>
        files := files ++ [(entry.fileName, doc)]
  if requiredNames.any (fun name => (files.lookup name).isNone) then
    IO.eprintln "workflow pins: required workflow missing"
    return 2
  let some ci := files.lookup "ci.yml" | return 2
  let some land := files.lookup "land-command.yml" | return 2
  let some nightly := files.lookup "nightly.yml" | return 2
  let some canary := files.lookup "canary.yml" | return 2
  let inputs : Inputs := ⟨ci, land, nightly, canary,
    (files.filter fun entry => !requiredNames.contains entry.1).map Prod.snd⟩
  match check inputs with
  | .ok () => return 0
  | .error rule =>
    IO.eprintln (ciLine ("workflow pins: refused " ++ rule))
    return 1

end MitosGate.Workflow.Pins
