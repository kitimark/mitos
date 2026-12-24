module

public import Lean.Environment
public import MitosGate.Manifests
public import MitosGate.Util

/-!
# The obligations that the spec declares

A component of `core`'s spec states what it owes as an `Obligation`, one constructor for each
statement, and nothing judges it until the gate has a contract for it. `declared` lists every
`Obligation` that the built spec holds, and `problems` finds the ones that nobody has accounted for.
-/

public section

namespace MitosGate.SpecObligations

open Lean
open System (FilePath)

/-- An obligation that no contract judges yet, with the issue whose work adds the contract. -/
structure Pending where
  obligation : String
  issue      : Nat

/-- What is wrong when the spec's modules declare `declared`, contracts judge `judged` and `pending`
waits. A name that two modules declare is in `declared` twice: a contract judges only one of them. -/
def problems (declared judged : List String) (pending : List Pending) : List String :=
  (declared.filter (declared.count · > 1)).eraseDups.map
    (s!"{·} is declared by more than one spec module, and a contract judges only one of them") ++
  (declared.filter fun o => !judged.contains o && !(pending.map (·.obligation)).contains o).map
    (s!"{·} has no contract: add one to MitosGate.CoreContract, or list it as pending with its issue") ++
  (judged.filter (!declared.contains ·)).map
    (s!"{·} has a contract, but the spec does not declare it") ++
  (pending.filter fun p => !declared.contains p.obligation).map
    (fun p => s!"{p.obligation} is pending (#{p.issue}), but the spec does not declare it") ++
  (pending.filter fun p => judged.contains p.obligation).map
    (fun p => s!"{p.obligation} is pending (#{p.issue}), but a contract judges it: take it off the list")

/-- There is no problem exactly when no two modules declare the same name, the names that they declare
are the ones judged or pending, and nothing is both. -/
theorem problems_eq_nil_iff {declared judged : List String} {pending : List Pending} :
    problems declared judged pending = [] ↔ declared.Nodup ∧
      (∀ o, o ∈ declared ↔ o ∈ judged ∨ o ∈ pending.map (·.obligation)) ∧
      ∀ p ∈ pending, p.obligation ∉ judged := by
  have dups : (declared.filter (declared.count · > 1)).eraseDups = [] ↔ declared.Nodup := by
    rw [List.nodup_iff_count]
    constructor
    · intro h o
      by_cases ho : o ∈ declared
      · refine Decidable.byContradiction fun hc => ?_
        have : o ∈ (declared.filter (declared.count · > 1)).eraseDups := by
          simp only [List.mem_eraseDups, List.mem_filter, decide_eq_true_eq]
          exact ⟨ho, by omega⟩
        simp [h] at this
      · simp [List.count_eq_zero.2 ho]
    · intro h
      have : declared.filter (declared.count · > 1) = [] := by
        simp only [List.filter_eq_nil_iff, decide_eq_true_eq]
        exact fun o _ => by have := h o; omega
      simp [this]
  simp only [problems, List.append_eq_nil_iff, List.map_eq_nil_iff, dups, List.filter_eq_nil_iff,
    List.contains_eq_mem, List.mem_map]
  grind

/-- Whether a constant is an obligation type. The last part of the name decides, so one that is
private, outside the namespace `Mitos` or made by a macro counts too. -/
def isObligation (n : Name) : Bool :=
  match n.eraseMacroScopes with
  | .str _ s => s == "Obligation"
  | _ => false

#guard isObligation `Mitos.Rules.Obligation && isObligation (mkPrivateNameCore `M `Obligation)
#guard isObligation (addMacroScope `M `Mitos.Rules.Obligation 1)
#guard !isObligation `Mitos.Rules.Obligation.rec && !isObligation `Mitos.Rules.Obligations

/-- The constants of a built module, with the ones it does not export. -/
def constants (olean : FilePath) : IO (Array Name) := do
  let parts ← #["server", "private"].filterM fun ext => (olean.addExtension ext).pathExists
  let data ← readModuleDataParts (#[olean] ++ parts.map olean.addExtension)
  return data.flatMap (·.1.constNames)

/-- The name of every obligation type, once for each module that declares it, in the modules that have
a source under `Mitos.Core` in the package at `core`. Lake builds them first, so a source without a
current build cannot hide one. -/
def declared (core : FilePath) (lake : Array String → IO IO.Process.Output) : IO (List String) := do
  let r ← lake #["build", "MitosCore"]
  unless r.exitCode == 0 do throw <| IO.userError s!"the spec does not build:\n{r.stdout}{r.stderr}"
  let mut found : List Name := []
  for mod in ← Manifests.sourceModules core `Mitos.Core do
    let olean := modToFilePath (core / ".lake" / "build" / "lib" / "lean") mod "olean"
    -- One module can list a constant in more than one part.
    found := ((← constants olean).toList.filter isObligation).eraseDups ++ found
  return (found.map (·.toString)).mergeSort

end MitosGate.SpecObligations
