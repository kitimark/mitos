module

public import Ir.Found
public import Ir.Told

public section

/-!
# The operations of a protocol, as facts for the commands

Which texts and which handlers get to a call that sends or serves. This rests on `Holds` and `check`, since the exact rule leaves texts out.
`facts_sends`, `facts_serves` and `facts_takes`: there is a link for each operation that can happen, or a hole that covers it.
-/

namespace Ir.Operations
open Std Told

structure Program where
  protocol : Protocol
  read : Read
  sol : Sol
  /-- What a person types for a function, by its text. -/
  shown : String → String
  why : Name → String := fun _ => "is not known"

variable (P : Program)

@[expose] def says (c : Call) (r : String) : Bool := c.callee.static == some r

@[expose] def sends (unit : String) (c : Call) : List Cli.Fact := (P.protocol.sends.filter (says c ·.callee)).flatMap fun r =>
  match c.args[r.op]? with
  | none => []
  | some a => (texts P.sol a).map (fun op => link unit "sends" (owner P.shown c) op c.site.text) ++
      if P.sol.need a && decide (¬ Open P.sol a) && decide (Exact P.sol a) then [] else [hole unit "sends" (.name (owner P.shown c)) .any s!"{c.site.text} sends an operation that is not known: {P.why a}"]

@[expose] def serves (unit : String) (c : Call) : List Cli.Fact :=
  ((P.protocol.serves.filter (says c ·.callee)).flatMap fun r =>
    (rows P.sol r c).map (fun (op, h) => link unit "serves" (P.shown h.text) op c.site.text) ++
      if P.sol.loose then [hole unit "serves" .any .any s!"{c.site.text} serves operations that are not known"] else []) ++
  (P.protocol.ones.filter (says c ·.callee)).flatMap fun r => match c.args[r.op]?, c.args[r.handler]? with
    | some a, some b => (texts P.sol a).flatMap (fun op => (funcs P.sol b).map fun h => link unit "serves" (P.shown h.text) op c.site.text) ++
        if P.sol.need a && P.sol.need b && decide (¬ Open P.sol a) && decide (¬ Open P.sol b) && decide (Exact P.sol a) then []
        else [hole unit "serves" .any .any s!"{c.site.text} serves an operation or has a handler that is not known"]
    | _, _ => []

@[expose] def facts : List Cli.Fact := P.read.units.flatMap fun u => u.steps.flatMap fun | .call c => sends P u.name c ++ serves P u.name c | _ => []

/-- All was read, and the check took the solution. -/
structure Sound (P : Program) (W : World) where
  fit : Fits P.read W
  promise : Promise P.protocol W
  whole : ∀ n ∈ P.read.names, P.read.tables.loaded n = true
  needs : List Name
  checked : check P.protocol P.read.tables P.sol needs = true
  all : ∀ p, P.sol.need p = true → p ∈ needs

section
variable {P : Program} {W : World} (G : Sound P W)
include G

theorem given {x} (h : Holds P.protocol W x) : Given P.protocol P.read.tables P.sol x := found G.fit G.promise (Checked.of _ _ _ G.checked) G.all h

theorem call {c} (h : W.Has (.call c)) : ∃ u ∈ P.read.units, .call c ∈ u.steps ∧ ∀ f, (f ∈ sends P u.name c ∨ f ∈ serves P u.name c) → f ∈ facts P := by
  obtain ⟨u, hu, hc⟩ := h
  have hu := loaded G.fit G.promise (Checked.of _ _ _ G.checked) G.all hu (G.whole _ (G.fit.names u hu))
  exact ⟨u, hu, hc, fun f hf => List.mem_flatMap.2 ⟨u, hu, List.mem_flatMap.2 ⟨_, hc, List.mem_append.2 hf⟩⟩⟩

/-- **An operation that a call can send is a link, or its function has a hole to each operation.** -/
theorem facts_sends {c op} (h : Holds P.protocol W (.sends c op)) : Told (facts P) "sends" (owner P.shown c) op := by
  have hc : W.Has (.call c) := by cases h; assumption
  obtain ⟨u, -, -, hf⟩ := call G hc
  obtain ⟨r, hr, st, a, ha, hv⟩ := given G h
  have inside (f) (hh : f ∈ (texts P.sol a).map (fun op => link u.name "sends" (owner P.shown c) op c.site.text) ++
      if P.sol.need a && decide (¬ Open P.sol a) && decide (Exact P.sol a) then [] else [hole u.name "sends" (.name (owner P.shown c)) .any s!"{c.site.text} sends an operation that is not known: {P.why a}"]) : f ∈ (facts P) := by
    refine hf _ (((.inl (List.mem_flatMap.2 ⟨r, List.mem_filter.2 ⟨hr, by simp [says, st]⟩, ?_⟩))))
    simp only [ha]; exact hh
  by_cases k : (P.sol.need a && decide (¬ Open P.sol a) && decide (Exact P.sol a)) = true
  · have k' := k
    simp only [Bool.and_eq_true, decide_eq_true_eq] at k'
    exact told_link (inside _ (List.mem_append_left _ (List.mem_map.2 ⟨op, exactly (hv k'.1.1) k'.1.2 k'.2, rfl⟩)))
  · exact told_hole (src := .name (owner P.shown c)) (dst := .any) (inside _ (List.mem_append_right _ (by rw [ite_eq_right k]; exact List.mem_singleton.2 rfl))) rfl trivial

/-- **So is one that a table serves.** -/
theorem facts_serves {c r op f} (h : Holds P.protocol W (.serves r c op f)) : Told (facts P) "serves" (P.shown f.text) op := by
  obtain ⟨u, -, -, hf⟩ := call G h.hasCall
  obtain ⟨hr, st, hv⟩ := given G h
  have inside (x) (hh : x ∈ (rows P.sol r c).map (fun (op, h) => link u.name "serves" (P.shown h.text) op c.site.text) ++
      if P.sol.loose then [hole u.name "serves" .any .any s!"{c.site.text} serves operations that are not known"] else []) : x ∈ (facts P) :=
    hf _ (((.inr (List.mem_append_left _ (List.mem_flatMap.2 ⟨r, List.mem_filter.2 ⟨hr, by simp [says, st]⟩, hh⟩)))))
  rcases hv with l | hv
  · exact told_hole (src := .any) (dst := .any) (inside _ (List.mem_append_right _ (by rw [ite_eq_left l]; exact List.mem_singleton.2 rfl))) trivial trivial
  · exact told_link (inside _ (List.mem_append_left _ (List.mem_map.2 ⟨_, hv, rfl⟩)))

/-- **And one that a call serves with one function.** -/
theorem facts_takes {c op f} (h : Holds P.protocol W (.takes c op f)) : Told (facts P) "serves" (P.shown f.text) op := by
  have hc : W.Has (.call c) := by cases h; assumption
  obtain ⟨u, -, -, hf⟩ := call G hc
  obtain ⟨r, hr, st, a, b, ha, hb, hv, hw⟩ := given G h
  have inside (x) (hh : x ∈ (texts P.sol a).flatMap (fun op => (funcs P.sol b).map fun h => link u.name "serves" (P.shown h.text) op c.site.text) ++
        if P.sol.need a && P.sol.need b && decide (¬ Open P.sol a) && decide (¬ Open P.sol b) && decide (Exact P.sol a) then []
        else [hole u.name "serves" .any .any s!"{c.site.text} serves an operation or has a handler that is not known"]) : x ∈ (facts P) := by
    refine hf _ (((.inr (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, List.mem_filter.2 ⟨hr, by simp [says, st]⟩, ?_⟩)))))
    simp only [ha, hb]; exact hh
  by_cases k : (P.sol.need a && P.sol.need b && decide (¬ Open P.sol a) && decide (¬ Open P.sol b) && decide (Exact P.sol a)) = true
  · have k' := k
    simp only [Bool.and_eq_true, decide_eq_true_eq] at k'
    obtain ⟨⟨⟨⟨na, nb⟩, oa⟩, ob⟩, x⟩ := k'
    exact told_link (inside _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨op, exactly (hv na) oa x, List.mem_map.2 ⟨f, (hw nb).resolve_left ob, rfl⟩⟩)))
  · exact told_hole (src := .any) (dst := .any) (inside _ (List.mem_append_right _ (by rw [ite_eq_right k]; exact List.mem_singleton.2 rfl))) trivial trivial

end

/-- info: 'Ir.Operations.facts_serves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms facts_serves

end Ir.Operations
