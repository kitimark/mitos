module

public import Mitos.Core.Spec.Rules.Examples
public import Mitos.Core.Spec.Rules.Obligation
meta import Mitos.Core.Spec.Rules.Obligation

/-!
The obligations about `Mitos.Impl.Rules.resolve` and its edges that the counterexample search decides
(#1084).

The search asks one question, the dependencies of `Mitos.Rules.Examples.chainTable`, whose rules are a
direct provider and a chain through a binding. Each `…On` definition restates what one property of
`Mitos.Rules` says of one scan, over the findings and edges that the resolver gave. `falsify_refutes`
takes each of them back to its property, and Lean accepts that only while the two are the same up to
unfolding, so a change to the approved spec stops this module from building instead of letting the
search decide something else. It is also the soundness of the search: a witness for a well-formed scan
means that the obligation is false for that resolver.
-/

@[expose] public section

namespace MutantSearch
open Mitos Mitos.Rules
open Mitos.Run (Placed)

def table : Table := Examples.chainTable

abbrev Edges := Table → Scan → List Edge

/-- `P` holds of each finding that is about an observation of the scan, as `Rules.Each` asks. -/
def eachOn (S : Scan) (fs : List Finding) (P : Placed → Finding → Prop) : Prop :=
  ∀ s ∈ S.placed, ∀ f ∈ fs, f.subject = s.id → P s f

instance (S : Scan) (fs : List Finding) (P : Placed → Finding → Prop) [∀ s f, Decidable (P s f)] :
    Decidable (eachOn S fs P) := by
  unfold eachOn; infer_instance

/-- An edge that the statement `EdgesExact` asks for. -/
def wanted (S : Scan) (fs : List Finding) (e : Edge) : Prop :=
  ∃ f ∈ fs, ∃ a ∈ f.answers, edgeOf S.placed a = some e

instance (S : Scan) (fs : List Finding) (e : Edge) : Decidable (wanted S fs e) := by
  unfold wanted; infer_instance

deriving instance DecidableEq, Repr for Obligation

/-- The obligations, in the order the search tries them. -/
def obligations : List Obligation :=
  [.resolve_subjects_exact, .resolve_sound, .resolve_complete, .resolve_assumptions_exact,
    .resolve_status_honest, .resolve_gaps_exact, .resolve_stops_exact, .resolve_unlinked_exact,
    .resolve_answers_nodup, .resolve_assumptions_nodup, .resolve_reasons_nodup, .edges_exact,
    .edges_nodup, .impact_correct, .impact_nodup]

theorem mem_obligations (o : Obligation) : o ∈ obligations := by cases o <;> decide

/-- The constructor's name, as a manifest's `breaks=` names it. -/
def nameOf (o : Obligation) : String :=
  (((toString (repr o)).splitOn ".").getLast?).getD ""

#guard obligations.map nameOf == ["resolve_subjects_exact", "resolve_sound", "resolve_complete",
  "resolve_assumptions_exact", "resolve_status_honest", "resolve_gaps_exact", "resolve_stops_exact",
  "resolve_unlinked_exact", "resolve_answers_nodup", "resolve_assumptions_nodup",
  "resolve_reasons_nodup", "edges_exact", "edges_nodup", "impact_correct", "impact_nodup"]

def ofName? (n : String) : Option Obligation := obligations.find? (nameOf · == n)

theorem ofName?_name {n : String} {o : Obligation} (h : ofName? n = some o) : nameOf o = n := by
  simpa using List.find?_some h

/-- Whether the search decides an obligation. The two of `impact` take pairs and not a scan, and the
search's table has no debt, so nothing could show one about open items to be false. -/
def decides : Obligation → Bool
  | .resolve_subjects_exact | .resolve_sound | .resolve_complete | .resolve_assumptions_exact
  | .resolve_status_honest | .resolve_gaps_exact | .resolve_stops_exact | .resolve_answers_nodup
  | .resolve_assumptions_nodup | .resolve_reasons_nodup | .edges_exact | .edges_nodup => true
  | .resolve_unlinked_exact | .impact_correct | .impact_nodup => false

/-- What the search passes after the scan to make the body false: nothing, or the edge of
`EdgesExact`. -/
inductive Witness where
  | none
  | edge (e : Edge)
  deriving DecidableEq, Repr

def bodyFails (p : Prop) [Decidable p] : Option Witness := if p then Option.none else some .none

/-- `some w` when the body of `o` is false at `S` with the extra argument `w`, given the findings `fs`
and the edges `es` of the program (`falsify` passes them, and the search computes each once per scan).
It finds nothing for an obligation that it does not decide. -/
def falsifyWith (S : Scan) (fs : List Finding) (es : List Edge) : Obligation → Option Witness
  | .resolve_subjects_exact =>
    bodyFails (fs.map (·.subject) = ids (S.placed.filter (table.asks .dependency)))
  | .resolve_sound => bodyFails <| eachOn S fs fun s f =>
      ∀ a ∈ f.answers, ∃ d ∈ derivations table S.placed .dependency s, d.key = a.key ∧ d.value = a.value
  | .resolve_complete => bodyFails <| eachOn S fs fun s f =>
      ∀ d ∈ derivations table S.placed .dependency s, ∃ a ∈ f.answers, a.key = d.key
  | .resolve_assumptions_exact => bodyFails <| eachOn S fs fun s f =>
      ∀ a ∈ f.answers, ∀ d ∈ derivations table S.placed .dependency s, d.key = a.key →
        ∀ x, x ∈ a.assumes ↔ x ∈ d.origins
  | .resolve_status_honest => bodyFails <| eachOn S fs fun s f => ∀ a ∈ f.answers,
      (a.status = .confirmed ↔
        (∀ x ∈ a.assumes, x.isAI = false) ∧ Supported table S .dependency s)
  | .resolve_gaps_exact => bodyFails <| eachOn S fs fun s f =>
      ∀ g, g ∈ f.gaps ↔ g ∈ gapsAt table S .dependency s
  | .resolve_stops_exact => bodyFails <| eachOn S fs fun s f =>
      ∀ x, x ∈ f.stops ↔ x ∈ stopsAt table S.placed .dependency s
  | .resolve_answers_nodup => bodyFails <| eachOn S fs fun _ f => (f.answers.map (·.key)).Nodup
  | .resolve_assumptions_nodup => bodyFails <| eachOn S fs fun _ f => ∀ a ∈ f.answers, a.assumes.Nodup
  | .resolve_reasons_nodup => bodyFails <| eachOn S fs fun _ f =>
      f.gaps.Nodup ∧ f.stops.Nodup ∧ f.unlinked.Nodup
  | .edges_exact =>
    ((es ++ fs.flatMap fun f => f.answers.filterMap (edgeOf S.placed)).find? fun e =>
      !decide (e ∈ es ↔ wanted S fs e)).map .edge
  | .edges_nodup => bodyFails (es.map Edge.key).Nodup
  | .resolve_unlinked_exact | .impact_correct | .impact_nodup => none

def falsify (R : Resolver) (E : Edges) (S : Scan) (o : Obligation) : Option Witness :=
  falsifyWith S (R table S .dependency) (E table S) o

theorem bodyFails_some {p : Prop} [Decidable p] {w : Witness} (h : bodyFails p = some w) : ¬ p := by
  unfold bodyFails at h
  split at h
  · simp at h
  · assumption

/-- The search is sound: a witness for a well-formed scan refutes the obligation, whatever the program
`impact` is. -/
theorem falsify_refutes {p : Programs} {S : Scan} {o : Obligation} {w : Witness} (wf : S.WellFormed)
    (h : falsify p.resolve p.edges S o = some w) : ¬ o.Holds p := by
  have hT : table.Ok := Examples.chainTable_ok
  cases o <;> simp only [falsify, falsifyWith, reduceCtorEq] at h
  case resolve_subjects_exact => exact fun hs => bodyFails_some h (hs table S .dependency hT wf)
  case edges_exact =>
    obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp h
    have hf := List.find?_some he
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hf
    exact fun hs => hf (hs table S hT wf e)
  case edges_nodup => exact fun hs => bodyFails_some h (hs table S hT wf)
  all_goals exact fun hs => bodyFails_some h (Each.at hs .dependency hT wf)

/-- It reports nothing for an obligation that `decides` says it does not decide. -/
theorem falsify_undecided {R : Resolver} {E : Edges} {S : Scan} {o : Obligation}
    (h : decides o = false) : falsify R E S o = none := by
  cases o <;> first | rfl | simp [decides] at h

end MutantSearch
