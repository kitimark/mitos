module

public import Mitos.Core.Spec
meta import Mitos.Core.Spec.Obligation

/-!
The obligations about `Mitos.Impl.resolve` that the counterexample search decides (#1084).

Each `Spec` property is `∀ fs, WellFormed fs → B fs` for a body `B` that is decidable once `fs` (and,
for one of them, an extra argument) is fixed. Each `…On` definition below restates that body, and the
`…_iff` theorem next to it is `Iff.rfl`: Lean accepts it only while the body here is the `Spec` body
up to unfolding, so a change to the approved spec stops this module from building instead of letting
the search decide something else. `falsify_refutes` is the soundness of the search: a witness it
returns for a well-formed input means the obligation is false for that resolver.
-/

@[expose] public section

namespace MutantSearch
open Mitos

def soundOn (res : Resolution) (ds : List Chain) : Prop :=
  ∀ e ∈ res.edges, ∃ c ∈ ds,
    c.key = e.key ∧ c.repoKey = e.repoKey ∧ c.through = e.through

def completeOn (res : Resolution) (ds : List Chain) : Prop :=
  ∀ c ∈ ds, ∃ e ∈ res.edges, e.key = c.key

def unresolvedExactOn (res : Resolution) (fs : List Located) (ds : List Chain) (i : Nat) : Prop :=
  i ∈ res.unresolved ↔
    ∃ r ∈ fs, r.id = i ∧ r.fact.kind = .requires ∧
      ∀ c ∈ ds, c.requirement.id ≠ r.id

def assumptionsExactOn (res : Resolution) (ds : List Chain) : Prop :=
  ∀ e ∈ res.edges, ∀ c ∈ ds, c.key = e.key →
    (∀ a ∈ e.assumes, a ∈ c.origins) ∧ ∀ a ∈ c.origins, a ∈ e.assumes

def statusHonestOn (res : Resolution) (ds : List Chain) : Prop :=
  ∀ e ∈ res.edges,
    (e.status = .confirmed ↔
      ((∀ a ∈ e.assumes, a.isAI = false) ∧
        ∀ c ∈ ds, c.requirement.id = e.requiringFactId →
          c.provision.id = e.providingFactId))

def edgesNodupOn (res : Resolution) : Prop := (res.edges.map Edge.key).Nodup

def unresolvedNodupOn (res : Resolution) : Prop := res.unresolved.Nodup

def assumptionsNodupOn (res : Resolution) : Prop := ∀ e ∈ res.edges, e.assumes.Nodup

theorem sound_iff (R : Resolver) : Spec.Sound R ↔ ∀ fs, WellFormed fs → soundOn (R fs) (derivations fs) :=
  Iff.rfl

theorem complete_iff (R : Resolver) :
    Spec.Complete R ↔ ∀ fs, WellFormed fs → completeOn (R fs) (derivations fs) := Iff.rfl

theorem unresolvedExact_iff (R : Resolver) :
    Spec.UnresolvedExact R ↔ ∀ fs, WellFormed fs → ∀ i, unresolvedExactOn (R fs) fs (derivations fs) i := Iff.rfl

theorem assumptionsExact_iff (R : Resolver) :
    Spec.AssumptionsExact R ↔ ∀ fs, WellFormed fs → assumptionsExactOn (R fs) (derivations fs) := Iff.rfl

theorem statusHonest_iff (R : Resolver) :
    Spec.StatusHonest R ↔ ∀ fs, WellFormed fs → statusHonestOn (R fs) (derivations fs) := Iff.rfl

theorem edgesNodup_iff (R : Resolver) :
    Spec.EdgesNodup R ↔ ∀ fs, WellFormed fs → edgesNodupOn (R fs) := Iff.rfl

theorem unresolvedNodup_iff (R : Resolver) :
    Spec.UnresolvedNodup R ↔ ∀ fs, WellFormed fs → unresolvedNodupOn (R fs) := Iff.rfl

theorem assumptionsNodup_iff (R : Resolver) :
    Spec.AssumptionsNodup R ↔ ∀ fs, WellFormed fs → assumptionsNodupOn (R fs) := Iff.rfl

instance (res : Resolution) (ds : List Chain) : Decidable (soundOn res ds) := by
  unfold soundOn; infer_instance
instance (res : Resolution) (ds : List Chain) : Decidable (completeOn res ds) := by
  unfold completeOn; infer_instance
instance (res : Resolution) (fs : List Located) (ds : List Chain) (i : Nat) :
    Decidable (unresolvedExactOn res fs ds i) := by
  unfold unresolvedExactOn; infer_instance
instance (res : Resolution) (ds : List Chain) : Decidable (assumptionsExactOn res ds) := by
  unfold assumptionsExactOn; infer_instance
instance (res : Resolution) (ds : List Chain) : Decidable (statusHonestOn res ds) := by
  unfold statusHonestOn; infer_instance
instance (res : Resolution) : Decidable (edgesNodupOn res) := by
  unfold edgesNodupOn; infer_instance
instance (res : Resolution) : Decidable (unresolvedNodupOn res) := by
  unfold unresolvedNodupOn; infer_instance
instance (res : Resolution) : Decidable (assumptionsNodupOn res) := by
  unfold assumptionsNodupOn; infer_instance

deriving instance DecidableEq, Repr for Spec.Obligation

/-- The obligations, in the order the search tries them. -/
def obligations : List Spec.Obligation :=
  [.resolve_sound, .resolve_complete, .resolve_unresolved_exact, .resolve_assumptions_exact,
    .resolve_status_honest, .resolve_edges_nodup, .resolve_unresolved_nodup, .resolve_assumptions_nodup,
    .impact_correct, .impact_nodup]

theorem mem_obligations (o : Spec.Obligation) : o ∈ obligations := by cases o <;> decide

/-- The constructor's name, as a manifest's `breaks=` names it. -/
def nameOf (o : Spec.Obligation) : String :=
  (((toString (repr o)).splitOn ".").getLast?).getD ""

#guard obligations.map nameOf == ["resolve_sound", "resolve_complete", "resolve_unresolved_exact",
  "resolve_assumptions_exact", "resolve_status_honest", "resolve_edges_nodup", "resolve_unresolved_nodup",
  "resolve_assumptions_nodup", "impact_correct", "impact_nodup"]

def ofName? (n : String) : Option Spec.Obligation := obligations.find? (nameOf · == n)

theorem ofName?_name {n : String} {o : Spec.Obligation} (h : ofName? n = some o) : nameOf o = n := by
  simpa using List.find?_some h

/-- Whether the search decides an obligation. It tries lists of facts, and the two obligations of
`impact` take a list of edges. -/
def decides : Spec.Obligation → Bool
  | .resolve_sound | .resolve_complete | .resolve_unresolved_exact | .resolve_assumptions_exact
  | .resolve_status_honest | .resolve_edges_nodup | .resolve_unresolved_nodup
  | .resolve_assumptions_nodup => true
  | .impact_correct | .impact_nodup => false

/-- What the search passes after `fs` to make the body false: nothing, or the id `i` of
`UnresolvedExact`. -/
inductive Witness where
  | none
  | id (i : Nat)
  deriving DecidableEq, Repr

def bodyFails (p : Prop) [Decidable p] : Option Witness := if p then Option.none else some .none

/-- `some w` when the body of `o` is false at `fs` with the extra argument `w`, given `res = R fs` and
`ds = derivations fs` (`falsify` passes them; the search computes each once per input). It finds
nothing for an obligation that it does not decide. -/
def falsifyWith (fs : List Located) (res : Resolution) (ds : List Chain) :
    Spec.Obligation → Option Witness
  | .resolve_sound => bodyFails (soundOn res ds)
  | .resolve_complete => bodyFails (completeOn res ds)
  | .resolve_unresolved_exact =>
    ((res.unresolved ++ fs.map (·.id)).find? fun i => !decide (unresolvedExactOn res fs ds i)).map .id
  | .resolve_assumptions_exact => bodyFails (assumptionsExactOn res ds)
  | .resolve_status_honest => bodyFails (statusHonestOn res ds)
  | .resolve_edges_nodup => bodyFails (edgesNodupOn res)
  | .resolve_unresolved_nodup => bodyFails (unresolvedNodupOn res)
  | .resolve_assumptions_nodup => bodyFails (assumptionsNodupOn res)
  | .impact_correct | .impact_nodup => none

def falsify (R : Resolver) (fs : List Located) (o : Spec.Obligation) : Option Witness :=
  falsifyWith fs (R fs) (derivations fs) o

theorem bodyFails_some {p : Prop} [Decidable p] {w : Witness} (h : bodyFails p = some w) : ¬ p := by
  unfold bodyFails at h
  split at h
  · simp at h
  · assumption

/-- The search is sound: a witness for a well-formed input refutes the obligation, whatever the
program `impact` is. -/
theorem falsify_refutes {p : Spec.Programs} {fs : List Located} {o : Spec.Obligation} {w : Witness}
    (wf : WellFormed fs) (h : falsify p.resolve fs o = some w) : ¬ o.Holds p := by
  cases o <;> simp only [falsify, falsifyWith, reduceCtorEq] at h <;> simp only [Spec.Obligation.Holds]
  case resolve_unresolved_exact =>
    obtain ⟨i, hi, -⟩ := Option.map_eq_some_iff.mp h
    have hf := List.find?_some hi
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hf
    exact fun hs => hf ((unresolvedExact_iff p.resolve).mp hs fs wf i)
  all_goals exact fun hs => bodyFails_some h (hs fs wf)

/-- It reports nothing for an obligation that `decides` says it does not decide. -/
theorem falsify_undecided {R : Resolver} {fs : List Located} {o : Spec.Obligation}
    (h : decides o = false) : falsify R fs o = none := by
  cases o <;> first | rfl | simp [decides] at h

end MutantSearch
