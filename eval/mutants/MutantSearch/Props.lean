module

public import Mitos.Core.Spec

/-!
The Challenge properties of `Mitos.Impl.resolve` that the counterexample search decides (#1084).

Each `Spec` property is `∀ fs, WellFormed fs → B fs` for a body `B` that is decidable once `fs` (and,
for two of them, an extra argument) is fixed. Each `…On` definition below restates that body, and the
`…_iff` theorem next to it is `Iff.rfl`: Lean accepts it only while the body here is the `Spec` body
up to unfolding, so a change to the approved spec stops this module from building instead of letting
the search decide something else. `falsify_refutes` is the soundness of the search: a witness it
returns for a well-formed input means the Challenge property is false for that resolver.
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

def totalOn (res : Resolution) (fs : List Located) : Prop :=
  ∀ r ∈ fs, r.fact.kind = .requires →
    (∃ e ∈ res.edges, e.requiringFactId = r.id) ∨ r.id ∈ res.unresolved

def assumptionsExactOn (res : Resolution) (ds : List Chain) : Prop :=
  ∀ e ∈ res.edges, ∀ c ∈ ds, c.key = e.key →
    (∀ a ∈ e.assumes, a ∈ c.origins) ∧ ∀ a ∈ c.origins, a ∈ e.assumes

def statusHonestOn (res : Resolution) (ds : List Chain) : Prop :=
  ∀ e ∈ res.edges,
    (e.status = .confirmed ↔
      ((∀ a ∈ e.assumes, a.isAI = false) ∧
        ∀ c ∈ ds, c.requirement.id = e.requiringFactId →
          c.provision.id = e.providingFactId))

def retractExactOn (R : Resolver) (fs : List Located) (a : Assumption) (k : Derivation) : Prop :=
  k ∈ (R (retract a fs)).edges.map Edge.key ↔
    k ∈ ((R fs).edges.filter (fun e => !(e.assumes.contains a))).map Edge.key

def edgesNodupOn (res : Resolution) : Prop := (res.edges.map Edge.key).Nodup

def unresolvedNodupOn (res : Resolution) : Prop := res.unresolved.Nodup

def assumptionsNodupOn (res : Resolution) : Prop := ∀ e ∈ res.edges, e.assumes.Nodup

theorem sound_iff (R : Resolver) : Spec.Sound R ↔ ∀ fs, WellFormed fs → soundOn (R fs) (derivations fs) :=
  Iff.rfl

theorem complete_iff (R : Resolver) :
    Spec.Complete R ↔ ∀ fs, WellFormed fs → completeOn (R fs) (derivations fs) := Iff.rfl

theorem unresolvedExact_iff (R : Resolver) :
    Spec.UnresolvedExact R ↔ ∀ fs, WellFormed fs → ∀ i, unresolvedExactOn (R fs) fs (derivations fs) i := Iff.rfl

theorem total_iff (R : Resolver) : Spec.Total R ↔ ∀ fs, WellFormed fs → totalOn (R fs) fs :=
  Iff.rfl

theorem assumptionsExact_iff (R : Resolver) :
    Spec.AssumptionsExact R ↔ ∀ fs, WellFormed fs → assumptionsExactOn (R fs) (derivations fs) := Iff.rfl

theorem statusHonest_iff (R : Resolver) :
    Spec.StatusHonest R ↔ ∀ fs, WellFormed fs → statusHonestOn (R fs) (derivations fs) := Iff.rfl

theorem retractExact_iff (R : Resolver) :
    Spec.RetractExact R ↔ ∀ fs a, WellFormed fs → ∀ k, retractExactOn R fs a k := Iff.rfl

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
instance (res : Resolution) (fs : List Located) : Decidable (totalOn res fs) := by
  unfold totalOn; infer_instance
instance (res : Resolution) (ds : List Chain) : Decidable (assumptionsExactOn res ds) := by
  unfold assumptionsExactOn; infer_instance
instance (res : Resolution) (ds : List Chain) : Decidable (statusHonestOn res ds) := by
  unfold statusHonestOn; infer_instance
instance (R : Resolver) (fs : List Located) (a : Assumption) (k : Derivation) :
    Decidable (retractExactOn R fs a k) := by
  unfold retractExactOn; infer_instance
instance (res : Resolution) : Decidable (edgesNodupOn res) := by
  unfold edgesNodupOn; infer_instance
instance (res : Resolution) : Decidable (unresolvedNodupOn res) := by
  unfold unresolvedNodupOn; infer_instance
instance (res : Resolution) : Decidable (assumptionsNodupOn res) := by
  unfold assumptionsNodupOn; infer_instance

/-- The Challenge theorems about the resolver that the search decides, in the order it tries them.
`impact_correct` and `impact_nodup` take a list of edges, not facts, so they are not here. -/
inductive Target where
  | sound
  | complete
  | unresolvedExact
  | total
  | assumptionsExact
  | statusHonest
  | retractExact
  | edgesNodup
  | unresolvedNodup
  | assumptionsNodup
  deriving DecidableEq, Repr

def Target.all : List Target :=
  [.sound, .complete, .unresolvedExact, .total, .assumptionsExact, .statusHonest, .retractExact,
    .edgesNodup, .unresolvedNodup, .assumptionsNodup]

/-- The Challenge theorem's name (`Mitos.Proofs.<name>`), as a manifest's `breaks=` names it. -/
def Target.thm : Target → String
  | .sound => "resolve_sound"
  | .complete => "resolve_complete"
  | .unresolvedExact => "resolve_unresolved_exact"
  | .total => "resolve_total"
  | .assumptionsExact => "resolve_assumptions_exact"
  | .statusHonest => "resolve_status_honest"
  | .retractExact => "resolve_retract_exact"
  | .edgesNodup => "resolve_edges_nodup"
  | .unresolvedNodup => "resolve_unresolved_nodup"
  | .assumptionsNodup => "resolve_assumptions_nodup"

/-- The `Mitos.Spec` definition the Challenge theorem states of `Mitos.Impl.resolve`. -/
def Target.spec : Target → String
  | .sound => "Sound"
  | .complete => "Complete"
  | .unresolvedExact => "UnresolvedExact"
  | .total => "Total"
  | .assumptionsExact => "AssumptionsExact"
  | .statusHonest => "StatusHonest"
  | .retractExact => "RetractExact"
  | .edgesNodup => "EdgesNodup"
  | .unresolvedNodup => "UnresolvedNodup"
  | .assumptionsNodup => "AssumptionsNodup"

def Target.ofThm? (n : String) : Option Target := Target.all.find? (·.thm == n)

theorem Target.ofThm?_thm (t : Target) : Target.ofThm? t.thm = some t := by
  cases t <;> rfl

/-- The property itself. -/
def Target.Holds : Target → Resolver → Prop
  | .sound, R => Spec.Sound R
  | .complete, R => Spec.Complete R
  | .unresolvedExact, R => Spec.UnresolvedExact R
  | .total, R => Spec.Total R
  | .assumptionsExact, R => Spec.AssumptionsExact R
  | .statusHonest, R => Spec.StatusHonest R
  | .retractExact, R => Spec.RetractExact R
  | .edgesNodup, R => Spec.EdgesNodup R
  | .unresolvedNodup, R => Spec.UnresolvedNodup R
  | .assumptionsNodup, R => Spec.AssumptionsNodup R

/-- What the search passes after `fs` to make the body false: nothing, the id `i` of
`UnresolvedExact`, or the assumption `a` and key `k` of `RetractExact`. -/
inductive Witness where
  | none
  | id (i : Nat)
  | retract (a : Assumption) (k : Derivation)
  deriving DecidableEq, Repr

def bodyFails (p : Prop) [Decidable p] : Option Witness := if p then Option.none else some .none

/-- The first `a` (an origin of `fs`) and key `k` (a key on either side) that make the
`RetractExact` body false. An assumption no fact of `fs` carries leaves `fs` unchanged, so only
origins of `fs` are tried. -/
def retractWitness (R : Resolver) (fs : List Located) : Option Witness :=
  let tryA (a : Assumption) : Option Witness :=
    let ks := (R (retract a fs)).edges.map Edge.key ++ (R fs).edges.map Edge.key
    (ks.find? fun k => !decide (retractExactOn R fs a k)).map (.retract a)
  ((fs.map (·.origin)).eraseDups.findSome? tryA)

/-- `some w` when the body of `t` is false at `fs` with the extra arguments `w`, given `res = R fs`
and `ds = derivations fs` (`falsify` passes them; the search computes each once per input). -/
def falsifyWith (R : Resolver) (fs : List Located) (res : Resolution) (ds : List Chain) :
    Target → Option Witness
  | .sound => bodyFails (soundOn res ds)
  | .complete => bodyFails (completeOn res ds)
  | .unresolvedExact =>
    ((res.unresolved ++ fs.map (·.id)).find? fun i => !decide (unresolvedExactOn res fs ds i)).map .id
  | .total => bodyFails (totalOn res fs)
  | .assumptionsExact => bodyFails (assumptionsExactOn res ds)
  | .statusHonest => bodyFails (statusHonestOn res ds)
  | .retractExact => retractWitness R fs
  | .edgesNodup => bodyFails (edgesNodupOn res)
  | .unresolvedNodup => bodyFails (unresolvedNodupOn res)
  | .assumptionsNodup => bodyFails (assumptionsNodupOn res)

def falsify (R : Resolver) (fs : List Located) (t : Target) : Option Witness :=
  falsifyWith R fs (R fs) (derivations fs) t

theorem bodyFails_some {p : Prop} [Decidable p] {w : Witness} (h : bodyFails p = some w) : ¬ p := by
  unfold bodyFails at h
  split at h
  · simp at h
  · assumption

/-- The search is sound: a witness for a well-formed input refutes the Challenge property. -/
theorem falsify_refutes {R : Resolver} {fs : List Located} {t : Target} {w : Witness}
    (wf : WellFormed fs) (h : falsify R fs t = some w) : ¬ t.Holds R := by
  cases t <;> simp only [falsify, falsifyWith] at h <;> simp only [Target.Holds]
  case unresolvedExact =>
    obtain ⟨i, hi, -⟩ := Option.map_eq_some_iff.mp h
    have hf := List.find?_some hi
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hf
    exact fun hs => hf ((unresolvedExact_iff R).mp hs fs wf i)
  case retractExact =>
    simp only [retractWitness] at h
    obtain ⟨a, -, ha⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.mp ha
    have hf := List.find?_some hk
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hf
    exact fun hs => hf ((retractExact_iff R).mp hs fs a wf k)
  all_goals exact fun hs => bodyFails_some h (hs fs wf)

end MutantSearch
