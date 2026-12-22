module

public import Mitos.Core.Role
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Set.Operations

@[expose] public section

namespace Mitos

inductive Assumption where
  | extractor (name : String)
  | humanDeclaredOutsideSource (id : String)
  | ai (id : String)
  deriving DecidableEq, Repr

def Assumption.isAI : Assumption → Bool
  | .ai _ => true
  | _ => false

structure Located where
  id     : Nat
  repo   : String
  rev    : String
  path   : String
  fact   : Fact
  origin : Assumption
  role   : Role := .source
  deriving DecidableEq, Repr

inductive Status where
  | confirmed
  | inferred
  deriving DecidableEq, Repr

inductive Derivation where
  | direct (requiringFactId providingFactId : Nat)
  | bound (requiringFactId bindingFactId providingFactId : Nat)
  deriving DecidableEq, Repr

def Derivation.requiringFactId : Derivation → Nat
  | .direct r _ => r
  | .bound r _ _ => r

def Derivation.providingFactId : Derivation → Nat
  | .direct _ p => p
  | .bound _ _ p => p

structure RepoKey where
  requiringRepo : String
  providingRepo : String
  ident         : Identity
  scope         : Scope
  deriving DecidableEq, Repr

structure Edge extends repoKey : RepoKey where
  key     : Derivation
  assumes : List Assumption
  status  : Status
  through : List String := []
  deriving DecidableEq, Repr

def Edge.requiringFactId (e : Edge) : Nat := e.key.requiringFactId

def Edge.providingFactId (e : Edge) : Nat := e.key.providingFactId

structure Resolution where
  edges      : List Edge
  unresolved : List Nat
  deriving Repr

abbrev Resolver := List Located → Resolution

def WellFormed (fs : List Located) : Prop := (fs.map (·.id)).Nodup

theorem WellFormed.injOn {fs : List Located} (wf : WellFormed fs) :
    Set.InjOn Located.id {a | a ∈ fs} :=
  fun _ ha _ hb hid => List.inj_on_of_nodup_map wf ha hb hid

def retract (a : Assumption) (fs : List Located) : List Located :=
  fs.filter (fun l => l.origin != a)

theorem wellFormed_retract {fs : List Located} (a : Assumption) (wf : WellFormed fs) :
    WellFormed (retract a fs) :=
  List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) wf

inductive Step (es : List Edge) : (changed : String) → (dependent : String) → Prop where
  | provides {e : Edge} : e ∈ es → Step es (changed := e.providingRepo) (dependent := e.requiringRepo)
  | through {e : Edge} {b : String} : e ∈ es → b ∈ e.through →
      Step es (changed := b) (dependent := e.requiringRepo)

def Affects (es : List Edge) : (changed : String) → (dependent : String) → Prop :=
  Relation.TransGen (Step es)

end Mitos
