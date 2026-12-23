module

public import Mitos.Core.Spec.Rules
public import Std.Data.HashMap

@[expose] public section

/-! Lookups in place of the passes over all observations that the definitions of
`Mitos.Core.Spec.Rules` make. A bucket keeps the order of the observations, and what comes out of it is
still tested with the step, so a lookup hides no competitor. -/

namespace Mitos.Impl.Rules

open Mitos.Rules
open Run (Placed)

/-- The observations by `key`, in their order. Those without a key are in no bucket. -/
def bucket {κ : Type} [BEq κ] [Hashable κ] (key : Placed → Option κ) (ps : List Placed) :
    Std.HashMap κ (List Placed) :=
  ps.foldr (fun p m =>
    match key p with
    | some k => m.insert k (p :: m.getD k [])
    | none => m) {}

/-- Gaps are left out: no step takes one. -/
def typeKey (p : Placed) : Option String := if p.gap then none else some p.obs.type

def identKey (p : Placed) : Option (String × String × String) :=
  if p.gap then none else p.ident.map fun i => (p.obs.type, i.kind, i.key)

structure Index where
  all     : List Placed
  byType  : Std.HashMap String (List Placed)
  byIdent : Std.HashMap (String × String × String) (List Placed)

def index (ps : List Placed) : Index :=
  { all := ps, byType := bucket typeKey ps, byIdent := bucket identKey ps }

/-- The observations that `st` takes after `c`. A step of several types reads them all. -/
def Index.next (ix : Index) (st : Rules.Step) (c : List Placed) : List Placed :=
  let near := match st.types, st.join with
    | [t], some f =>
      match f c with
      | some i => ix.byIdent.getD (t, i.kind, i.key) []
      | none => []
    | [t], none => ix.byType.getD t []
    | _, _ => ix.all
  near.filter (st.takes c)

/-! ## Chains, by lookup -/

def Index.extend (ix : Index) : List Rules.Step → List Placed → List (List Placed)
  | [], c => [c]
  | st :: rest, c => (ix.next st c).flatMap fun p => ix.extend rest (c ++ [p])

def Index.chainsAt (ix : Index) (steps : List Rules.Step) (s : Placed) : List (List Placed) :=
  match steps with
  | [] => []
  | st :: rest => if st.takes [] s then ix.extend rest [s] else []

def Index.stuck (ix : Index) : List Rules.Step → List Placed → List (List Placed × List String)
  | [], _ => []
  | st :: rest, c =>
    match ix.next st c with
    | [] => [(c, st.types)]
    | qs => qs.flatMap fun p => ix.stuck rest (c ++ [p])

def Index.stuckAt (ix : Index) (steps : List Rules.Step) (s : Placed) :
    List (List Placed × List String) :=
  match steps with
  | [] => []
  | st :: rest => if st.takes [] s then ix.stuck rest [s] else []

/-! ## Gaps -/

/-- A gap, and the observations that it is about. -/
abbrev Held := Gap × List Placed

def held (S : Scan) : List Held :=
  let byId := bucket (some ·.id) S.placed
  S.gaps.map fun g => (g, match g with | .form i => byId.getD i [] | _ => [])

def stands (st : Rules.Step) (c : List Placed) (h : Held) : Bool :=
  match h.1 with
  | .form _ => h.2.any (st.gapped c)
  | .file k => st.skipped c k
  | .question _ => false

/-- The gap could stand for `st` after some chain. This reads no chain, so it is asked once for a
question and not once for a subject. -/
def could (st : Rules.Step) (h : Held) : Bool :=
  match h.1 with
  | .form _ => h.2.any fun p => p.gap && st.gaps.contains p.obs.type
  | .file k => (st.gaps ++ st.types).any fun t => k.types.all (·.contains t)
  | .question _ => false

def Index.reaches (ix : Index) (h : Held) : List Rules.Step → List Placed → Bool
  | [], _ => false
  | st :: rest, c =>
    stands st c h || (ix.next st c).any fun p => ix.reaches h rest (c ++ [p])

def Index.reachesAt (ix : Index) (h : Held) (steps : List Rules.Step) (s : Placed) : Bool :=
  match steps with
  | [] => false
  | st :: rest => st.takes [] s && ix.reaches h rest [s]

def names (q : Question) : Gap → Bool
  | .question b => b.question == q
  | _ => false

end Mitos.Impl.Rules
