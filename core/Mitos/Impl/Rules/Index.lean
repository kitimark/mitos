module

public import Mitos.Impl.Rules.Types

@[expose] public section

/-! Lookups in place of the passes over all observations that the definitions of
`Mitos.Core.Spec.Rules` make. A lookup keeps the order of the observations, and what comes out of it is
still tested with the step, so it hides no competitor. -/

namespace Mitos.Impl.Rules

open Mitos.Rules
open Mitos.Run (Placed)

/-- Gaps are left out: no step takes one. -/
def typeKey (p : Placed) : Option String := if p.gap then none else some p.obs.type

def identKey (p : Placed) : Option (String × String × String) :=
  if p.gap then none else p.ident.map fun i => (p.obs.type, i.kind, i.key)

def putFirst (p : Placed) : List FileRun → List FileRun
  | r :: rest =>
    if r.path == p.path && r.repo == p.repo then { r with ps := p :: r.ps } :: rest
    else ⟨p.repo, p.path, [p]⟩ :: r :: rest
  | [] => [⟨p.repo, p.path, [p]⟩]

/-- The observations stay in their order. -/
def fileRuns (ps : List Placed) : List FileRun := ps.foldr putFirst []

/-- `wanted` holds lists of types that steps will look for. It changes only how fast they are found. -/
def index (ps : List Placed) (wanted : List (List String) := []) : Index :=
  let byType := lookup typeKey ps
  { byType, byIdent := lookup identKey ps
    byFile := wanted.eraseDups.map fun ts => (ts, fileRuns <| match ts with
      | [t] => byType.get t
      | _ => ps.filter fun p => !p.gap && ts.contains p.obs.type) }

/-- The observations that `st` takes after `c`. A step asks `near` once for a file when the index has its
types by file, and otherwise a step of several types reads all observations. -/
def Index.next (ix : Index) (st : Rules.Step) (c : List Placed) : List Placed :=
  match st.join, ix.byFile.lookup st.types with
  | none, some rs => rs.flatMap fun r => if st.near c r.repo r.path then r.ps.filter (st.ok c) else []
  | _, _ =>
    let near := match st.types, st.join with
      | [t], some f =>
        match f c with
        | some i => ix.byIdent.get (t, i.kind, i.key)
        | none => []
      | [t], none => ix.byType.get t
      | _, _ => ix.byType.all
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

/-! ## Walks

One walk gives the chains, the places where they stop and the steps that a gap could stand for. -/

def Index.walk (ix : Index) : List Rules.Step → List Placed → List Visit
  | [], c => [.done c]
  | st :: rest, c =>
    match ix.next st c with
    | [] => [.step st c true]
    | qs => .step st c false :: qs.flatMap fun p => ix.walk rest (c ++ [p])

def Index.walkAt (ix : Index) (steps : List Rules.Step) (s : Placed) : List Visit :=
  match steps with
  | [] => []
  | st :: rest => if st.takes [] s then ix.walk rest [s] else []

def Visit.chain? : Visit → Option (List Placed)
  | .done c => some c
  | .step .. => none

def Visit.stuck? : Visit → Option (List Placed × List String)
  | .step st c true => some (c, st.types)
  | _ => none

/-! ## Gaps -/

def held (S : Scan) : List Held :=
  let byId := lookup (some ·.id) S.placed
  S.gaps.map fun g => (g, match g with | .form i => byId.get i | _ => [])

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

/-- The gap stands for the step that the walk got to. -/
def Visit.stands (h : Held) : Visit → Bool
  | .step st c _ => Rules.stands st c h
  | .done _ => false

def names (q : Question) : Gap → Bool
  | .question b => b.question == q
  | _ => false

end Mitos.Impl.Rules
