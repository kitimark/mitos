module

public import Mitos.Walk

public section

/-!
# Prototype: a checked solution of the function-value constraints of the Go reader

The reader prints what the code lets go where. `Has` is the least solution of that. A claimed solution passes a small
check, and then nothing that a value can be is missing from the links. Nothing here knows Go.
-/

namespace Mitos.Flow
open Std

abbrev Node := Nat
/-- `(to, src)`: all that is in `src` is in `to` too. -/
abbrev Edge := Node × Node

/-- What the reader read in the code, as numbers. -/
structure System where
  /-- Each function is in itself. -/
  funs : List Node
  edges : List Edge
  /-- If the function `f` arrives at the place, the edges `fires f` hold too. A call of what is in a place is one, and so is
  a library that can call it. -/
  doors : List (Node × (Node → List Edge))

/-- The least solution: which functions a place can hold. -/
inductive Has (S : System) : Node → Node → Prop where
  | self {f} : f ∈ S.funs → Has S f f
  | edge {a b f} : (a, b) ∈ S.edges → Has S b f → Has S a f
  | door {p fires g a b f} : (p, fires) ∈ S.doors → Has S p g → (a, b) ∈ fires g → Has S b f → Has S a f

/-- What flows where, once it is known who is called. -/
def Flows (S : System) (e : Edge) : Prop :=
  e ∈ S.edges ∨ ∃ p fires, (p, fires) ∈ S.doors ∧ ∃ g, Has S p g ∧ e ∈ fires g

abbrev Claim := HashMap Node (HashSet Node)
@[expose] def Claim.at_ (m : Claim) (n : Node) : HashSet Node := m.getD n ∅

/-- All that the claimed solution lets flow. These are the links that are printed. -/
def System.flows (S : System) (m : Claim) : List Edge :=
  S.edges ++ S.doors.flatMap fun (p, fires) => (m.at_ p).toList.flatMap fires

def System.closed (S : System) (m : Claim) : Bool :=
  (S.funs.all fun f => (m.at_ f).contains f) &&
  (S.flows m).all fun (a, b) => (m.at_ b).toList.all ((m.at_ a).contains ·)

variable {S : System} {m : Claim}

theorem mem_flows {e : Edge} :
    e ∈ S.flows m ↔ e ∈ S.edges ∨ ∃ p fires, (p, fires) ∈ S.doors ∧ ∃ g, g ∈ m.at_ p ∧ e ∈ fires g := by
  simp [System.flows, List.mem_flatMap, Prod.exists]

theorem closed_step (h : S.closed m = true) {a b f : Node} (he : (a, b) ∈ S.flows m) (hf : f ∈ m.at_ b) : f ∈ m.at_ a := by
  simp only [System.closed, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 (a, b) he f (HashSet.mem_toList.2 hf)

/-- **Nothing is missing.** A claim that passes the check has all that the least solution has. -/
theorem has_of_closed (h : S.closed m = true) {n f : Node} (r : Has S n f) : f ∈ m.at_ n := by
  induction r with
  | self hf => simp only [System.closed, Bool.and_eq_true, List.all_eq_true] at h; exact h.1 _ hf
  | edge he _ ih => exact closed_step h (mem_flows.2 (.inl he)) ih
  | door hd _ he _ ig ih => exact closed_step h (mem_flows.2 (.inr ⟨_, _, hd, _, ig, he⟩)) ih

/-- The links of one unit, as `mitos` keeps them. -/
def System.part (S : System) (m : Claim) (unit : String) (name : Node → String) : Part :=
  { unit, read := ["can-be"], links := (S.flows m).map fun (a, b) => ⟨"can-be", name a, name b, ""⟩ }

/-- What is true in the code, if the reader read its constraints right. -/
def System.world (S : System) (name : Node → String) : World :=
  fun l => ∃ a b, Flows S (a, b) ∧ l = ⟨"can-be", name a, name b, ""⟩

/-- **The part tells the truth**, which the core asks of each reader. So this is no longer trusted for `can-be`. -/
theorem part_true (h : S.closed m = true) (g : Groups) (unit : String) (name : Node → String) :
    (S.part m unit name).True g (S.world name) := by
  rintro _ ⟨a, b, hf, rfl⟩ -
  refine .inl (List.mem_map.2 ⟨(a, b), mem_flows.2 ?_, rfl⟩)
  exact hf.imp id fun ⟨p, fires, hd, g, hg, he⟩ => ⟨p, fires, hd, g, has_of_closed h hg, he⟩

/-- The world of the links has the meaning that is wanted: what a place can hold is reached from it. -/
theorem reach_of_has (name : Node → String) {n f : Node} (r : Has S n f) :
    Reach ⟨[⟨"code", "can-be", false, "code"⟩], fun _ => false⟩ (S.world name) [⟨"code", name n⟩] ⟨"code", name f⟩ := by
  have one {a b f} (he : Flows S (a, b)) (ih : Reach ⟨[⟨"code", "can-be", false, "code"⟩], fun _ => false⟩ (S.world name) [⟨"code", name b⟩] ⟨"code", name f⟩) :
      Reach ⟨[⟨"code", "can-be", false, "code"⟩], fun _ => false⟩ (S.world name) [⟨"code", name a⟩] ⟨"code", name f⟩ :=
    ((Reach.here List.mem_cons_self).hop ⟨a, b, he, rfl⟩ ⟨rfl, _, List.mem_cons_self, rfl, rfl, rfl, rfl⟩).trans ih
  induction r with
  | self _ => exact .here List.mem_cons_self
  | edge he _ ih => exact one (.inl he) ih
  | door hd hg he _ _ ih => exact one (.inr ⟨_, _, hd, _, hg, he⟩) ih

/-! ### The calls of the reader for Go, as doors -/

/-- A parameter or a result that holds a function. A slice, a map, a channel or a pointer is `shared`, so what one side puts
in is there for the other. -/
structure Port where
  node : Node
  shared : Bool

def into (to src : Option Port) : List Edge := match to, src with
  | some a, some b => (a.node, b.node) :: if a.shared || b.shared then [(b.node, a.node)] else []
  | _, _ => []

/-- `join`: the arguments go to the parameters, and the results come back. -/
def bind (sig : HashMap Node (List (Option Port) × List (Option Port))) (args results : List (Option Port)) (f : Node) : List Edge :=
  match sig[f]? with
  | none => []
  | some (ps, rs) => (ps.zip args).flatMap (fun (p, a) => into p a) ++ (rs.zip results).flatMap (fun (r, x) => into x r)

/-- info: 'Mitos.Flow.part_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms part_true

/-! ### A run on real facts -/

def ports (s : String) : List (Option Port) := ((s.splitOn " ").filter (· != "")).map fun w =>
  if w == "-" then none else some ⟨(w.dropEndWhile (· == '~')).toNat?.getD 0, w.endsWith "~"⟩

def nats (s : String) : List Nat := (s.splitOn " ").filterMap (·.toNat?)

structure Read where
  name : String := ""
  funs : List Node := []
  edges : List Edge := []
  sig : HashMap Node (List (Option Port) × List (Option Port)) := {}
  calls : List (Node × List (Option Port) × List (Option Port)) := []
  given : List (Node × String) := []
  gives : HashMap (String × Node) (List Edge) := {}
  claim : Claim := {}

def Read.line (r : Read) (l : String) : Read :=
  let rest := (l.drop 2).copy
  let two := (rest.splitOn " /")
  let head := (rest.splitOn " ").headD ""
  let n := head.toNat?.getD 0
  let tail := " ".intercalate ((rest.splitOn " ").drop 1)
  match l.front with
  | 'f' => { r with funs := n :: r.funs, claim := r.claim.insert n {n}, sig := r.sig.insert n ((ports (two.headD "")).drop 1, ports (two.getD 1 "")) }
  | 'e' => match nats rest with | [a, b] => { r with edges := (a, b) :: r.edges } | _ => r
  | 'c' => { r with calls := (n, (ports (two.headD "")).drop 1, ports (two.getD 1 "")) :: r.calls }
  | 'g' => { r with given := (n, tail) :: r.given }
  | 'w' => match rest.splitOn " " with
    | who :: f :: es => { r with gives := r.gives.insert (who, f.toNat?.getD 0) (es.filterMap fun e => match e.splitOn "," with
        | [a, b] => some (a.toNat?.getD 0, b.toNat?.getD 0) | _ => none) }
    | _ => r
  | 'p' => { r with claim := r.claim.insert n (HashSet.ofList (nats tail)) }
  | _ => r

def Read.system (r : Read) : System :=
  { funs := r.funs, edges := r.edges
    doors := r.calls.map (fun (p, as, rs) => (p, bind r.sig as rs)) ++ r.given.map fun (p, who) => (p, fun f => r.gives.getD (who, f) []) }

end Mitos.Flow

open Mitos.Flow in
def main (args : List String) : IO Unit := do
  let t0 ← IO.monoMsNow
  let text ← IO.FS.readFile (args.headD "")
  let units := (text.splitOn "\nm ").map fun u => (((u.splitOn "\n").headD ""), (u.splitOn "\n").drop 1)
  for (name, ls) in units do
    let r := ls.foldl (fun r l => if l.isEmpty then r else r.line l) ({} : Read)
    let S := r.system
    let ok := S.closed r.claim
    -- a claim without one member, as a solver with a mistake would give it
    let cut := r.claim.toList.find? fun (n, s) => s.size > 0 && !r.funs.contains n && S.edges.any fun (a, b) => a == n && (r.claim.at_ b).size > 0
    let bad := cut.elim r.claim fun (n, _) => r.claim.insert n ∅
    IO.println s!"{name}: closed {ok}, flows {(S.flows r.claim).length} (printed edges {r.edges.length}), with one place emptied: {if cut.isSome then toString (S.closed bad) else "-"}"
  IO.println s!"{(← IO.monoMsNow) - t0} ms"
