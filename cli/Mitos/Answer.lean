module

public import Mitos.Graph

@[expose] public section

/-!
# What an answer is: marks that pass a small check, and the holes that open it

The check looks at one number per state. Who found the marks does not matter.
-/

namespace Mitos
open Std

/-- How far a state is, and the hop that leads there on a shortest way. -/
structure Mark where
  depth : Nat
  parent : Option (State × Link) := none

abbrev Marks := HashMap State Mark

/-- Each start is marked 0. -/
def rooted (starts : List State) (m : Marks) : Bool := starts.all fun s => m[s]?.any (·.depth == 0)

/-- Each mark is a start, or one true hop after a mark that is one nearer. -/
def grounded (G : Graph) (q : Query) (starts : List State) (m : Marks) : Bool :=
  m.toList.all fun (t, k) => match k.parent with
    | none => k.depth == 0 && starts.contains t
    | some (s, l) => G.set.contains l && decide (Takes q s t l) && m[s]?.any (·.depth + 1 == k.depth)

/-- Each hop from a mark ends at a mark that is at most one further. -/
def closed (G : Graph) (q : Query) (m : Marks) : Bool :=
  m.toList.all fun (s, k) => (G.next q s).all fun (_, t) => m[t]?.any (·.depth ≤ k.depth + 1)

/-- An answer is marks that passed the check. -/
structure Answer (G : Graph) (q : Query) (starts : List State) where
  marks : Marks
  ok : (rooted starts marks && grounded G q starts marks && closed G q marks) = true

namespace Answer
variable {G : Graph} {q : Query} {starts : List State} (a : Answer G q starts)

def states : List State := a.marks.toList.map (·.1)

/-- The relations that the walk followed. Only these have to be read. -/
def rels : List String :=
  let ss := a.states
  ((q.wires.filter fun w => ss.any (·.point == w.source)).map (·.rel)).eraseDups

/-- The holes that a lookup of this answer falls into. -/
def holes : List Hole :=
  let ss := a.states
  (G.ledger.holes a.rels).filter fun h => q.wires.any fun w => w.rel == h.rel &&
    ss.any fun s => w.source == s.point && (h.side w.given).has G.ledger.inGroup s.name

/-! A real project has 28,000 holes and 900 states, but only 1,100 groups. So the program looks at each group once. -/

/-- `f` at each of `ks`, worked out once. -/
def memo {α β : Type} [BEq α] [Hashable α] (f : α → β) (ks : List α) : HashMap α β :=
  ks.foldl (fun m k => if m.contains k then m else m.insert k (f k)) ∅

/-- `f k`, from the table if it is there. -/
def fromTable {α β : Type} [BEq α] [Hashable α] (f : α → β) (m : HashMap α β) (k : α) : β :=
  match m[k]? with
  | some v => v
  | none => f k

theorem fromTable_memo {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] (f : α → β) (ks : List α) :
    fromTable f (memo f ks) = f := by
  suffices h : ∀ m : HashMap α β, (∀ (k : α) (v : β), m[k]? = some v → v = f k) → ∀ (k : α) (v : β),
      (ks.foldl (fun m k => if m.contains k then m else m.insert k (f k)) m)[k]? = some v → v = f k by
    funext k; unfold fromTable; split
    · next v hv => exact h ∅ (by simp) k v hv
    · rfl
  induction ks with
  | nil => exact fun m hm => hm
  | cons x xs ih =>
    intro m hm
    refine ih _ fun k v hk => ?_
    dsimp only at hk
    split at hk
    · exact hm k v hk
    · rw [HashMap.getElem?_insert] at hk; split at hk
      · next e => cases eq_of_beq e; cases hk; rfl
      · exact hm k v hk

/-- `holes`, with a table of the regions for each wire. -/
def holesOnce : List Hole :=
  let hs := G.ledger.holes a.rels
  let names := fun p : String => (a.states.filter (p == ·.point)).map (·.name)
  let tables := q.wires.map fun w =>
    let ns := names w.source
    let f := fun r : Region => ns.any (r.has G.ledger.inGroup)
    (w, fromTable f (memo f ((hs.filter (w.rel == ·.rel)).map (·.side w.given))))
  hs.filter fun h => tables.any fun (w, f) => w.rel == h.rel && f (h.side w.given)

/-- The program runs `holesOnce`, and what is proved of `holes` holds for it. -/
@[csimp] theorem holes_eq_once : @holes = @holesOnce := by
  funext G q starts a
  simp only [holes, holesOnce, fromTable_memo, List.any_map, List.any_filter, Function.comp_def]

/-- info: 'Mitos.Answer.holes_eq_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms holes_eq_once

def complete : Bool := a.holes.isEmpty

/-- What a complete answer has to trust. -/
def given : List Part := G.ledger.given a.rels

end Answer

end Mitos
