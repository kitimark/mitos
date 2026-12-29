module

public import Mitos.Answer

@[expose] public section

/-!
# The search: breadth first

No theorem about an answer needs this file.
-/

namespace Mitos
open Std

/-- One hop to a state. If it is new, it gets its mark and waits for the next round. -/
def visit (d : Nat) (s : State) : Marks × Array State → Link × State → Marks × Array State
  | (m, new), (l, t) => if m.contains t then (m, new) else (m.insert t ⟨d, some (s, l)⟩, new.push t)

/-- One round: all hops from the states of `front`, which are the ones at depth `d`. -/
def round (G : Graph) (q : Query) (d : Nat) (front : Array State) (m : Marks) : Marks × Array State :=
  front.foldl (fun acc s => (G.next q s).foldl (visit (d + 1) s) acc) (m, #[])

/-- Round after round, until one finds nothing new. The first number is how many rounds are left. -/
def rounds (G : Graph) (q : Query) : Nat → Nat → Array State → Marks → Marks
  | 0, _, _, m => m
  | n + 1, d, front, m => if front.isEmpty then m else
    let (m, new) := round G q d front m
    rounds G q n (d + 1) new m

/-- Breadth first. A state that is not a start is the target of a wire with the far end of a link, so there are at most
`wires * links` of them, and each round but the last one finds one. -/
def search (G : Graph) (q : Query) (starts : List State) : Marks :=
  rounds G q (q.wires.length * G.ledger.links.length + 1) 0 starts.toArray (starts.foldl (fun m s => m.insert s ⟨0, none⟩) ∅)

/-- It is never `none`: see `ask_isSome` in `Mitos.Search`. The check runs all the same, so no answer rests on that proof. -/
def ask (G : Graph) (q : Query) (starts : List State) : Option (Answer G q starts) :=
  let m := search G q starts
  if h : (rooted starts m && grounded G q starts m && closed G q m) = true then some ⟨m, h⟩ else none

end Mitos
