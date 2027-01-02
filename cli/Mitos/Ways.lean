module

public import Mitos.Sound

@[expose] public section

/-!
# The ways, the hops and the dead ends of an answer
-/

namespace Mitos
open Std

namespace Answer
variable {G : Graph} {q : Query} {starts : List State} (a : Answer G q starts) {W : World}

/-- Nearest first. -/
def nearest : List (State × Nat) :=
  (a.marks.toList.map fun (s, k) => (s, k.depth)).mergeSort fun x y =>
    x.2 < y.2 || x.2 == y.2 && decide (x.1.name ≤ y.1.name)

def wayBack : Nat → State → List (State × Link) → List (State × Link)
  | 0, _, acc => acc
  | d + 1, t, acc => match a.marks[t]?.bind (·.parent) with
    | none => acc
    | some (s, l) => wayBack d s ((t, l) :: acc)

/-- One shortest way to `t`: each state after the start, with the link that leads to it. -/
def way (t : State) : List (State × Link) := a.wayBack ((a.marks[t]?.map (·.depth)).getD 0) t []

/-- Each hop from a state of the answer, those from the nearest states first. -/
def hops : List (State × Link × State) := a.nearest.flatMap fun (s, _) => (G.next q s).map fun x => (s, x.1, x.2)

/-- Reached states that had to lead on and do not. -/
def stuck (must : State → Bool) : List State := a.states.filter fun s => must s && (G.next q s).isEmpty

end Answer

/-- These links, one after the other, lead from `s` to `t`. -/
def Chain (q : Query) (L : Ledger) : State → List (State × Link) → State → Prop
  | s, [], t => s = t
  | s, (u, l) :: r, t => l ∈ L.links ∧ Takes q s u l ∧ Chain q L u r t

/-- So where they lead is reached, in as many links more. -/
theorem Chain.reachIn {q L starts} : ∀ {r s t n}, ReachIn q (· ∈ L.links) starts n s → Chain q L s r t →
    ReachIn q (· ∈ L.links) starts (n + r.length) t
  | [], _, _, _, h, hc => by cases hc; exact h
  | (_, _) :: r, _, _, n, h, ⟨hl, ht, hc⟩ => by
    have := Chain.reachIn (h.hop hl ht) hc
    rwa [List.length_cons, show n + (r.length + 1) = n + 1 + r.length by omega]

namespace Answer
variable {G : Graph} {q : Query} {starts : List State} (a : Answer G q starts)

private theorem back_chain : ∀ (d : Nat) (x : State) (k : Mark) acc z, a.marks[x]? = some k → k.depth = d →
    Chain q G.ledger x acc z → ∃ s ∈ starts, Chain q G.ledger s (a.wayBack d x acc) z ∧ (a.wayBack d x acc).length = d + acc.length := by
  intro d
  induction d with
  | zero =>
    intro x k acc z h hd hc
    rcases a.mark h with ⟨-, hs⟩ | ⟨_, _, _, -, -, _, _, hn⟩
    · exact ⟨x, hs, hc, by simp [wayBack]⟩
    · omega
  | succ d ih =>
    intro x k acc z h hd hc
    rcases a.mark h with ⟨h0, -⟩ | ⟨s, l, hp, hl, ht, ks, hs, hn⟩
    · omega
    · obtain ⟨s0, h0, h1, h2⟩ := ih s ks ((x, l) :: acc) z hs (by omega) ⟨hl, ht, hc⟩
      refine ⟨s0, h0, ?_⟩
      simp only [wayBack, h, Option.bind_some, hp]
      exact ⟨h1, by rw [h2, List.length_cons]; omega⟩

/-- **The way that is shown is one, and no known way is shorter.** -/
theorem way_shortest {t : State} (h : t ∈ a.states) : ∃ s ∈ starts, Chain q G.ledger s (a.way t) t ∧
    ∀ n, ReachIn q (· ∈ G.ledger.links) starts n t → (a.way t).length ≤ n := by
  obtain ⟨k, hk⟩ := a.mem_states.1 h
  obtain ⟨s, hs, hc, hl⟩ := a.back_chain k.depth t k [] t hk rfl rfl
  refine ⟨s, hs, by simpa [way, hk] using hc, fun n hn => ?_⟩
  obtain ⟨k', hk', hd⟩ := a.least hn
  rw [hk] at hk'; cases hk'
  simp only [way, hk, Option.map_some, Option.getD_some, hl, List.length_nil]; omega

end Answer

end Mitos
