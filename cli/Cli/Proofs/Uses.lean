module

public import Cli.DirectText
public import Cli.Proofs.Homes
public import Cli.Proofs.Unique
import all Cli.Found.Basic
import all Cli.Start
import all Cli.Homes
import all Cli.Direct
import all Cli.DirectText

public section

/-!
# What `mitos uses` lists

`Mitos/Direct.lean` proves that no step is missing in a complete answer. The program then shows less than each step: a user once for each line, and
not what a declaration does with its own parts. Here it is proved that nothing else goes.
-/

namespace Cli
open Mitos Std

/-- One round of `users`. -/
private abbrev round (row whole : State → State) (start : State) (starts : List State) (r : HashSet (State × String) × Array Hop) (x : State × Link × State) :
    HashSet (State × String) × Array Hop :=
  let u := row (shownState x.2.2)
  if r.1.contains (u, x.2.1.at_) || ownUse whole start starts x.1 x.2.2 then r else (r.1.insert (u, x.2.1.at_), r.2.push (⟨shownState x.1, x.2.1, u⟩ : Hop))

private theorem round_keeps {row whole start starts} (xs : List (State × Link × State)) : ∀ (r : HashSet (State × String) × Array Hop), ∀ u ∈ r.2,
    u ∈ (xs.foldl (round row whole start starts) r).2 := by
  induction xs with
  | nil => intro _ u hu; exact hu
  | cons y ys ih =>
    intro r u hu
    simp only [List.foldl_cons]
    refine ih _ u ?_
    unfold round
    dsimp only
    split
    · exact hu
    · exact Array.mem_push_of_mem _ hu

/-- **Each step has its user in the list**, with the same line, but for what a declaration does with its own parts. -/
theorem users_all {row whole : State → State} {start : State} {starts : List State} {steps : List (State × Link × State)} {s t : State} {l : Link}
    (h : (s, l, t) ∈ steps) : ownUse whole start starts s t = true ∨ ∃ u ∈ users row whole start starts steps, u.after = row (shownState t) ∧ u.link.at_ = l.at_ := by
  suffices key : ∀ (r : HashSet (State × String) × Array Hop), (∀ x ∈ r.1, ∃ u ∈ r.2, u.after = x.1 ∧ u.link.at_ = x.2) →
      ownUse whole start starts s t = true ∨ ∃ u ∈ (steps.foldl (round row whole start starts) r).2, u.after = row (shownState t) ∧ u.link.at_ = l.at_ by
    simpa only [users, Array.mem_toList_iff] using key (∅, #[]) (by simp)
  induction steps with
  | nil => cases h
  | cons x xs ih =>
    intro r hs
    simp only [List.foldl_cons]
    by_cases hc : (r.1.contains (row (shownState x.2.2), x.2.1.at_) || ownUse whole start starts x.1 x.2.2) = true
    · rw [show round row whole start starts r x = r from ite_eq_left hc]
      rcases List.mem_cons.1 h with rfl | h
      · rcases Bool.or_eq_true_iff.1 hc with hc | hc
        · obtain ⟨u, hu, h1⟩ := hs _ (HashSet.mem_iff_contains.2 hc)
          exact .inr ⟨u, round_keeps xs r u hu, h1⟩
        · exact .inl hc
      · exact ih h r hs
    · rw [show round row whole start starts r x = _ from ite_eq_right hc]
      rcases List.mem_cons.1 h with rfl | h
      · exact .inr ⟨_, round_keeps xs _ _ Array.mem_push_self, rfl, rfl⟩
      · refine ih h _ fun x hx => ?_
        rcases HashSet.mem_insert.1 hx with hx | hx
        · cases eq_of_beq hx; exact ⟨_, Array.mem_push_self, rfl, rfl⟩
        · obtain ⟨u, hu, h1⟩ := hs x hx; exact ⟨u, Array.mem_push_of_mem _ hu, h1⟩

/-- `b` is `a`, or a function around it. -/
inductive Within : Name → Name → Prop where
  | here (n) : Within n n
  | up {a b c} (h : around a = some b) (hb : Within b c) : Within a c

theorem around_shorter {a b : String} (h : around a = some b) : b.length < a.length := by
  unfold around at h
  split at h
  · cases h
  · simp only [Option.filter_eq_some_iff, decide_eq_true_eq] at h
    exact h.2

/-- **A function without a name goes only if one around it has a row with the same line.** -/
theorem oneLine_all {hops : List Hop} : ∀ {h : Hop}, h ∈ hops → ∃ u ∈ oneLine hops, Within h.after.name u.after.name ∧ u.link.at_ = h.link.at_ := by
  suffices ∀ (n : Nat) (h : Hop), h.after.name.length = n → h ∈ hops → ∃ u ∈ oneLine hops, Within h.after.name u.after.name ∧ u.link.at_ = h.link.at_ from by
    intro h hm; exact this _ _ rfl hm
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro h hn hm
    by_cases hk : h ∈ oneLine hops
    · exact ⟨h, hk, .here _, rfl⟩
    · have hk : (around h.after.name).any (fun n => (HashSet.ofList (hops.map fun h => (h.after.name, h.link.at_))).contains (n, h.link.at_)) = true := by
        simpa [oneLine, hm] using hk
      obtain ⟨m, ha, hc⟩ : ∃ m, around h.after.name = some m ∧ (HashSet.ofList (hops.map fun h => (h.after.name, h.link.at_))).contains (m, h.link.at_) = true := by
        cases hx : around h.after.name with
        | none => rw [hx] at hk; cases hk
        | some m => rw [hx] at hk; exact ⟨m, rfl, hk⟩
      rw [HashSet.contains_ofList] at hc
      obtain ⟨u, hu, he⟩ := List.mem_map.1 (List.contains_iff_mem.1 hc)
      simp only [Prod.mk.injEq] at he
      obtain ⟨v, hv, h1, h2⟩ := ih _ (hn ▸ he.1 ▸ around_shorter ha) u rfl hu
      exact ⟨v, hv, .up ha (he.1 ▸ h1), h2.trans he.2⟩

theorem unique_nil {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] {xs : List α} (h : unique xs = []) : xs = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun x hx => by have := mem_unique.2 hx; simp [h] at this

/-- How a true use can be in an answer without a row of its own. -/
inductive Shown (w : Wired) (homes : Homes) (start : State) (back : Bool) (scope : Scope) (d : Direct) (s t : State) (l : Link) : Prop where
  /-- It has a row with its line. The name there is the declaration that the user is a part of, or a function around it. -/
  | row (u : Hop) (h : u ∈ d.hops ++ d.anywhere) (name : Within (w.rowName back t.name) u.after.name) (line : u.link.at_ = l.at_)
  /-- It is what a declaration does with its own parts. -/
  | own (h : ownUse (fun s => { s with name := w.written.whole s.name }) start (w.starts start back) s t = true)

/-- **The things whose users an answer lists**, in a world `W`. For "who uses it": first what the start can be when the code runs, and then what can be
one of these. For a signature: all that has the same one. -/
@[expose] def Wired.Counts (w : Wired) (homes : Homes) (start : State) (back signature : Bool) (W : World) (s : State) : Prop :=
  ∃ m, Reach (w.first homes start back signature) W (w.starts start back) m ∧ Reach (w.second homes start back signature) W [m] s

/-- For a signature that is one walk in both directions. -/
theorem Wired.counts_signature {w : Wired} {homes : Homes} {start : State} {back : Bool} {W : World} {s : State} :
    w.Counts homes start back true W s ↔ Reach (w.same homes start back) W (w.starts start back) s := by
  constructor
  · rintro ⟨m, ⟨_, h⟩, hr⟩
    cases h with
    | here hm => exact .of_mem hm hr
    | hop _ _ ht => obtain ⟨-, _, hw, -⟩ := ht; simp [Wired.first] at hw
  · intro h
    obtain ⟨m, hm, h⟩ := h.from_one
    exact ⟨m, .here hm, h⟩

/-- Each row of a list has its user and its line in the list that is printed. -/
theorem Wired.listed_all {w : Wired} {back : Bool} {start : State} {starts : List State} {steps : List (State × Link × State)} {s t : State} {l : Link} (h : (s, l, t) ∈ steps) :
    ownUse (fun s => { s with name := w.written.whole s.name }) start starts s t = true ∨
      ∃ u ∈ w.listed back start starts steps, Within (w.rowName back t.name) u.after.name ∧ u.link.at_ = l.at_ := by
  have hs := List.mem_append.2 (List.mem_partition (p := fun ((s, _, _) : State × Link × State) => shownState s == start) |>.1 h)
  rcases users_all (row := fun s => { s with name := w.rowName back s.name }) (whole := fun s => { s with name := w.written.whole s.name }) (start := start) (starts := starts) hs with ho | ⟨u, hu, hn, hat⟩
  · exact .inl ho
  obtain ⟨v, hv, h1, h2⟩ := oneLine_all hu
  exact .inr ⟨v, List.mem_mergeSort.2 hv, by rw [hn] at h1; exact h1, h2.trans hat⟩

/-- **Each true use from the folder is in the answer, or a hole that the answer names hides a true link that nobody found.** `W u` is what is true in the
unit `u`, `real` who is really in each group, and `file n` the file that `n` is really written in. The readers have to tell the truth, also about places. -/
theorem Wired.direct_or {w : Wired} {homes : Homes} {texts : List (String × Option String)} {start : State} {back signature : Bool} {scope : Scope} {d : Direct}
    (h : w.directOf homes texts start back signature scope = some d)
    {W : String → World} {real : Groups} {file : Name → Path}
    (hg : ∀ g n, real g n = true → w.graph.ledger.inGroup g n = true) (hp : homes.True file real) (hf : ∀ c ∈ scope.folders, c.isFile = false → ∀ n, c.path ≠ file n)
    (ht : ∀ p ∈ w.graph.ledger.parts, p.True real (W p.unit))
    {s t : State} {l : Link} (hr : w.Counts homes start back signature (fun l => ∃ u ∈ w.graph.ledger.units, W u l) s)
    (hl : ∃ u ∈ w.graph.ledger.units, W u l) (hT : Takes (w.step homes start back) s t l) (hn : scope.Has (file t.name)) :
    Shown w homes start back scope d s t l ∨
      ∃ o ∈ d.holes, ∃ x, (∃ u ∈ w.graph.ledger.units, W u x) ∧ x ∉ w.graph.ledger.links ∧ o.covers w.graph.ledger.inGroup x = true := by
  simp only [Wired.directOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, _, -, a₀, -, a, -, _, -, _, -, _, -, h⟩ := h
  subst h
  obtain ⟨m, hm, hr⟩ := hr
  have hs := Answer.steps_after_or (w.step homes start back) (homes.region scope) a₀ a (W := W) (real := real) (In := fun n => scope.Has (file n))
    hg (Homes.region_wide hp hf) (fun p hp => by
    rcases List.mem_cons.1 (List.mem_filter.1 hp).1 with he | h
    · have := (List.mem_filter.1 hp).2
      simp [he, unreadPart] at this
    · exact ht p h) hm hr hl hT hn
  rcases hs with hs | ⟨o, ho, x, hx, hk, hc⟩
  · refine .inl ?_
    rcases w.listed_all (back := back) (start := start) (starts := w.starts start back) hs with ho | ⟨v, hv, h1, h2⟩
    · exact .own ho
    refine .row v ?_ h1 h2
    simp only [List.mem_append]
    exact (List.mem_partition.1 hv).symm
  · exact .inr ⟨o, ho, x, hx, by simpa [Graph.more, Ledger.links, unreadPart_links] using hk, hc⟩

/-- **An answer of `mitos uses` without a hole lacks no use.** -/
theorem Wired.direct_all {w : Wired} {homes : Homes} {texts : List (String × Option String)} {start : State} {back signature : Bool} {scope : Scope} {d : Direct}
    (h : w.directOf homes texts start back signature scope = some d) (hc : d.complete = true)
    {W : String → World} {real : Groups} {file : Name → Path}
    (hg : ∀ g n, real g n = true → w.graph.ledger.inGroup g n = true) (hp : homes.True file real) (hf : ∀ c ∈ scope.folders, c.isFile = false → ∀ n, c.path ≠ file n)
    (ht : ∀ p ∈ w.graph.ledger.parts, p.True real (W p.unit))
    {s t : State} {l : Link} (hr : w.Counts homes start back signature (fun l => ∃ u ∈ w.graph.ledger.units, W u l) s)
    (hl : ∃ u ∈ w.graph.ledger.units, W u l) (hT : Takes (w.step homes start back) s t l) (hn : scope.Has (file t.name)) :
    Shown w homes start back scope d s t l :=
  (w.direct_or h hg hp hf ht hr hl hT hn).resolve_right (by simp [Direct.complete] at hc; simp [hc.1])

/-- **What a type checker resolves is listed, whatever else is not known.** `Resolved` stands for the links that it resolves, and `hk` says that the reader prints each of them.
`ht` says that the reader tells the truth, with a hole for what it leaves out, and `hp` that it tells the truth about places. All three are tested on code and not proved. The
things that count as one have to be joined by such links too. Nothing is said here of a use that the checker does not resolve: an answer lists the places where one can be, as far
as the reader sees them (`lacks_resolved`). -/
theorem Wired.direct_resolved {w : Wired} {homes : Homes} {texts : List (String × Option String)} {start : State} {back signature : Bool} {scope : Scope} {d : Direct}
    (h : w.directOf homes texts start back signature scope = some d)
    {W : String → World} {real : Groups} {file : Name → Path} {Resolved : Link → Prop}
    (hk : ∀ x, (∃ u ∈ w.graph.ledger.units, W u x) → Resolved x → x ∈ w.graph.ledger.links)
    (hg : ∀ g n, real g n = true → w.graph.ledger.inGroup g n = true) (hp : homes.True file real) (hf : ∀ c ∈ scope.folders, c.isFile = false → ∀ n, c.path ≠ file n)
    (ht : ∀ p ∈ w.graph.ledger.parts, p.True real (W p.unit))
    {s t : State} {l : Link} (hr : w.Counts homes start back signature (fun l => ∃ u ∈ w.graph.ledger.units, W u l ∧ Resolved l) s)
    (hl : ∃ u ∈ w.graph.ledger.units, W u l) (hl' : Resolved l) (hT : Takes (w.step homes start back) s t l) (hn : scope.Has (file t.name)) :
    Shown w homes start back scope d s t l := by
  obtain ⟨u, hu, hl⟩ := hl
  -- The same readers tell the truth about the world that has only these links.
  refine (w.direct_or h (W := fun u l => W u l ∧ Resolved l) hg hp hf (fun p hp l hl => ht p hp l hl.1) hr ⟨u, hu, hl, hl'⟩ hT hn).resolve_right ?_
  rintro ⟨_, _, x, ⟨v, hv, hx, hx'⟩, hn, _⟩
  exact hn (hk x ⟨v, hv, hx⟩ hx')

/-- info: 'Cli.Wired.direct_resolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Wired.direct_resolved

/-- info: 'Cli.Wired.direct_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Wired.direct_all

end Cli
