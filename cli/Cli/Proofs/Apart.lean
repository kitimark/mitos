module

public import Cli.Proofs.Uses
import all Cli.Found.Basic
import all Cli.Direct

public section

/-!
# "Who uses it" and "what must I edit" are one list in two parts

`mitos uses A` lists the users of `A`, and says how many more the answer for the signature has. Here it is proved that the two together have each row of that
answer, and what the first part has.
-/

namespace Cli
open Mitos Std

/-- The rows that some steps give: a user and a line, without what a declaration does with its own parts. -/
def Gives (row whole : State → State) (start : State) (own starts : List State) (steps : List (State × Link × State)) (k : State × String) : Prop :=
  ∃ s l t, (s, l, t) ∈ steps ∧ ownUse whole start own starts s t = false ∧ k = (row (shownState t), l.at_)

/-- Each row of `users` is one step of the list. -/
theorem users_from {row whole : State → State} {start : State} {own starts : List State} {steps : List (State × Link × State)} {u : Hop}
    (h : u ∈ users row whole start own starts steps) :
    ∃ s t, (s, u.link, t) ∈ steps ∧ ownUse whole start own starts s t = false ∧ u.before = shownState s ∧ u.after = row (shownState t) := by
  suffices key : ∀ (all : List (State × Link × State)) (r : HashSet (State × String) × Array Hop), (∀ x ∈ steps, x ∈ all) →
      (∀ u ∈ r.2, ∃ s t, (s, u.link, t) ∈ all ∧ ownUse whole start own starts s t = false ∧ u.before = shownState s ∧ u.after = row (shownState t)) →
      ∀ u ∈ (steps.foldl (fun (seen, out) (s, l, t) =>
        let u := row (shownState t)
        if seen.contains (u, l.at_) || ownUse whole start own starts s t then (seen, out) else (seen.insert (u, l.at_), out.push (⟨shownState s, l, u⟩ : Hop))) r).2,
        ∃ s t, (s, u.link, t) ∈ all ∧ ownUse whole start own starts s t = false ∧ u.before = shownState s ∧ u.after = row (shownState t) by
    exact key steps (∅, #[]) (fun _ h => h) (by simp) u (by simpa only [users, Array.mem_toList_iff] using h)
  clear h
  induction steps with
  | nil => exact fun _ _ _ hr => hr
  | cons x xs ih =>
    obtain ⟨s, l, t⟩ := x
    intro all r hs hr
    simp only [List.foldl_cons]
    refine ih all _ (fun y hy => hs y (.tail _ hy)) ?_
    split
    · exact hr
    · next hc =>
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
      intro u hu
      rcases Array.mem_push.1 hu with hu | rfl
      · exact hr u hu
      · exact ⟨s, t, hs _ List.mem_cons_self, hc.2, rfl, rfl⟩

private theorem mem_users_key {row whole : State → State} {start : State} {own starts : List State} {steps : List (State × Link × State)} {k : State × String} :
    (∃ u ∈ users row whole start own starts steps, u.key = k) ↔ Gives row whole start own starts steps k := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨s, t, h, ho, -, ha⟩ := users_from hu
    exact ⟨s, u.link, t, h, ho, by simp [Hop.key, ha]⟩
  · rintro ⟨s, l, t, h, ho, rfl⟩
    rcases users_all (row := row) (whole := whole) (start := start) (own := own) (starts := starts) h with h | ⟨u, hu, h1, h2⟩
    · rw [ho] at h; cases h
    · exact ⟨u, hu, by simp [Hop.key, h1, h2]⟩

private theorem users_congr {row whole : State → State} {start : State} {own starts : List State} {xs ys : List (State × Link × State)} {k : State × String}
    (h : ∀ x, x ∈ xs ↔ x ∈ ys) : (∃ u ∈ users row whole start own starts xs, u.key = k) ↔ ∃ u ∈ users row whole start own starts ys, u.key = k := by
  simp only [mem_users_key, Gives, h]

/-- Which rows `oneLine` keeps is a matter of the user and the line alone. -/
private theorem mem_oneLine_key {hops : List Hop} {k : State × String} :
    (∃ u ∈ oneLine hops, u.key = k) ↔ (∃ u ∈ hops, u.key = k) ∧ ∀ n, around k.1.name = some n → ¬ ∃ u ∈ hops, u.after.name = n ∧ u.link.at_ = k.2 := by
  have test (u : Hop) : ((around u.after.name).any fun n => (HashSet.ofList (hops.map fun h => (h.after.name, h.link.at_))).contains (n, u.link.at_)) = true ↔
      ∃ n, around u.after.name = some n ∧ ∃ v ∈ hops, v.after.name = n ∧ v.link.at_ = u.link.at_ := by
    cases around u.after.name <;> simp [HashSet.contains_ofList]
  simp only [oneLine, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, test]
  constructor
  · rintro ⟨u, ⟨hu, hn⟩, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, fun n h1 h2 => hn ⟨n, h1, h2⟩⟩
  · rintro ⟨⟨u, hu, rfl⟩, hn⟩
    exact ⟨u, ⟨hu, fun ⟨n, h1, h2⟩ => hn n h1 h2⟩, rfl⟩

/-- **Lists of the same steps have the same rows**, in whatever order the steps come. -/
theorem Wired.listed_congr {w : Wired} {back : Bool} {start : State} {own starts : List State} {xs ys : List (State × Link × State)} (h : ∀ x, x ∈ xs ↔ x ∈ ys) (k : State × String) :
    (∃ u ∈ w.listed back start own starts xs, u.key = k) ↔ ∃ u ∈ w.listed back start own starts ys, u.key = k := by
  have part (zs : List (State × Link × State)) (x) : x ∈ (zs.partition fun (s, _, _) => shownState s == start).1 ++ (zs.partition fun (s, _, _) => shownState s == start).2 ↔ x ∈ zs := by
    rw [List.mem_append]; exact (List.mem_partition ..).symm
  have rows (k) := users_congr (row := fun s => { s with name := w.rowName back s.name }) (whole := fun s => { s with name := w.wholeOf back s.name }) (start := start) (own := own) (starts := starts) (k := k)
    fun x => (part xs x).trans ((h x).trans (part ys x).symm)
  have name {us vs : List Hop} (h : ∀ k, (∃ u ∈ us, u.key = k) ↔ ∃ u ∈ vs, u.key = k) (n : String) (p : String) :
      (∃ u ∈ us, u.after.name = n ∧ u.link.at_ = p) → ∃ u ∈ vs, u.after.name = n ∧ u.link.at_ = p := by
    rintro ⟨u, hu, rfl, rfl⟩
    obtain ⟨v, hv, he⟩ := (h u.key).1 ⟨u, hu, rfl⟩
    simp only [Hop.key, Prod.mk.injEq] at he
    exact ⟨v, hv, by rw [he.1], he.2⟩
  simp only [Wired.rowName, Wired.wholeOf] at rows
  simp only [Wired.listed, List.mem_mergeSort, mem_oneLine_key, rows]
  constructor <;> refine fun ⟨h1, h2⟩ => ⟨h1, fun n hn hx => h2 n hn (name ?_ n _ hx)⟩
  · exact fun k => (rows k).symm
  · exact rows

theorem mem_others {some_ all : List Hop} {h : Hop} : h ∈ others some_ all ↔ h ∈ all ∧ ¬ ∃ u ∈ some_, u.key = h.key := by
  simp [others, HashSet.contains_ofList]

private theorem mem_parts {p : Hop → Bool} {xs : List Hop} {k : State × String} :
    (∃ u ∈ (xs.partition p).2 ++ (xs.partition p).1, u.key = k) ↔ ∃ u ∈ xs, u.key = k := by
  have (u : Hop) : u ∈ (xs.partition p).2 ++ (xs.partition p).1 ↔ u ∈ xs := by rw [List.mem_append, or_comm]; exact (List.mem_partition ..).symm
  simp only [this]

private theorem links {G : Graph} {p : Part} {h : p.links = []} : (G.more p h).ledger.links = G.ledger.links := by simp [Graph.more, Ledger.links, h]

/-- **The two parts together are the whole list**, and the part that is only counted has nothing else. A row is a user and a line. -/
theorem Wired.apart_all {w : Wired} {homes : Homes} {texts texts' : List (String × Option String)} {start : State} {back : Bool} {scope : Scope} {d all : Direct}
    (hd : w.directOf homes texts start back false scope = some d) (ha : w.directOf homes texts' start back true scope = some all) (k : State × String) :
    ((∃ h ∈ all.hops ++ all.anywhere, h.key = k) → (∃ h ∈ d.hops ++ d.anywhere, h.key = k) ∨ ∃ h ∈ d.siblings, h.key = k) ∧
      ((∃ h ∈ d.siblings, h.key = k) → (∃ h ∈ all.hops ++ all.anywhere, h.key = k) ∧ ¬ ∃ h ∈ d.hops ++ d.anywhere, h.key = k) := by
  simp only [Wired.directOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hd ha
  obtain ⟨_, -, _, -, a₀, -, a, -, g, -, _, -, _, -, rfl⟩ := hd
  obtain ⟨_, -, _, -, b₀, -, b, -, _, -, _, -, _, -, rfl⟩ := ha
  -- The walk for the signature came to the same things, whatever the unread files have.
  have same : ∀ x, x ∈ b.steps (w.step homes start back) (homes.region scope) ↔ x ∈ g.steps (w.step homes start back) (homes.region scope) := by
    rintro ⟨s, l, t⟩
    have : s ∈ b.states ↔ s ∈ g.states := by
      rw [b.mem_states_iff, g.mem_states_iff, ← w.counts_signature]
      simp only [links]
      constructor
      · intro h
        obtain ⟨m, hm, h⟩ := h.from_one
        exact ⟨m, links ▸ b₀.mem_states_iff.1 hm, h⟩
      · rintro ⟨m, hm, h⟩
        exact .of_mem (b₀.mem_states_iff.2 (by simpa only [links] using hm)) h
    simp only [Answer.mem_steps, links, this]
  simp only [mem_parts, w.listed_congr same, mem_others]
  constructor
  · intro ⟨h, hh, he⟩
    by_cases hk : ∃ u ∈ w.listed back start (w.own start back) (w.starts start back) (a.steps (w.step homes start back) (homes.region scope)), u.key = k
    · exact .inl hk
    · exact .inr ⟨h, ⟨hh, he ▸ hk⟩, he⟩
  · rintro ⟨h, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨h, h1, rfl⟩, h2⟩

/-- **What the first part has**: each row is a known link to a thing that counts (`Wired.Counts`), over known links. -/
theorem Wired.direct_from {w : Wired} {homes : Homes} {texts : List (String × Option String)} {start : State} {back signature : Bool} {scope : Scope} {d : Direct}
    (hd : w.directOf homes texts start back signature scope = some d) {u : Hop} (hu : u ∈ d.hops ++ d.anywhere) :
    u.link ∈ w.graph.ledger.links ∧ ∃ s t, w.Counts homes start back signature (· ∈ w.graph.ledger.links) s ∧ Takes (w.step homes start back) s t u.link ∧
      u.before = shownState s := by
  simp only [Wired.directOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hd
  obtain ⟨_, -, _, -, a₀, -, a, -, g, -, _, -, _, -, rfl⟩ := hd
  rw [List.mem_append, or_comm] at hu
  have hu := (List.mem_partition ..).2 hu
  simp only [Wired.listed, List.mem_mergeSort] at hu
  obtain ⟨s, t, h, -, hb, -⟩ := users_from (List.mem_filter.1 hu).1
  have h := (List.mem_partition ..).2 (List.mem_append.1 h)
  obtain ⟨hs, hl, ht, -⟩ := (Answer.mem_steps ..).1 h
  refine ⟨links ▸ hl, s, t, ?_, ht, hb⟩
  obtain ⟨m, hm, hr⟩ := (a.mem_states_iff.1 hs).from_one
  exact ⟨m, links ▸ a₀.mem_states_iff.1 hm, links ▸ hr⟩

/-- info: 'Cli.Wired.apart_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Wired.apart_all
/-- info: 'Cli.Wired.direct_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Wired.direct_from

end Cli
