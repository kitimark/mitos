module

public import Cli.Lead
public import Cli.Proofs.Names
public import Mitos.Search
import all Cli.Start
import all Cli.Names
import all Cli.Lead

public section

/-!
# `mitos ask A --to B` says `NO` only if it is so

`Mitos.leads_no` asks for what is in both lists of names, and for whether a hole can have more of them. `Wired.decide` chooses that. Here it is proved
that it chooses right, also for names that nobody listed.
-/

namespace Cli
open Mitos Std

/-- **`NO` for a pattern.** `F` and `T` are the names that were meant, listed or not. `A` and `B` are the listed ones. What the
shell passes as `near` is true only if `A` is all of `F`, or if no name outside of the list can have a link. -/
theorem Wired.no_between {w : Wired} {q : Query} {W : World} {A B : List State} {near far : Bool} {g : List Part} {F T : State → Prop}
    (hq : ∀ x, q.skip x = false) (hs : Listed w.spots w.graph.ledger.links q.wires)
    (h : leads w.graph q A B near far = some (.no g)) (ha : Accounted w.graph.ledger q.rels W)
    (hAs : ∀ s ∈ A, (onePoint s.point, s.name) ∈ w.spots) (hBs : ∀ s ∈ B, (onePoint s.point, s.name) ∈ w.spots)
    (hA : ∀ s, F s → (onePoint s.point, s.name) ∈ w.spots → s ∈ A) (hB : ∀ t, T t → (onePoint t.point, t.name) ∈ w.spots → t ∈ B)
    (hn : near = true → (∀ s, F s → s ∈ A) ∨ w.unlisted q = []) (hf : far = true → (∀ t, T t → t ∈ B) ∨ w.unlisted q.flip = []) :
    ∀ s t, F s → T t → s ≠ t → ¬ Reach q W [s] t := by
  intro s t hFs hTt hne hr
  have ha' : Accounted w.graph.ledger q.flip.rels W := q.flip_rels ▸ ha
  obtain ⟨u, l, hl, ht⟩ := Reach.head hr hne
  obtain ⟨u', l', hl', ht'⟩ := Reach.head (hr.back (hq _)) hne.symm
  -- `s` and `t` themselves are in the list wherever the shell relies on it, so ask `leads_no` about just these two.
  refine leads_no (F := (· = s)) (T := (· = t)) (fun _ _ => hq _) (fun _ _ => hq _) (fun _ _ => hq _) h ha (fun h => ⟨?_, ?_⟩) (fun h => ⟨?_, ?_⟩) s t rfl rfl hr
  · rintro _ rfl; exact (hn h).elim (· _ hFs) fun hu => hA _ hFs (w.listed_of_link hs hu ha hl ht)
  · rintro _ rfl hk; exact hB _ hTt (reach_listed hs hAs hk)
  · rintro _ rfl; exact (hf h).elim (· _ hTt) fun hu => hB _ hTt (w.listed_of_link hs.flip hu ha' hl' ht')
  · rintro _ rfl hk; exact hA _ hFs (reach_listed hs.flip hBs hk)

/-- The names that a question means: one with a `*` means each that fits, listed or not, and any other one what was found. A
plain thing, so not `code at the start`. -/
def Meant (fits : String → State → Bool) (name : String) (A : List State) (s : State) : Prop :=
  onePoint s.point = s.point ∧ if name.contains '*' then fits name s = true else s ∈ A

/-- **`mitos ask A --to B` says NO only if it is so**, for every name that the two patterns fit, and from each point where a question about it starts. -/
theorem Wired.decide_no {w : Wired} {fits : String → State → Bool} {asked goal : String} {A B : List State} {back : Bool} {g : List Part} {W : World}
    (h : w.decide asked goal A B back = some (.no g)) (hs : Listed w.spots w.graph.ledger.links w.config.wires)
    (hA : ∀ s, s ∈ A ↔ Meant fits asked A s ∧ (s.point, s.name) ∈ w.spots) (hB : ∀ s, s ∈ B ↔ Meant fits goal B s ∧ (s.point, s.name) ∈ w.spots)
    (ha : Accounted w.graph.ledger (w.config.wires.map (·.rel)).eraseDups W) :
    ∀ s t, Meant fits asked A s → Meant fits goal B t → s ≠ t → ∀ s' ∈ w.config.begin [s], ∀ t' ∈ w.config.begin [t],
      ¬ Reach (w.query back) W [s'] t' := by
  -- All points of the things that are meant, and what the list has of them.
  let All (name : String) (X : List State) (x : State) : Prop := ∃ s, Meant fits name X s ∧ x ∈ w.config.begin [s]
  have shown {s x : State} (hs : onePoint s.point = s.point) (h : x ∈ w.config.begin [s]) : (onePoint x.point, x.name) = (s.point, s.name) := by
    have := w.config.shown_begin hs h
    simp only [shownState] at this
    rw [← this]
  have side (name : String) (X : List State) (q : Query) : (w.more name q).isEmpty = true →
      (∀ x, All name X x → x ∈ w.config.begin X) ∨ w.unlisted q = [] := by
    by_cases hn : name.contains '*' = true
    · simp +contextual [Wired.more, hn]
    · intro _
      refine .inl fun x ⟨s, hs, hx⟩ => Config.mem_begin.2 ⟨s, ?_, hx⟩
      simpa [Meant, hn] using hs.2
  have listed {name : String} {X : List State} (hX : ∀ s, s ∈ X ↔ Meant fits name X s ∧ (s.point, s.name) ∈ w.spots) :
      (∀ x ∈ w.config.begin X, (onePoint x.point, x.name) ∈ w.spots) ∧ ∀ x, All name X x → (onePoint x.point, x.name) ∈ w.spots → x ∈ w.config.begin X := by
    constructor
    · intro x hx
      obtain ⟨s, hs, hx⟩ := Config.mem_begin.1 hx
      exact shown ((hX s).1 hs).1.1 hx ▸ ((hX s).1 hs).2
    · rintro x ⟨s, hs, hx⟩ h
      exact Config.mem_begin.2 ⟨s, (hX s).2 ⟨hs, shown hs.1 hx ▸ h⟩, hx⟩
  intro s t hms hmt hne s' hs' t' ht'
  refine w.no_between (F := All asked A) (T := All goal B) ?_ ?_ h ?_ (listed hA).1 (listed hB).1 (listed hA).2 (listed hB).2
    (side _ _ _) (side _ _ _) s' t' ⟨s, hms, hs'⟩ ⟨t, hmt, ht'⟩ ?_
  · intro x; cases back <;> rfl
  · cases back
    · exact hs
    · exact hs.flip
  · cases back
    · exact ha
    · exact Query.flip_rels { wires := w.config.wires } ▸ ha
  · rintro rfl
    exact hne ((w.config.shown_begin hms.1 hs').symm.trans (w.config.shown_begin hmt.1 ht'))

/-- There is always a decision. -/
theorem Wired.decide_isSome (w : Wired) (asked goal : String) (A B : List State) (back : Bool) : ∃ r, w.decide asked goal A B back = some r := by
  unfold Wired.decide leads
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (ask_isSome w.graph (w.query back) (w.config.begin A))
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (ask_isSome w.graph (w.query back).flip (w.config.begin B))
  simp only [ha, hb, Option.bind_eq_bind, Option.bind_some]
  split
  · exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩

/-- The command prints that decision. Nothing else in it can make or lose a `NO`. -/
theorem Wired.lead_eq {w : Wired} {asked goal : String} {A B : List State} {back : Bool} {r : Leads}
    (h : w.decide asked goal A B back = some r) :
    ∃ out : Led, w.lead asked goal A B back = pure out ∧ ∀ g, out.result = .no g ↔ r = .no g := by
  unfold Wired.lead
  dsimp only
  rw [h]
  refine ⟨_, rfl, fun g => ?_⟩
  cases r <;> simp

/-- info: 'Cli.Wired.decide_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Wired.decide_no

end Cli
