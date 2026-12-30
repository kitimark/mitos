module

public import Cli.Lead
public import Cli.Proofs.Programs
import Cli.Proofs.Unique
public import Mitos.Search
import all Cli.Start
import all Cli.Names
import all Cli.Lead
import all Cli.Proofs.Names
import all Cli.Proofs.Programs
import all Cli.Programs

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
    (h1 : ∀ s ∈ A, q.skip s = false) (h2 : ∀ t ∈ B, q.skip t = false) (h3 : ∀ s, F s → q.skip s = false) (hs : Listed w.spots w.graph.ledger.links q.wires)
    (h : leads w.graph q A B near far = some (.no g)) (ha : Accounted w.graph.ledger q.rels W)
    (hAs : ∀ s ∈ A, (onePoint s.point, s.name) ∈ w.spots) (hBs : ∀ s ∈ B, (onePoint s.point, s.name) ∈ w.spots)
    (hA : ∀ s, F s → (onePoint s.point, s.name) ∈ w.spots → s ∈ A) (hB : ∀ t, T t → (onePoint t.point, t.name) ∈ w.spots → t ∈ B)
    (hn : near = true → (∀ s, F s → s ∈ A) ∨ w.unlisted q = []) (hf : far = true → (∀ t, T t → t ∈ B) ∨ w.unlisted q.flip = []) :
    ∀ s t, F s → T t → s ≠ t → ¬ Reach q W [s] t := by
  intro s t hFs hTt hne hr
  have ha' : Accounted w.graph.ledger q.flip.rels W := q.flip_rels ▸ ha
  obtain ⟨u, l, hl, ht⟩ := Reach.head hr hne
  obtain ⟨u', l', hl', ht'⟩ := Reach.head (hr.back (h3 s hFs)) hne.symm
  -- `s` and `t` themselves are in the list wherever the shell relies on it, so ask `leads_no` about just these two.
  refine leads_no (F := (· = s)) (T := (· = t)) h1 h2 (fun _ hx => hx ▸ h3 s hFs) h ha (fun h => ⟨?_, ?_⟩) (fun h => ⟨?_, ?_⟩) s t rfl rfl hr
  · rintro _ rfl; exact (hn h).elim (· _ hFs) fun hu => hA _ hFs (w.listed_of_link hs hu ha hl ht)
  · rintro _ rfl hk; exact hB _ hTt (reach_listed hs hAs hk)
  · rintro _ rfl; exact (hf h).elim (· _ hTt) fun hu => hB _ hTt (w.listed_of_link hs.flip hu ha' hl' ht')
  · rintro _ rfl hk; exact hA _ hFs (reach_listed hs.flip hBs hk)

/-- **`NO` because two holes cannot meet.** It rests on one thing more: each end of a true link is in the list of names. -/
theorem Wired.no_meeting {w : Wired} {q : Query} {W : World} {A B : List State} {F T : State → Prop} (h1 : ∀ s ∈ A, q.skip s = false)
    (h3 : ∀ s, F s → q.skip s = false) (hw : ∀ l, W l → Listed w.spots [l] q.wires) (h : w.meets q A B = .apart) (ha : Accounted w.graph.ledger q.rels W)
    (hA : ∀ s, F s → (onePoint s.point, s.name) ∈ w.spots → s ∈ A) (hB : ∀ t, T t → (onePoint t.point, t.name) ∈ w.spots → t ∈ B) :
    ∀ s t, F s → T t → s ≠ t → ¬ Reach q W [s] t := by
  intro s t hFs hTt hne hr
  obtain ⟨u, l, hl, -, x, hx, hp, hrel, hn, -⟩ := Reach.head hr hne
  have hs := hA s hFs (hp ▸ hn ▸ (hw l hl l List.mem_cons_self x hx hrel).1)
  obtain ⟨u', l', hl', -, x', hx', hp', hrel', hn', -⟩ := Reach.head (hr.back (h3 s hFs)) hne.symm
  have ht := hB t hTt (hp' ▸ hn' ▸ ((hw l' hl').flip l' List.mem_cons_self x' hx' hrel').1)
  refine meet_apart h1 h (ha.within fun l hl hr e => ?_) s hs t ht hr
  obtain ⟨x, hx, hrel⟩ := List.mem_map.1 (List.mem_eraseDups.1 hr)
  have := hw l hl l List.mem_cons_self x hx hrel.symm
  have name {k n : String} (h : (k, n) ∈ w.spots) : (Std.HashSet.ofList (unique (w.spots.map (·.2)))).contains n = true := by
    rw [Std.HashSet.contains_ofList, List.contains_iff_mem, mem_unique]
    exact List.mem_map.2 ⟨_, h, rfl⟩
  cases e <;> cases hb : x.back <;> simp only [Wire.given, hb, Link.far, End.other, Bool.false_eq_true, ite_true, ite_false] at this
  all_goals first | exact name this.1 | exact name this.2

/-- `NO` in one of the two ways. -/
theorem Wired.no_either {w : Wired} {q : Query} {W : World} {A B : List State} {near far : Bool} {g : List Part} {F T : State → Prop}
    (h1 : ∀ s ∈ A, q.skip s = false) (h2 : ∀ t ∈ B, q.skip t = false) (h3 : ∀ s, F s → q.skip s = false) (hs : Listed w.spots w.graph.ledger.links q.wires)
    (hw : w.whole = true → ∀ l, W l → Listed w.spots [l] q.wires)
    (h : w.settle q A B near far = some (.no g)) (ha : Accounted w.graph.ledger q.rels W)
    (hAs : ∀ s ∈ A, (onePoint s.point, s.name) ∈ w.spots) (hBs : ∀ s ∈ B, (onePoint s.point, s.name) ∈ w.spots)
    (hA : ∀ s, F s → (onePoint s.point, s.name) ∈ w.spots → s ∈ A) (hB : ∀ t, T t → (onePoint t.point, t.name) ∈ w.spots → t ∈ B)
    (hn : near = true → (∀ s, F s → s ∈ A) ∨ w.unlisted q = []) (hf : far = true → (∀ t, T t → t ∈ B) ∨ w.unlisted q.flip = []) :
    ∀ s t, F s → T t → s ≠ t → ¬ Reach q W [s] t := by
  unfold Wired.settle at h
  split at h
  · split at h
    · next hm =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      exact w.no_meeting h1 h3 (hw hm.1.2) hm.2 ha hA hB
    · cases h
  · exact w.no_between h1 h2 h3 hs h ha hAs hBs hA hB hn hf

/-- The names that a question means: one with a `*` means each that fits, listed or not, and any other one what was found. A
plain thing, so not `code at the start`. -/
def Meant (fits : String → State → Bool) (name : String) (A : List State) (s : State) : Prop :=
  onePoint s.point = s.point ∧ if name.contains '*' then fits name s = true else s ∈ A

/-- **`mitos ask A --to B` says NO only if it is so**, for every name that the two patterns fit, and from each point where a question about it starts. What runs
stays in one program, as far as the readers say which names no program has together (`Wired.Apart`), until a call such as one of gRPC leaves it. -/
theorem Wired.decide_no {ι : Type} {has : ι → Name → Prop} {w : Wired} {fits : String → State → Bool} {asked goal : String} {A B : List State} {back : Bool} {g : List Part}
    {W : World} (hap : w.Apart has)
    (hw : w.whole = true → ∀ l, W l → Listed w.spots [l] w.config.wires)
    (h : w.decide asked goal A B back = some (.no g)) (hs : Listed w.spots w.graph.ledger.links w.config.wires)
    (hA : ∀ s, s ∈ A ↔ Meant fits asked A s ∧ (s.point, s.name) ∈ w.spots) (hB : ∀ s, s ∈ B ↔ Meant fits goal B s ∧ (s.point, s.name) ∈ w.spots)
    (ha : Accounted w.graph.ledger (w.config.wires.map (·.rel)).eraseDups W) :
    ∀ s t, Meant fits asked A s → Meant fits goal B t → s ≠ t → ∀ s' ∈ w.config.begin [s], ∀ t' ∈ w.config.begin [t],
      ∀ i, ¬ Runs (w.query back) W w.staying has [s'] i t' := by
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
  have hs' : Listed w.spots w.graph.ledger.links (w.query back).wires := by
    cases back
    · exact hs
    · exact hs.flip
  have hw' : w.whole = true → ∀ l, W l → Listed w.spots [l] (w.query back).wires := by
    cases back
    · exact hw
    · exact fun h l hl => (hw h l hl).flip
  have ha' : Accounted w.graph.ledger (w.query back).rels W := by
    cases back
    · exact ha
    · exact Query.flip_rels { wires := w.config.wires } ▸ ha
  have apart {s t x y : State} (hms : Meant fits asked A s) (hmt : Meant fits goal B t) (hne : s ≠ t) (hx : x ∈ w.config.begin [s]) (hy : y ∈ w.config.begin [t]) :
      shownState x ≠ shownState y := fun he => hne ((w.config.shown_begin hms.1 hx).symm.trans (he.trans (w.config.shown_begin hmt.1 hy)))
  intro s t hms hmt hne s' hs1 t' ht1 i hr
  unfold Wired.decide at h
  dsimp only at h
  rcases w.asks_cases A B back (asked.contains '*') with he | ⟨a, c, hAa, hm, hap', hc, he⟩
  · rw [he] at h
    refine w.no_either (F := All asked A) (T := All goal B) (fun x _ => w.skip_query back x) (fun x _ => w.skip_query back x) (fun x _ => w.skip_query back x)
      hs' hw' h ha' (listed hA).1 (listed hB).1 (listed hA).2 (listed hB).2 (side _ _ _) (side _ _ _) s' t' ⟨s, hms, hs1⟩ ⟨t, hmt, ht1⟩ ?_ hr.plain
    exact fun e => apart hms hmt hne hs1 ht1 (congrArg shownState e)
  · obtain ⟨-, hu, hcut⟩ := w.scope_ok hap hc
    have hq := w.unmarked_query hu back
    have hsA : s ∈ A := by simpa [Meant, hm] using hms.2
    obtain ⟨s'', hs'', x, hx, hxs, -, y, hyt, hxy, hyB⟩ := w.asks_reach hap (A := A) (B := B) (many := asked.contains '*') (S := [s'])
      (by simpa using Config.mem_begin.2 ⟨s, hsA, hs1⟩) hr
    cases List.mem_singleton.1 hs''
    -- A goal that was meant: at one of its two points, and not one that the question leaves out.
    let Goal (y : State) : Prop := (w.asks A B back (asked.contains '*')).query.skip y = false ∧ ∃ t, Meant fits goal B t ∧ ∃ u ∈ w.config.begin [t], OrTagged y u
    have goal_mem {y : State} (hy : (w.asks A B back (asked.contains '*')).query.skip y = false) {t u : State} (ht : t ∈ B) (hu : u ∈ w.config.begin [t]) (ho : OrTagged y u) :
        y ∈ (w.asks A B back (asked.contains '*')).goals := by
      rw [he] at hy ⊢
      have := Config.mem_begin.2 ⟨t, ht, hu⟩
      refine List.mem_filter.2 ⟨?_, by simpa using hy⟩
      unfold OrTagged at ho
      rcases ho with rfl | ⟨-, rfl⟩
      · exact List.mem_append_left _ this
      · exact List.mem_append_right _ (List.mem_map.2 ⟨u, this, rfl⟩)
    have hsa : s = a := by simpa [hAa] using hsA
    have hk : c.cut a.name = false := by
      obtain ⟨j, z, hz, hj⟩ := hr.begun
      cases List.mem_singleton.1 hz
      rw [(begin_one hs1).1, hsa] at hj
      exact hcut j hj _ hj
    have near : ∀ x ∈ (w.asks A B back (asked.contains '*')).starts, (w.asks A B back (asked.contains '*')).query.skip x = false ∧ (onePoint x.point, x.name) ∈ w.spots := by
      rw [he]
      intro x hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      have hz' := hz
      rw [hAa] at hz'
      obtain ⟨hn, hp⟩ := begin_one hz'
      have hown : cutOff own z.point = z.point := by
        rcases hp with hp | hp
        · rw [hp, hap']
        · rw [hp, cutOff_own_mark]
      refine ⟨?_, by simpa [State.tagged, onePoint_inOwn hown] using (listed hA).1 z hz⟩
      simp only [Query.inside, State.tagged, hn, hk, Bool.and_false, Bool.or_false]; exact w.skip_query back _
    have shownGoal {y : State} {t u : State} (hu : u ∈ w.config.begin [t]) (hmt : Meant fits goal B t) (ho : OrTagged y u) : (onePoint y.point, y.name) = (t.point, t.name) := by
      have := ho.shown.trans (w.config.shown_begin hmt.1 hu)
      simp only [shownState] at this
      rw [← this]
    refine w.no_either (F := (· ∈ (w.asks A B back (asked.contains '*')).starts)) (T := Goal) (fun x hx => (near x hx).1) (fun x hx => ?_) (fun x hx => (near x hx).1) ?_ ?_ h ?_
      (fun x hx => (near x hx).2) (fun x hx => ?_) (fun _ hx _ => hx) (fun y ⟨hy, t, ht, u, hu, ho⟩ hl => ?_) (fun _ => .inl fun _ hx => hx) (fun hf => ?_) x y hx ?_ ?_ hxy
    · rw [he] at hx ⊢; simpa using (List.mem_filter.1 hx).2
    · rw [he]; exact Listed.inside hq hs'
    · rw [he]; exact fun h l hl => (hw' h l hl).inside hq
    · rw [he]; exact ha'.mono fun r hr => rels_inside.1 hr
    · rw [he] at hx
      rcases List.mem_append.1 (List.mem_filter.1 hx).1 with hx | hx
      · exact (listed hB).1 x hx
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
        obtain ⟨b, hb, hz'⟩ := Config.mem_begin.1 hz
        have hb' := ((hB b).1 hb).1
        have hown : cutOff own z.point = z.point := by
          rcases (begin_one hz').2 with hp | hp
          · rw [hp, cutOff_plain hb'.1]
          · rw [hp, cutOff_own_mark]
        simpa [State.tagged, onePoint_inOwn hown] using (listed hB).1 z hz
    · exact goal_mem hy ((hB t).2 ⟨ht, shownGoal hu ht ho ▸ hl⟩) hu ho
    · by_cases hg : goal.contains '*' = true
      · refine .inr ?_
        rw [he]
        exact w.unlisted_inside hq (by simpa [Wired.more, hg] using hf)
      · exact .inl fun y ⟨hy, t, ht, u, hu, ho⟩ => goal_mem hy (by simpa [Meant, hg] using ht.2) hu ho
    · exact ⟨Reach.unskipped (by simpa using (near x hx).1) hxy, t, hmt, t', ht1, hyt⟩
    · rintro rfl
      exact apart hms hmt hne hs1 ht1 (hxs.shown.symm.trans hyt.shown)

/-- There is always a decision. -/
theorem Wired.decide_isSome (w : Wired) (asked goal : String) (A B : List State) (back : Bool) : ∃ r, w.decide asked goal A B back = some r := by
  unfold Wired.decide
  suffices ∀ q A B near far, ∃ r, w.settle q A B near far = some r from this ..
  intro q A B near far
  have ⟨r, hr⟩ : ∃ r, leads w.graph q A B near far = some r := by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (ask_isSome w.graph q A)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (ask_isSome w.graph q.flip B)
    simp only [leads, ha, hb, Option.bind_eq_bind, Option.bind_some]
    split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩
  unfold Wired.settle
  rw [hr]
  cases r <;> exact ⟨_, rfl⟩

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
