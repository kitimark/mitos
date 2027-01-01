module

public import Cli.Lead
public import Cli.Proofs.Programs
public import Mitos.Search
import all Cli.Graded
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

/-- The names that a question means: one with a `*` means each that fits, listed or not, and any other one what was found. A
plain thing, so not `code at the start`. -/
def Meant (fits : String → State → Bool) (name : String) (A : List State) (s : State) : Prop :=
  onePoint s.point = s.point ∧ if name.contains '*' then fits name s = true else s ∈ A

/-- **`mitos ask A --to B` says NO only if it is so**, for every name that the two patterns fit, and from each point where a question about it starts. What runs
stays in one program, as far as the readers say which names no program has together (`Wired.Apart`), until a call such as one of gRPC leaves it. -/
theorem Wired.decide_no {ι : Type} {has : ι → Name → Prop} {w : Wired} {fits : String → State → Bool} {asked goal : String} {A B : List State} {back : Bool} {g : List Part}
    {W : World} (hap : w.Apart has)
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
  have ha' : Accounted w.graph.ledger (w.query back).rels W := by
    cases back
    · exact ha
    · exact Query.flip_rels { wires := w.config.wires } ▸ ha
  have apart {s t x y : State} (hms : Meant fits asked A s) (hmt : Meant fits goal B t) (hne : s ≠ t) (hx : x ∈ w.config.begin [s]) (hy : y ∈ w.config.begin [t]) :
      shownState x ≠ shownState y := fun he => hne ((w.config.shown_begin hms.1 hx).symm.trans (he.trans (w.config.shown_begin hmt.1 hy)))
  intro s t hms hmt hne s' hs1 t' ht1 i hr
  unfold Wired.decide at h
  dsimp only at h
  rcases w.asks_cases A B back (asked.contains '*') with he | ⟨c, hm, hall, he⟩
  · rw [he] at h
    refine w.no_between (F := All asked A) (T := All goal B) (fun x _ => w.skip_query back x) (fun x _ => w.skip_query back x) (fun x _ => w.skip_query back x)
      hs' h ha' (listed hA).1 (listed hB).1 (listed hA).2 (listed hB).2 (side _ _ _) (side _ _ _) s' t' ⟨s, hms, hs1⟩ ⟨t, hmt, ht1⟩ ?_ hr.plain
    exact fun e => apart hms hmt hne hs1 ht1 (congrArg shownState e)
  · have hsA : s ∈ A := by simpa [Meant, hm] using hms.2
    obtain ⟨-, hu, -⟩ := w.scope_ok hap (hall s hsA).2
    have hq := w.unmarked_query hu back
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
    have near : ∀ x ∈ (w.asks A B back (asked.contains '*')).starts, (w.asks A B back (asked.contains '*')).query.skip x = false ∧ (onePoint x.point, x.name) ∈ w.spots := by
      rw [he]
      intro x hx
      obtain ⟨hx, hk⟩ := List.mem_filter.1 hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      obtain ⟨a, ha, hz'⟩ := Config.mem_begin.1 hz
      obtain ⟨-, hp⟩ := begin_one hz'
      have hown : cutOff own z.point = z.point := by
        rcases hp with hp | hp
        · rw [hp, (hall a ha).1]
        · rw [hp, cutOff_own_mark]
      exact ⟨by simpa using hk, by simpa [State.tagged, onePoint_inOwn hown] using (listed hA).1 z hz⟩
    have shownGoal {y : State} {t u : State} (hu : u ∈ w.config.begin [t]) (hmt : Meant fits goal B t) (ho : OrTagged y u) : (onePoint y.point, y.name) = (t.point, t.name) := by
      have := ho.shown.trans (w.config.shown_begin hmt.1 hu)
      simp only [shownState] at this
      rw [← this]
    refine w.no_between (F := (· ∈ (w.asks A B back (asked.contains '*')).starts)) (T := Goal) (fun x hx => (near x hx).1) (fun x hx => ?_) (fun x hx => (near x hx).1) ?_ h ?_
      (fun x hx => (near x hx).2) (fun x hx => ?_) (fun _ hx _ => hx) (fun y ⟨hy, t, ht, u, hu, ho⟩ hl => ?_) (fun _ => .inl fun _ hx => hx) (fun hf => ?_) x y hx ?_ ?_ hxy
    · rw [he] at hx ⊢; simpa using (List.mem_filter.1 hx).2
    · rw [he]; exact Listed.inside hq hs'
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
  unfold Wired.decide leads
  generalize w.asks A B back (asked.contains '*') = q
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (ask_isSome w.graph q.query q.starts)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (ask_isSome w.graph q.query.flip q.goals)
  simp only [ha, hb, Option.bind_eq_bind, Option.bind_some]
  split
  · exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩

/-- The command prints that decision. Nothing else in it can make or lose a `NO`. -/
theorem Wired.lead_eq {w : Wired} {asked goal : String} {A₀ B₀ : List State} {back : Bool} {r : Leads}
    (h : w.decide asked goal (w.ends A₀ B₀ back).1 (w.ends A₀ B₀ back).2 back = some r) :
    ∃ out : Led, w.lead asked goal A₀ B₀ back = pure out ∧ ∀ g, out.result = .no g ↔ r = .no g := by
  unfold Wired.lead
  dsimp only
  rw [h]
  refine ⟨_, rfl, fun g => ?_⟩
  cases r <;> simp

/-! ### When a "no" is not only "as far as TypeScript resolves" -/

/-- What an end with these words met: no name of a reader that only resolves, and no hole that opens. -/
theorem plain_of {r : String → Book.Rule} {aside : String → Bool} {s : Side} {also : List Book.Rule}
    (h : (walkLacks r aside s.holes also s.by_).word = .none ∨ (walkLacks r aside s.holes also s.by_).word = .unless) :
    s.by_ = [] ∧ ∀ o ∈ s.holes, (r o.why).effect = .unless := by
  have hb : s.by_ = [] := by
    by_cases hb : s.by_ = []
    · exact hb
    · have := walkLacks_resolved (r := r) (aside := aside) (hs := s.holes) (also := also) hb
      exact absurd h (by simp [this.1, this.2.1])
  have e : walkLacks r aside s.holes also s.by_ = lacks r s.holes also := by simp [walkLacks, hb]
  rw [e] at h
  refine ⟨hb, fun o ho => ?_⟩
  rcases h with h | h
  · rw [lacks_none h] at ho; cases ho
  · simpa [opens] using lacks_unless h o ho

/-- **One end alone settles a plain "no".** The answer leaves "as far as TypeScript resolves" out only if one of the two ends came to no name of a reader that only resolves, and to no
hole but those with a written sentence, which the line then has. -/
theorem settle_plain {r : String → Book.Rule} {aside : String → Bool} {near far : Side} {also : List Book.Rule}
    (h : (settle r aside near far also).word = .none ∨ (settle r aside near far also).word = .unless) :
    ∃ s, (s = near ∨ s = far) ∧ s.by_ = [] ∧ (∀ o ∈ s.holes, (r o.why).effect = .unless) ∧ settle r aside near far also = walkLacks r aside s.holes also s.by_ := by
  unfold settle at h ⊢
  dsimp only at h ⊢
  split at h
  · next l hl =>
    have hl := (Option.or_eq_some_iff.1 hl).elim List.mem_of_find?_eq_some fun h => List.mem_of_mem_head? h.2
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hl).1
    have hs : s = near ∨ s = far := by split at hs <;> (try split at hs) <;> simp at hs <;> first | exact hs | exact hs.symm
    obtain ⟨h1, h2⟩ := plain_of (r := r) (aside := aside) (also := also) h
    exact ⟨s, hs, h1, h2, rfl⟩
  · split at h
    · next l hl =>
      have := List.find?_some hl
      simp only [beq_iff_eq] at this
      simp [this] at h
    · simp at h

/-- **What such an end is, in the code.** The search from it met no hole, and each name that it came to, and each one of the question at this end, is unknown to every reader that only
resolves. So whatever such a reader cannot see starts at none of them. -/
theorem Wired.side_settled {w : Wired} {q : Query} {from_ asked : List State} {more : List Hole} (h : (w.side q from_ asked more).settled = true) :
    ∃ a, ask w.graph q from_ = some a ∧ a.holes = [] ∧ more = [] ∧ ∀ f ∈ w.read, f.resolves.isSome = true →
      (∀ s ∈ a.states, s.name ∉ f.names.map (·.2)) ∧ ∀ s ∈ asked, f.knows s.name = false := by
  unfold side at h
  split at h
  · simp [Side.settled] at h
  · next a ha =>
    simp only [Side.settled, Bool.and_eq_true, List.isEmpty_iff, List.append_eq_nil_iff] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have none {b : String} (hb : b ∈ w.resolvers "" (a.states.map (·.name)) ++ asked.flatMap fun s => w.resolvers s.name []) : False := by
      have := mem_unique.2 hb; rw [h3] at this; cases this
    refine ⟨a, ha, h1, h2, fun f hf hr => ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
    · exact (w.resolvers_none (List.eq_nil_iff_forall_not_mem.2 fun b hb => none (List.mem_append_left _ hb)) hf hr).2 _ (List.mem_map.2 ⟨s, hs, rfl⟩)
    · exact (w.resolvers_none (List.eq_nil_iff_forall_not_mem.2 fun b hb => none (List.mem_append_right _ (List.mem_flatMap.2 ⟨s, hs, hb⟩))) hf hr).1

/-- **"Not known" settles nothing.** What is said of the two ends comes from the same search as the decision, so if that leaves both open, neither is settled. -/
theorem Wired.lead_unknown {w : Wired} {asked goal : String} {A₀ B₀ : List State} {back : Bool} {n f : List Hole}
    (h : w.decide asked goal (w.ends A₀ B₀ back).1 (w.ends A₀ B₀ back).2 back = some (.unknown n f)) :
    ∃ out : Led, w.lead asked goal A₀ B₀ back = pure out ∧ out.settled = false := by
  unfold Wired.lead
  dsimp only
  rw [h]
  refine ⟨_, rfl, ?_⟩
  simp only [Led.settled, Bool.or_eq_false_iff]
  simp only [Wired.decide, leads, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, h⟩ := h
  split at h
  · simp at h
  · split at h
    · simp at h
    · next hn =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨b, hb, h⟩ := h
      split at h
      · simp at h
      · next hf =>
        simp only [Bool.and_eq_true, not_and, Answer.complete, List.isEmpty_iff] at hn hf
        constructor <;> simp only [Wired.side, Side.settled, *, Bool.and_eq_false_iff] <;> left <;> simp_all
        · exact fun x y => hn y x
        · exact fun x y => hf y x

/-- info: 'Cli.Wired.lead_unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Wired.lead_unknown
/-- info: 'Cli.settle_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms settle_plain
/-- info: 'Cli.Wired.side_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Wired.side_settled
/-- info: 'Cli.Wired.decide_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Wired.decide_no

end Cli
