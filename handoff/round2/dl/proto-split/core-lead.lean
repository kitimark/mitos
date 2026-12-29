module

import all Cli.Wired
import all Cli.Start
import all Cli.Names
import all Cli.Walked
import all Cli.Lead
import Mitos.Leads

/-!
# Prototype: what `mitos ask A --to B` says about names that nobody listed

`leads_no` asks for `near`, `far`, and what is in `A` and `B`. The shell chooses them (`Wired.lead`). This file proves that
its choice is right, for the real `Wired.unlisted`. The one thing left to ask of the shell is `Wired.Listed`, and
`spotsOf` below has it.
-/

namespace Cli
open Mitos Std

/-- Each end of a link that a wire follows is in the list of names. `find` and `unlisted` rest on this. -/
def Listed (spots : List (String × String)) (ls : List Link) (ws : List Wire) : Prop :=
  ∀ l ∈ ls, ∀ w ∈ ws, l.rel = w.rel → (onePoint w.source, l.near w.given) ∈ spots ∧ (onePoint w.target, l.far w.given) ∈ spots

theorem Listed.flip {spots ls ws} (h : Listed spots ls ws) : Listed spots ls (ws.map Wire.flip) := by
  intro l hl w hw hr
  obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hw
  have := h l hl w hw' hr
  cases hb : w.back <;> simp_all [Wire.flip, Wire.given, Link.far, Link.near, End.other]

/-- A table of rows by a key has just the rows. -/
theorem mem_table {ws : List Wire} {m : HashMap String (List Wire)} {r : String} {x : Wire} :
    x ∈ (ws.foldl (fun m x => m.insert x.rel (x :: m.getD x.rel [])) m).getD r [] ↔ (x ∈ ws ∧ x.rel = r) ∨ x ∈ m.getD r [] := by
  induction ws generalizing m with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons, ih, HashMap.getD_insert, List.mem_cons, beq_iff_eq]
    split
    · next h => subst h; simp only [List.mem_cons]; grind
    · grind

/-- **If no hole is left, a name that nobody listed has no link in the code.** -/
theorem Wired.listed_of_link {w : Wired} {q : Query} {W : World} (hs : Listed w.spots w.graph.ledger.links q.wires)
    (hu : w.unlisted q = []) (ha : Accounted w.graph.ledger q.rels W) {s t : State} {l : Link} (hl : W l) (ht : Takes q s t l) :
    (onePoint s.point, s.name) ∈ w.spots := by
  obtain ⟨-, x, hx, hp, hr, hn, -⟩ := ht
  rcases ha l hl (List.mem_eraseDups.2 (List.mem_map.2 ⟨x, hx, hr.symm⟩)) with h | ⟨h, hh, hc⟩
  · exact hp ▸ hn ▸ (hs l h x hx hr).1
  · simp only [unlisted, List.filter_eq_nil_iff] at hu
    have := hu h hh
    simp only [Hole.covers, Bool.and_eq_true, beq_iff_eq] at hc
    simp only [List.any_eq_true, not_exists, not_and] at this
    have := this x (mem_table.2 (.inl ⟨hx, by rw [← hr, hc.1.1]⟩))
    cases hb : x.back <;> simp only [hb, Wire.given, Link.near] at this hn <;> split at this <;>
      simp_all [Region.has, HashSet.contains_ofList]

theorem reach_listed {G : Graph} {q : Query} {spots} (hs : Listed spots G.ledger.links q.wires) {A : List State}
    (hA : ∀ s ∈ A, (onePoint s.point, s.name) ∈ spots) {t : State} (h : Reach q (· ∈ G.ledger.links) A t) : (onePoint t.point, t.name) ∈ spots := by
  obtain ⟨n, h⟩ := h
  cases h with
  | here h => exact hA t h
  | hop _ hl ht => obtain ⟨-, x, hx, -, hr, -, rfl⟩ := ht; exact (hs _ hl x hx hr).2

theorem Reach.head {q : Query} {W : World} {s t : State} (h : Reach q W [s] t) (hne : s ≠ t) : ∃ u l, W l ∧ Takes q s u l := by
  obtain ⟨n, h⟩ := h
  induction h with
  | here h => simp at h; exact absurd h.symm hne
  | @hop _ x _ l _ hl ht ih =>
    by_cases h : s = x
    · exact ⟨_, l, hl, h ▸ ht⟩
    · exact ih h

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
  obtain ⟨u', l', hl', ht'⟩ := Reach.head (hr.back hq) hne.symm
  -- `s` and `t` themselves are in the list wherever the shell relies on it, so ask `leads_no` about just these two.
  refine leads_no (F := (· = s)) (T := (· = t)) hq h ha (fun h => ⟨?_, ?_⟩) (fun h => ⟨?_, ?_⟩) s t rfl rfl hr
  · rintro _ rfl; exact (hn h).elim (· _ hFs) fun hu => hA _ hFs (w.listed_of_link hs hu ha hl ht)
  · rintro _ rfl hk; exact hB _ hTt (reach_listed hs hAs hk)
  · rintro _ rfl; exact (hf h).elim (· _ hTt) fun hu => hB _ hTt (w.listed_of_link hs.flip hu ha' hl' ht')
  · rintro _ rfl hk; exact hA _ hFs (reach_listed hs.flip hBs hk)

/-! ### Two points for one thing

`Config.begin` adds the state `code at the start` to each start. -/

theorem onePoint_mark (p : String) : onePoint (p ++ mark) = p := by
  unfold onePoint
  rw [String.dropSuffix?_eq_dropSuffix?_toSlice]
  cases h : (p ++ mark).toSlice.dropSuffix? mark with
  | none =>
    rw [String.Slice.dropSuffix?_eq_none_iff, String.Slice.endsWith_string_eq_false_iff] at h
    simp at h
  | some r =>
    have := String.Slice.eq_append_of_dropSuffix?_string_eq_some h
    simpa [String.append_left_inj, eq_comm] using this

theorem Config.mem_begin {c : Config} {A : List State} {x : State} : x ∈ c.begin A ↔ ∃ s ∈ A, x ∈ c.begin [s] := by
  simp only [begin, List.mem_append, List.mem_filter, List.mem_map, List.mem_singleton, List.map_cons, List.map_nil]
  grind

/-- A question that starts at a plain thing starts only at points that people see as this thing. -/
theorem Config.shown_begin {c : Config} {s x : State} (hs : onePoint s.point = s.point) (h : x ∈ c.begin [s]) : shownState x = s := by
  simp only [begin, List.mem_append, List.mem_filter, List.map_cons, List.map_nil, List.mem_singleton] at h
  rcases h with rfl | ⟨rfl, -⟩
  · simp [shownState, hs]
  · simp [shownState, onePoint_mark]

/-! ### The shell's own decision, without IO -/

/-- `Wired.lead` up to the search, as a function. -/
def Wired.decide (w : Wired) (asked goal : String) (A B : List State) (back : Bool) : Option Leads :=
  let q : Query := { wires := w.config.wires }
  let q := if back then q.flip else q
  let more (name : String) (q : Query) : List Hole := if name.contains '*' then w.unlisted q else []
  leads w.graph q (w.config.begin A) (w.config.begin B) (more asked q).isEmpty (more goal q.flip).isEmpty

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
      ¬ Reach (if back then Query.flip { wires := w.config.wires } else { wires := w.config.wires }) W [s'] t' := by
  -- All points of the things that are meant, and what the list has of them.
  let All (name : String) (X : List State) (x : State) : Prop := ∃ s, Meant fits name X s ∧ x ∈ w.config.begin [s]
  have shown {s x : State} (hs : onePoint s.point = s.point) (h : x ∈ w.config.begin [s]) : (onePoint x.point, x.name) = (s.point, s.name) := by
    have := w.config.shown_begin hs h
    simp only [shownState] at this
    rw [← this]
  have side (name : String) (X : List State) (q : Query) : (if name.contains '*' then w.unlisted q else []).isEmpty = true →
      (∀ x, All name X x → x ∈ w.config.begin X) ∨ w.unlisted q = [] := by
    by_cases hn : name.contains '*' = true
    · simp +contextual [hn]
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

/-- The command prints that decision. Nothing else in it can make or lose a `NO`. -/
theorem Wired.lead_eq {w : Wired} {asked goal : String} {A B : List State} {back : Bool} {r : Leads}
    (h : w.decide asked goal A B back = some r) :
    ∃ out : Led, w.lead asked goal A B back = pure out ∧ ∀ g, out.result = .no g ↔ r = .no g := by
  unfold Wired.decide at h
  unfold Wired.lead
  dsimp only at h ⊢
  rw [h]
  refine ⟨_, rfl, fun g => ?_⟩
  cases r <;> simp

/-! ### What `find` gives, and the list of names -/

/-- The kind that a question names, if it does, and the name. -/
def Wired.part (w : Wired) (asked : String) : Option String × String :=
  let kinds := w.config.wires.flatMap fun x => [x.source, x.target]
  match asked.splitOn ":" with
    | k :: rest => if rest != [] && kinds.contains k then (some k, ":".intercalate rest) else (none, asked)
    | [] => (none, asked)

/-- What fits a question, as `Wired.find` has it. -/
def Wired.fits (w : Wired) (asked : String) (s : State) : Bool :=
  (w.part asked).1.all (· == s.point) && names (w.part asked).2 s.name

theorem Wired.find_eq (w : Wired) (asked : String) : w.find asked =
    let ok := w.spots.filter fun (p, n) => w.fits asked ⟨p, n⟩
    let exact := ok.filter (·.2 == (w.part asked).2)
    (if exact.isEmpty then ok else exact).map fun (p, n) => ⟨p, n⟩ := rfl

/-- **What is found is all that is listed and fits**, unless a listed name is the asked one letter by letter. -/
theorem Wired.mem_find {w : Wired} {asked : String} (h : ∀ x ∈ w.spots, x.2 ≠ (w.part asked).2) (s : State) :
    s ∈ w.find asked ↔ w.fits asked s = true ∧ (s.point, s.name) ∈ w.spots := by
  have : (w.spots.filter fun (p, n) => w.fits asked ⟨p, n⟩).filter (·.2 == (w.part asked).2) = [] := by
    simp only [List.filter_eq_nil_iff, List.mem_filter, beq_iff_eq]; exact fun x hx => h x hx.1
  simp only [find_eq, this, List.isEmpty_nil, ite_true, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, ⟨h2, h1⟩, rfl⟩

/-- `Wired.spots` as a function: what the readers listed, and both ends of each link. -/
def spotsOf (known : HashSet (String × String)) (ws : List Wire) (ls : List Link) : List (String × String) :=
  let byRel := ws.foldl (fun m w => m.insert w.rel (w :: m.getD w.rel [])) (∅ : HashMap String (List Wire))
  let ends (l : Link) (w : Wire) := let (a, b) := if w.back then (l.dst, l.src) else (l.src, l.dst); [(onePoint w.source, a), (onePoint w.target, b)]
  (ls.foldl (fun s l => (byRel.getD l.rel []).foldl (fun s w => (ends l w).foldl (·.insert ·) s) s) known).toList.mergeSort
    fun a b => a.1 < b.1 || a.1 == b.1 && a.2 ≤ b.2

private theorem mem_foldl_insert {b : String × String} (ys : List (String × String)) (m : HashSet (String × String)) :
    b ∈ ys.foldl (·.insert ·) m ↔ b ∈ m ∨ b ∈ ys := by
  induction ys generalizing m with
  | nil => simp
  | cons y ys ih => simp only [List.foldl_cons, ih, HashSet.mem_insert, List.mem_cons, beq_iff_eq]; grind

theorem listed_spotsOf (known : HashSet (String × String)) (ws : List Wire) (ls : List Link) : Listed (spotsOf known ws ls) ls ws := by
  intro l hl w hw hr
  have key (b) (h : b ∈ [(onePoint w.source, l.near w.given), (onePoint w.target, l.far w.given)]) : b ∈ spotsOf known ws ls := by
    simp only [spotsOf, List.mem_mergeSort, HashSet.mem_toList, ← List.foldl_flatMap, mem_foldl_insert]
    refine .inr (List.mem_flatMap.2 ⟨l, hl, List.mem_flatMap.2 ⟨w, mem_table.2 (.inl ⟨hw, hr.symm⟩), ?_⟩⟩)
    cases hb : w.back <;> simpa [hb, Wire.given, Link.near, Link.far, End.other] using h
  exact ⟨key _ (by simp), key _ (by simp)⟩

end Cli

#print axioms Cli.Wired.decide_no
#print axioms Cli.Wired.lead_eq
#print axioms Cli.Wired.mem_find
#print axioms Cli.listed_spotsOf
