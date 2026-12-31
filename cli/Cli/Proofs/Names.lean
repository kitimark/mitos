module

public import Cli.Names
import all Cli.Start
import all Cli.Assemble
import all Cli.Names

public section

/-!
# What a name in a question stands for

A name with a `*` stands for all that it fits, also for names that nobody listed. The program can only look at the listed ones. So it has to know that
no other one has a link (`listed_of_link`), and that each end of a known link is listed (`listed_assemble`).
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

/-- **What is found is all that is listed and fits**, unless a listed name is the asked one letter by letter. -/
theorem Wired.mem_find {w : Wired} {asked : String} (h : ∀ x ∈ w.spots, x.2 ≠ (w.part asked).2) (s : State) :
    s ∈ w.find asked ↔ w.fits asked s = true ∧ (s.point, s.name) ∈ w.spots := by
  have : (w.spots.filter fun (p, n) => w.fits asked ⟨p, n⟩).filter (·.2 == (w.part asked).2) = [] := by
    simp only [List.filter_eq_nil_iff, List.mem_filter, beq_iff_eq]; exact fun x hx => h x hx.1
  simp only [find, this, List.isEmpty_nil, ite_true, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, ⟨h2, h1⟩, rfl⟩

/-! ### The list has both ends of each link -/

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

/-- For what the program makes of its sources. -/
theorem listed_assemble (G : Gathered) : Listed G.assemble.spots G.assemble.graph.ledger.links G.assemble.config.wires :=
  listed_spotsOf _ _ _

/-! ### Two points for one thing

`Config.begin` adds the state `code at the start` to each start. -/

theorem cutOff_append (x p : String) : cutOff x (p ++ x) = p := by
  unfold cutOff
  rw [String.dropSuffix?_eq_dropSuffix?_toSlice]
  cases h : (p ++ x).toSlice.dropSuffix? x with
  | none =>
    rw [String.Slice.dropSuffix?_eq_none_iff, String.Slice.endsWith_string_eq_false_iff] at h
    simp at h
  | some r =>
    have := String.Slice.eq_append_of_dropSuffix?_string_eq_some h
    simpa [String.append_left_inj, eq_comm] using this

/-- A point in the program of the start has no other mark at its end. -/
theorem cutOff_own_mark (p : String) : cutOff own (p ++ mark) = p ++ mark := by
  unfold cutOff
  rw [String.dropSuffix?_eq_dropSuffix?_toSlice]
  cases h : (p ++ mark).toSlice.dropSuffix? own with
  | none => rfl
  | some r =>
    have := String.Slice.eq_append_of_dropSuffix?_string_eq_some h
    have := congrArg (fun s : String => s.toList.getLast?) this
    simp [mark, own, String.toList_append, List.getLast?_append] at this

theorem onePoint_mark (p : String) : onePoint (p ++ mark) = p := by
  simp [onePoint, cutOff_own_mark, cutOff_append]

theorem Config.mem_begin {c : Config} {A : List State} {x : State} : x ∈ c.begin A ↔ ∃ s ∈ A, x ∈ c.begin [s] := by
  simp only [begin, List.mem_append, List.mem_filter, List.mem_map, List.mem_singleton, List.map_cons, List.map_nil]
  grind

/-- A question that starts at a plain thing starts only at points that people see as this thing. -/
theorem Config.shown_begin {c : Config} {s x : State} (hs : onePoint s.point = s.point) (h : x ∈ c.begin [s]) : shownState x = s := by
  simp only [begin, List.mem_append, List.mem_filter, List.map_cons, List.map_nil, List.mem_singleton] at h
  rcases h with rfl | ⟨rfl, -⟩
  · simp [shownState, hs]
  · simp [shownState, onePoint_mark]

end Cli
