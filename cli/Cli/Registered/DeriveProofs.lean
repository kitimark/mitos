module

public import Cli.Registered.Derive

/-! # `derive` gives all that the rules give, and nothing else -/

set_option autoImplicit false

public section

namespace Registered

set_option linter.unusedSectionVars false

/-- The least set with `start` in it that is closed under the rules. -/
inductive Derives {α : Type} (rules : α → List (α × List α)) (start : List α) : α → Prop
  | start {x} : x ∈ start → Derives rules start x
  | rule {x y others} : Derives rules start x → (y, others) ∈ rules x → (∀ z ∈ others, Derives rules start z) → Derives rules start y

namespace Derive
variable {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]

/-- The rule for `m` is on its way: it has fired, or it waits for something that is not there. -/
def State.Has (s : State α) (m : α) (needs : List α) : Prop :=
  m ∈ s.known ∨ m ∈ s.todo ∨ ∃ y ys, (m, ys) ∈ s.later.getD y [] ∧ y ∉ s.known ∧ y ∈ needs ∧ ∀ z ∈ ys, z ∈ needs

theorem mem_of_dropWhile {p : α → Bool} {l ys : List α} {y : α} (h : l.dropWhile p = y :: ys) :
    p y = false ∧ y ∈ l ∧ (∀ z ∈ ys, z ∈ l) ∧ ∀ z ∈ l, p z = true ∨ z = y ∨ z ∈ ys := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.dropWhile_cons] at h
    split at h
    · next ha => obtain ⟨h1, h2, h3, h4⟩ := ih h; grind
    · next ha => cases h; grind

theorem all_of_dropWhile {p : α → Bool} {l : List α} (h : l.dropWhile p = []) : ∀ z ∈ l, p z = true := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.dropWhile_cons] at h; split at h <;> grind

theorem take_known (s : State α) (r) : (s.take r).known = s.known := by unfold State.take; split <;> rfl

theorem later_take {s : State α} {y : α} {ys m} (z : α) :
    (s.later.insert y ((m, ys) :: s.later.getD y [])).getD z [] = if y == z then (m, ys) :: s.later.getD y [] else s.later.getD z [] := by
  simp [Std.HashMap.getD_insert]

theorem has_take {s : State α} {m needs} (r) (h : s.Has m needs) : (s.take r).Has m needs := by
  unfold State.Has at *
  rw [take_known]
  unfold State.take
  split
  · grind
  · rcases h with h | h | ⟨y, ys, h1, h2⟩
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr ⟨y, ys, ?_, h2⟩)
      simp only [later_take]
      split <;> simp_all

theorem has_taken (s : State α) (m : α) {ys needs : List α} (h : ∀ z ∈ ys, z ∈ needs) : (s.take (m, ys)).Has m needs := by
  unfold State.Has
  rw [take_known]
  unfold State.take
  split
  · simp
  · next y zs hd =>
    obtain ⟨h1, h2, h3, _⟩ := mem_of_dropWhile hd
    refine .inr (.inr ⟨y, zs, ?_, ?_, h _ h2, fun z hz => h z (h3 z hz)⟩)
    · simp
    · simpa using h1

theorem fold_known (l : List (α × List α)) (s : State α) : (l.foldl State.take s).known = s.known := by
  induction l generalizing s with
  | nil => rfl
  | cons r l ih => rw [List.foldl_cons, ih, take_known]

theorem has_fold {s : State α} {m needs} (l : List (α × List α)) (h : s.Has m needs) : (l.foldl State.take s).Has m needs := by
  induction l generalizing s with
  | nil => exact h
  | cons r l ih => exact ih (has_take r h)

theorem has_folded {l : List (α × List α)} (s : State α) {m ys needs} (hm : (m, ys) ∈ l) (h : ∀ z ∈ ys, z ∈ needs) :
    (l.foldl State.take s).Has m needs := by
  induction l generalizing s with
  | nil => simp at hm
  | cons r l ih =>
    rcases List.mem_cons.1 hm with rfl | hm
    · exact has_fold l (has_taken s m h)
    · exact ih _ hm

variable {rules : α → List (α × List α)} {start : List α}

/-- Nothing is there without a reason. -/
structure Sound (rules : α → List (α × List α)) (start : List α) (s : State α) : Prop where
  known : ∀ x ∈ s.known, Derives rules start x
  todo : ∀ x ∈ s.todo, Derives rules start x
  later : ∀ y m ys, (m, ys) ∈ s.later.getD y [] → Derives rules start y → (∀ z ∈ ys, Derives rules start z) → Derives rules start m

theorem Sound.take {s : State α} (h : Sound rules start s) {m ys} (hr : (∀ z ∈ ys, Derives rules start z) → Derives rules start m) :
    Sound rules start (s.take (m, ys)) := by
  unfold State.take
  split
  · next hd =>
    have := all_of_dropWhile hd
    exact ⟨h.known, by have := hr fun z hz => h.known z (by simpa using this z hz); have := h.todo; grind, h.later⟩
  · next y zs hd =>
    obtain ⟨_, _, _, h4⟩ := mem_of_dropWhile hd
    refine ⟨h.known, h.todo, fun a b cs hb ha hc => ?_⟩
    simp only [later_take] at hb
    split at hb
    · next e =>
      have e := eq_of_beq e
      subst e
      rcases List.mem_cons.1 hb with e | hb
      · cases e
        refine hr fun z hz => ?_
        rcases h4 z hz with hk | rfl | hz
        · exact h.known z (by simpa using hk)
        · exact ha
        · exact hc z hz
      · exact h.later _ _ _ hb ha hc
    · exact h.later _ _ _ hb ha hc

theorem Sound.fold {l : List (α × List α)} {s : State α} (h : Sound rules start s)
    (hr : ∀ m ys, (m, ys) ∈ l → (∀ z ∈ ys, Derives rules start z) → Derives rules start m) : Sound rules start (l.foldl State.take s) := by
  induction l generalizing s with
  | nil => exact h
  | cons r l ih => exact ih (h.take (hr r.1 r.2 (by simp))) fun m ys hm => hr m ys (by simp [hm])

/-- No rule is lost. -/
structure Whole (rules : α → List (α × List α)) (start : List α) (s : State α) : Prop where
  start : ∀ x ∈ start, x ∈ s.known ∨ x ∈ s.todo
  rules : ∀ x ∈ s.known, ∀ m ys, (m, ys) ∈ rules x → s.Has m ys

/-- What is left to find. -/
def left (all : List α) (s : State α) : Nat := all.countP fun x => !s.known.contains x

theorem mem_run {all : List α} (hall : ∀ x, Derives rules start x → x ∈ all) (fuel : Nat) (s : State α)
    (hs : Sound rules start s) (hw : Whole rules start s) (hf : left all s ≤ fuel) (x : α) :
    x ∈ run rules fuel s ↔ Derives rules start x := by
  -- At the end nothing waits for something that is there.
  have done (s : State α) (hs : Sound rules start s) (hw : Whole rules start s) (ht : ∀ x ∈ s.todo, x ∈ s.known) (x : α) :
      x ∈ s.known ↔ Derives rules start x := by
    refine ⟨hs.known x, fun h => ?_⟩
    induction h with
    | start h => exact (hw.start _ h).elim id (ht _)
    | rule _ hr _ hx ho =>
      rcases hw.rules _ hx _ _ hr with h | h | ⟨y, ys, _, hy, hyn, _⟩
      · exact h
      · exact ht _ h
      · exact absurd (ho y hyn) hy
  induction fuel generalizing s with
  | zero =>
    refine done s hs hw (fun y hy => ?_) x
    have := List.countP_eq_zero.1 (Nat.le_zero.1 hf) y (hall y (hs.todo y hy))
    simpa using this
  | succ fuel ih =>
    unfold run
    split
    · next hd => exact done s hs hw (fun y hy => by simpa using all_of_dropWhile hd y hy) x
    · next y rest hd =>
      obtain ⟨hy, hyt, hrest, hsplit⟩ := mem_of_dropWhile hd
      have dy := hs.todo y hyt
      have hsound : Sound rules start { s with known := s.known.insert y, todo := rest } :=
        ⟨fun z hz => by
          rcases Std.HashSet.mem_insert.1 hz with e | hz
          · exact (eq_of_beq e) ▸ dy
          · exact hs.known z hz, fun z hz => hs.todo z (hrest z hz), hs.later⟩
      -- What was on its way still is. If it waited for `y`, it is taken now.
      have keep {m needs} (h : s.Has m needs) :
          ((s.later.getD y [] ++ rules y).foldl State.take { s with known := s.known.insert y, todo := rest }).Has m needs := by
        rcases h with h | h | ⟨a, ys, h1, h2, h3, h4⟩
        · exact has_fold _ (.inl (by simp [h]))
        · rcases hsplit m h with h | rfl | h
          · exact has_fold _ (.inl (by simp at h; simp [h]))
          · exact has_fold _ (.inl (by simp))
          · exact has_fold _ (.inr (.inl h))
        · by_cases e : y = a
          · subst e
            exact has_folded _ (List.mem_append_left _ h1) h4
          · exact has_fold _ (.inr (.inr ⟨a, ys, h1, by simp [e, h2], h3, h4⟩))
      refine ih _ (hsound.fold fun m ys hm ho => ?_) ⟨fun z hz => ?_, fun z hz m ys hr => ?_⟩ ?_
      · rcases List.mem_append.1 hm with hm | hm
        · exact hs.later _ _ _ hm dy ho
        · exact .rule dy hm ho
      · have : s.Has z [] := (hw.start z hz).elim .inl fun h => .inr (.inl h)
        rcases keep this with h | h | ⟨_, _, _, _, h, _⟩
        · exact .inl h
        · exact .inr h
        · simp at h
      · rw [fold_known] at hz
        rcases Std.HashSet.mem_insert.1 hz with e | hz
        · have e := eq_of_beq e
          subst e
          exact has_folded _ (List.mem_append_right _ hr) fun _ h => h
        · exact keep (hw.rules z hz m ys hr)
      · refine Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ?_ hf)
        unfold left
        rw [fold_known]
        show all.countP (fun x => !(s.known.insert y).contains x) < all.countP (fun x => !s.known.contains x)
        have hya := hall y dy
        clear hf ih done keep hsound hall
        induction all with
        | nil => simp at hya
        | cons a all ih =>
          have mono : all.countP (fun x => !(s.known.insert y).contains x) ≤ all.countP (fun x => !s.known.contains x) :=
            List.countP_mono_left fun z _ h => by simp_all
          simp only [List.countP_cons]
          rcases List.mem_cons.1 hya with rfl | hya
          · have hy' : s.known.contains y = false := hy
            simp only [Std.HashSet.contains_insert_self, hy']
            simp; exact Nat.lt_succ_of_le (by simpa using mono)
          · have := ih hya
            have : (if (!(s.known.insert y).contains a) = true then 1 else 0) ≤ (if (!s.known.contains a) = true then 1 else 0) := by
              simp only [Std.HashSet.contains_insert]
              cases s.known.contains a <;> cases y == a <;> simp
            omega

end Derive

/-- `derive` gives exactly what the rules give, if `all` has at least all of that and there is a step for each. -/
theorem mem_derive {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] {rules : α → List (α × List α)} {start all : List α}
    (hall : ∀ x, Derives rules start x → x ∈ all) {fuel : Nat} (hf : all.length ≤ fuel) (x : α) :
    x ∈ derive rules fuel start ↔ Derives rules start x :=
  Derive.mem_run hall fuel ⟨∅, start, ∅⟩ ⟨by simp, fun _ h => .start h, by simp⟩ ⟨fun _ h => .inr h, by simp⟩
    (Nat.le_trans List.countP_le_length hf) x


end Registered
