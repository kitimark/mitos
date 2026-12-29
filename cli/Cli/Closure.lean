module

public import Init.Data.List.Basic
import all Init.Data.List.Basic

public section

/-!
# All that some starts lead to

One search for the names of targets. It counts its steps, so it ends for each `next`. If the steps run out it says so, and
the caller makes a hole of that.
-/

namespace Cli

/-- What the starts lead to by `next`, in any number of steps. -/
inductive LeadsTo {α : Type} (next : α → List α) (starts : List α) : α → Prop where
  | here {x} : x ∈ starts → LeadsTo next starts x
  | step {x y} : LeadsTo next starts x → y ∈ next x → LeadsTo next starts y

/-- All that the starts lead to, or `none` if that takes more than `n` steps. The caller makes a hole of `none`. -/
def reachAll {α : Type} [BEq α] (next : α → List α) : Nat → List α → List α → Option (List α)
  | _, [], seen => some seen.reverse
  | 0, _ :: _, _ => none
  | n + 1, x :: todo, seen =>
    if seen.contains x then reachAll next n todo seen else reachAll next n (next x ++ todo) (x :: seen)

private theorem reachAll_closed {α : Type} [BEq α] [LawfulBEq α] {next : α → List α} : ∀ {n : Nat} {todo seen out : List α},
    reachAll next n todo seen = some out → (∀ x ∈ seen, ∀ y ∈ next x, y ∈ seen ∨ y ∈ todo) →
    (∀ x ∈ todo, x ∈ out) ∧ (∀ x ∈ seen, x ∈ out) ∧ ∀ x ∈ out, ∀ y ∈ next x, y ∈ out
  | n, [], seen, out, h, hs => by
    cases n <;> (cases h; simpa using hs)
  | n + 1, x :: todo, seen, out, h, hs => by
    unfold reachAll at h
    split at h
    · next hx =>
      have hx : x ∈ seen := by simpa using hx
      obtain ⟨h1, h2, h3⟩ := reachAll_closed h fun a ha y hy => (hs a ha y hy).elim .inl fun h =>
        (List.mem_cons.1 h).elim (fun e => .inl (e ▸ hx)) .inr
      exact ⟨fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ h2 x hx) (h1 y), h2, h3⟩
    · obtain ⟨h1, h2, h3⟩ := reachAll_closed h fun a ha y hy => by
        rcases List.mem_cons.1 ha with rfl | ha
        · exact .inr (List.mem_append_left _ hy)
        · rcases hs a ha y hy with h | h
          · exact .inl (List.mem_cons_of_mem _ h)
          · exact (List.mem_cons.1 h).elim (fun e => .inl (e ▸ List.mem_cons_self)) fun h => .inr (List.mem_append_right _ h)
      exact ⟨fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ h2 x List.mem_cons_self) fun h => h1 y (List.mem_append_right _ h),
        fun y hy => h2 y (List.mem_cons_of_mem _ hy), h3⟩

/-- **Nothing that the starts lead to is left out.** -/
theorem reachAll_all {α : Type} [BEq α] [LawfulBEq α] {next : α → List α} {n : Nat} {starts out : List α}
    (h : reachAll next n starts [] = some out) {x : α} (hx : LeadsTo next starts x) : x ∈ out := by
  obtain ⟨h1, -, h3⟩ := reachAll_closed h (by simp)
  induction hx with
  | here h => exact h1 _ h
  | step _ hy ih => exact h3 _ ih _ hy

end Cli
