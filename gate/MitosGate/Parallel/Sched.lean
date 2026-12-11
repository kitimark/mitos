module

@[expose] public section

/-!
The job scheduler's model: which jobs may start, which are running, which are done. At most `n`
run at once, a heavy job runs alone, and the queue is FIFO (`Reach.inv`). Nothing here runs a job.
`MitosGate.Parallel` drives it, and `MitosGate.CheatsRun` uses it through that module.
-/

namespace MitosGate.Parallel

structure Sched (α : Type) where
  pending : List α
  running : List α
  done : List α

def Sched.init {α : Type} (jobs : List α) : Sched α := ⟨jobs, [], []⟩

def mayStart {α : Type} (n : Nat) (heavy : α → Bool) (running : List α) (j : α) : Bool :=
  if heavy j then running.isEmpty else running.length < n && !running.any heavy

def Sched.start? {α : Type} (n : Nat) (heavy : α → Bool) (s : Sched α) : Option (α × Sched α) :=
  match s.pending with
  | j :: rest => if mayStart n heavy s.running j then some (j, ⟨rest, s.running ++ [j], s.done⟩) else none
  | [] => none

def Sched.finish {α : Type} [BEq α] (s : Sched α) (j : α) : Sched α :=
  ⟨s.pending, s.running.erase j, s.done ++ [j]⟩

inductive Reach {α : Type} [BEq α] (n : Nat) (heavy : α → Bool) (jobs : List α) : Sched α → Prop
  | init : Reach n heavy jobs (.init jobs)
  | start {s s' : Sched α} {j : α} : Reach n heavy jobs s → s.start? n heavy = some (j, s') →
      Reach n heavy jobs s'
  | finish {s : Sched α} {j : α} : Reach n heavy jobs s → j ∈ s.running →
      Reach n heavy jobs (s.finish j)

structure Inv {α : Type} (n : Nat) (heavy : α → Bool) (jobs : List α) (s : Sched α) : Prop where
  fifo : ∃ k, s.pending = jobs.drop k ∧ (s.done ++ s.running).Perm (jobs.take k)
  atMost : s.running.length ≤ n
  alone : ∀ j ∈ s.running, heavy j = true → s.running = [j]

theorem Sched.start?_eq_some {α : Type} {n : Nat} {heavy : α → Bool} {s s' : Sched α} {j : α}
    (h : s.start? n heavy = some (j, s')) :
    ∃ rest, s.pending = j :: rest ∧ mayStart n heavy s.running j = true ∧
      s' = ⟨rest, s.running ++ [j], s.done⟩ := by
  unfold Sched.start? at h
  split at h
  · rename_i j' rest hp
    split at h
    · cases h; exact ⟨rest, hp, by assumption, rfl⟩
    · cases h
  · cases h

theorem Reach.inv {α : Type} [BEq α] [LawfulBEq α] {n : Nat} {heavy : α → Bool} {jobs : List α}
    {s : Sched α} (hn : 1 ≤ n) (h : Reach n heavy jobs s) : Inv n heavy jobs s := by
  induction h with
  | init => exact ⟨⟨0, by simp [Sched.init], by simp [Sched.init]⟩, by simp [Sched.init],
      by simp [Sched.init]⟩
  | @start s s' j _ hs ih =>
    obtain ⟨rest, hp, hm, rfl⟩ := Sched.start?_eq_some hs
    obtain ⟨⟨k, hk, hperm⟩, hat, hal⟩ := ih
    rw [hk] at hp
    have hj : jobs[k]? = some j := by rw [← List.head?_drop, hp]; rfl
    refine ⟨⟨k + 1, ?_, ?_⟩, ?_, ?_⟩
    · show rest = jobs.drop (k + 1)
      rw [show k + 1 = k + 1 from rfl, ← List.drop_drop, hp]; rfl
    · show (s.done ++ (s.running ++ [j])).Perm (jobs.take (k + 1))
      rw [List.take_add_one, hj, ← List.append_assoc]
      exact hperm.append_right [j]
    · show (s.running ++ [j]).length ≤ n
      simp only [List.length_append, List.length_cons, List.length_nil]
      unfold mayStart at hm
      split at hm
      · simp only [List.isEmpty_iff] at hm; simp [hm]; omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; omega
    · show ∀ x ∈ s.running ++ [j], heavy x = true → s.running ++ [j] = [x]
      intro x hx hhx
      simp only [List.mem_append, List.mem_singleton] at hx
      unfold mayStart at hm
      split at hm
      · simp only [List.isEmpty_iff] at hm
        rw [hm] at hx ⊢
        simp at hx; subst hx; rfl
      · rename_i hjh
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false] at hm
        rcases hx with hx | rfl
        · exact absurd hhx (by simpa using hm.2 x hx)
        · exact absurd hhx hjh
  | @finish s j _ hj ih =>
    obtain ⟨⟨k, hk, hperm⟩, hat, hal⟩ := ih
    refine ⟨⟨k, hk, ?_⟩, ?_, ?_⟩
    · show (s.done ++ [j] ++ s.running.erase j).Perm (jobs.take k)
      rw [List.append_assoc, List.singleton_append]
      exact ((List.perm_cons_erase hj).symm.append_left s.done).trans hperm
    · show (s.running.erase j).length ≤ n
      exact Nat.le_trans List.length_erase_le hat
    · show ∀ x ∈ s.running.erase j, heavy x = true → s.running.erase j = [x]
      intro x hx hhx
      have hrx := hal x (List.mem_of_mem_erase hx) hhx
      rw [hrx] at hj hx
      simp only [List.mem_singleton] at hj
      subst hj
      simp at hx

theorem start?_isSome {α : Type} {n : Nat} {heavy : α → Bool} {s : Sched α} (hn : 1 ≤ n)
    (hr : s.running = []) (hp : s.pending ≠ []) : (s.start? n heavy).isSome := by
  unfold Sched.start?
  cases h : s.pending with
  | nil => exact absurd h hp
  | cons j rest =>
    simp only [mayStart, hr, List.isEmpty_nil, List.length_nil, List.any_nil, Bool.not_false,
      Bool.and_true]
    split <;> simp <;> omega

def Sched.measure {α : Type} (s : Sched α) : Nat := 2 * s.pending.length + s.running.length

theorem start?_measure {α : Type} {n : Nat} {heavy : α → Bool} {s s' : Sched α} {j : α}
    (h : s.start? n heavy = some (j, s')) : s'.measure < s.measure := by
  obtain ⟨rest, hp, -, rfl⟩ := Sched.start?_eq_some h
  simp [Sched.measure, hp]; omega

theorem finish_measure {α : Type} [BEq α] [LawfulBEq α] {s : Sched α} {j : α} (hj : j ∈ s.running) :
    (s.finish j).measure < s.measure := by
  simp only [Sched.measure, Sched.finish, List.length_erase_of_mem hj]
  have := List.length_pos_of_mem hj
  omega

theorem Reach.complete {α : Type} [BEq α] [LawfulBEq α] {n : Nat} {heavy : α → Bool}
    {jobs : List α} {s : Sched α} (hn : 1 ≤ n) (h : Reach n heavy jobs s) (hr : s.running = [])
    (hs : s.start? n heavy = none) : s.pending = [] ∧ s.done.Perm jobs := by
  have hp : s.pending = [] := by
    cases hpe : s.pending with
    | nil => rfl
    | cons j rest =>
      have := start?_isSome (heavy := heavy) hn hr (by simp [hpe])
      simp [hs] at this
  obtain ⟨⟨k, hk, hperm⟩, -, -⟩ := h.inv hn
  refine ⟨hp, ?_⟩
  rw [hr, List.append_nil] at hperm
  rw [hp] at hk
  have : jobs.take k = jobs := List.take_of_length_le (List.drop_eq_nil_iff.mp hk.symm)
  rw [this] at hperm
  exact hperm

namespace Fixture

/-- A heavy job behind a running one waits, and the jobs behind it wait too. -/
theorem heavyWaits :
    ((Sched.init [0, 1, 2]).start? 3 (fun j => j == 1)).isSome = true ∧
    (((Sched.init [0, 1, 2]).start? 3 (fun j => j == 1)).bind
      fun p => p.2.start? 3 (fun j => j == 1)) = none := by
  decide

/-- At most `n` run at once. -/
theorem atMostN :
    (((Sched.init [0, 1, 2]).start? 2 (fun _ => false)).bind fun p =>
      (p.2.start? 2 (fun _ => false)).bind fun q => q.2.start? 2 (fun _ => false)) = none := by
  decide

end Fixture

end MitosGate.Parallel
