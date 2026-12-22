module

public import Cslib.Foundations.Semantics.LTS.Termination
public import MitosGate.Parallel.Sched

@[expose] public section

/-!
The scheduler of `MitosGate.Parallel.Sched` as a CSLib labelled transition system. `Inv` holds of
every state it reaches (`Sched.inv`), and every run from a list of jobs stops
(`Sched.lts_boundedUpTo`, `Sched.lts_terminating`).
-/

namespace MitosGate.Parallel

open Cslib

/-- What the scheduler does in one step. -/
inductive Step (α : Type) where
  | start (j : α)
  | finish (j : α)

/-- The scheduler's steps: it starts the job `start?` returns, and a running job finishes. -/
def Sched.lts {α : Type} [BEq α] (n : Nat) (heavy : α → Bool) : LTS (Sched α) (Step α) where
  Tr s μ s' := match μ with
    | .start j => s.start? n heavy = some (j, s')
    | .finish j => j ∈ s.running ∧ s' = s.finish j

theorem canReach_step {State Label : Type} {lts : LTS State Label} {s₀ s s' : State} {μ : Label}
    (h : lts.CanReach s₀ s) (ht : lts.Tr s μ s') : lts.CanReach s₀ s' :=
  h.elim fun μs hs => ⟨μs ++ [μ], hs.stepR _ ht⟩

variable {α : Type} [BEq α] [LawfulBEq α] {n : Nat} {heavy : α → Bool} {jobs : List α}

theorem Sched.trInv (hn : 1 ≤ n) : (Sched.lts n heavy).TrInv (Inv n heavy jobs)
  | _, .start _, _, ht, h => h.start hn ht
  | _, .finish _, _, ⟨hj, hs⟩, h => hs ▸ h.finish hj

theorem Sched.inv {s : Sched α} (hn : 1 ≤ n) (h : (Sched.lts n heavy).CanReach (.init jobs) s) :
    Inv n heavy jobs s :=
  h.elim fun _ hs => LTS.mtrInv_of_trInv (Sched.trInv hn) _ _ _ hs (.init n heavy jobs)

theorem Sched.complete {s : Sched α} (hn : 1 ≤ n)
    (h : (Sched.lts n heavy).CanReach (.init jobs) s) (hr : s.running = [])
    (hs : s.start? n heavy = none) : s.pending = [] ∧ s.done.Perm jobs :=
  (Sched.inv hn h).complete hn hr hs

theorem Sched.tr_measure {s s' : Sched α} :
    ∀ {μ : Step α}, (Sched.lts n heavy).Tr s μ s' → s'.measure < s.measure
  | .start _, h => start?_measure h
  | .finish _, ⟨hj, h⟩ => h ▸ finish_measure hj

/-- From `jobs`, the scheduler takes at most two steps per job. The bound is on the states it
reaches from there: `Sched.lts` as a whole has none, because a longer queue has a longer run. -/
theorem Sched.lts_boundedUpTo (n : Nat) (heavy : α → Bool) (jobs : List α) :
    ((Sched.lts n heavy).generatedBy (.init jobs)).BoundedUpTo (2 * jobs.length + 1) := by
  intro s μs s' h
  have hs : s.1.measure ≤ 2 * jobs.length :=
    LTS.mtrInv_of_trInv (p := (·.measure ≤ 2 * jobs.length))
      (fun _ _ _ ht hm => (Sched.tr_measure ht).le.trans hm) _ _ _ s.2.choose_spec
      (by simp [Sched.measure, Sched.init])
  have hl : s'.1.measure + μs.length ≤ s.1.measure := by
    clear hs
    induction h with
    | refl => simp
    | stepL ht _ ih => have := Sched.tr_measure ht.2.2; simp only [List.length_cons]; omega
  omega

/-- The scheduler stops: no run from `jobs` is infinite. -/
theorem Sched.lts_terminating (n : Nat) (heavy : α → Bool) (jobs : List α) :
    ((Sched.lts n heavy).generatedBy (.init jobs)).Terminating :=
  LTS.Bounded.toTerminating _ ⟨_, Sched.lts_boundedUpTo n heavy jobs⟩

end MitosGate.Parallel
