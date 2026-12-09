module

public import MitosGate.Snapshot.Types

@[expose] public section

namespace MitosGate.Snapshot

open Land (Sha Gate)

def newest : List Check → Option Check
  | [] => none
  | c :: cs =>
    match newest cs with
    | none => some c
    | some d => if d.id < c.id then some c else some d

def isGate (head : Sha) (c : Check) : Bool :=
  c.name == "gate" && c.app == "github-actions" && c.sha == head

def conclusion (s : String) : Gate :=
  if s == "success" then .success
  else if s == "cancelled" then .cancelled
  else if s == "skipped" then .skipped
  else .failure

def gateOf (head : Sha) (cs : List Check) : Gate :=
  match newest (cs.filter (isGate head)) with
  | none => .missing
  | some c => if c.status == "completed" then conclusion c.conclusion else .pending

def rerunLimit : Nat := 3

/-- A job that hits its `timeout-minutes` concludes cancelled too, and only its annotation tells
it apart from one that someone cancelled. -/
def cancelledBy (m : String) : Bool := "The run was canceled by @".toList.isPrefixOf m.toList

def timedOut (m : String) : Bool :=
  "The job has exceeded the maximum execution time".toList.isPrefixOf m.toList

def fromRun (head : Sha) (c : Check) (y : GateRun) : Gate :=
  if y.checkId != c.id || y.head != head then .failure
  else match y with
    | .running .. => .pending
    | .completed _ _ attempt conclusion jobs notes =>
      if jobs.contains c.id && conclusion == "cancelled" && decide (attempt < rerunLimit) &&
          notes.any cancelledBy && !notes.any timedOut then .cancelled
      else .failure

def gateRead (head : Sha) (cs : List Check) (x : Option GateRun) : Gate :=
  match gateOf head cs, newest (cs.filter (isGate head)), x with
  | .cancelled, some c, some y => fromRun head c y
  | .failure, some c, some y => if c.conclusion == "failure" then fromRun head c y else .failure
  | .cancelled, _, _ => .failure
  | g, _, _ => g

def GreenIsTheNewestGateRun : Prop :=
  ∀ head cs, gateOf head cs = .success →
    ∃ c ∈ cs, isGate head c = true ∧ c.status = "completed" ∧ c.conclusion = "success" ∧
      ∀ d ∈ cs, isGate head d = true → d.id ≤ c.id

def GateReadOnlyNarrowsCancelled : Prop :=
  ∀ head cs x, gateRead head cs x = gateOf head cs ∨
    (gateOf head cs = .cancelled ∧ (gateRead head cs x = .pending ∨ gateRead head cs x = .failure)) ∨
    (gateOf head cs = .failure ∧ (gateRead head cs x = .pending ∨ gateRead head cs x = .cancelled))

def CancelledGateMayBeRerun : Prop :=
  ∀ head cs x, gateRead head cs x = .cancelled →
    ∃ c attempt jobs cancelledAnnotations, newest (cs.filter (isGate head)) = some c ∧
      c.status = "completed" ∧ (c.conclusion = "cancelled" ∨ c.conclusion = "failure") ∧
      x = some (.completed c.id head attempt "cancelled" jobs cancelledAnnotations) ∧ c.id ∈ jobs ∧
      attempt < rerunLimit ∧ (∃ m ∈ cancelledAnnotations, cancelledBy m = true) ∧
      ∀ m ∈ cancelledAnnotations, timedOut m = false

theorem newest_isSome (c : Check) (cs : List Check) : (newest (c :: cs)).isSome = true := by
  simp only [newest]
  split
  · rfl
  · split <;> rfl

theorem newest_mem {cs : List Check} {c : Check} (h : newest cs = some c) :
    c ∈ cs ∧ ∀ d ∈ cs, d.id ≤ c.id := by
  induction cs generalizing c with
  | nil => cases h
  | cons a cs ih =>
    cases hn : newest cs with
    | none =>
      have hcs : cs = [] := by
        cases cs with
        | nil => rfl
        | cons b bs =>
          have := newest_isSome b bs
          rw [hn] at this
          cases this
      subst hcs
      simp only [newest] at h
      cases h
      simp
    | some b =>
      simp only [newest, hn] at h
      obtain ⟨hb, hbm⟩ := ih hn
      split at h
      · next hlt =>
        cases h
        refine ⟨List.mem_cons_self, fun d hd => ?_⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hbm d hd) hlt)
      · next hge =>
        cases h
        refine ⟨List.mem_cons_of_mem _ hb, fun d hd => ?_⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · exact Nat.le_of_not_lt hge
        · exact hbm d hd

theorem greenIsTheNewestGateRun : GreenIsTheNewestGateRun := by
  intro head cs h
  simp only [gateOf] at h
  cases hn : newest (cs.filter (isGate head)) with
  | none => rw [hn] at h; cases h
  | some c =>
    rw [hn] at h
    obtain ⟨hm, hmax⟩ := newest_mem hn
    rw [List.mem_filter] at hm
    simp only at h
    split at h
    · next hs =>
      refine ⟨c, hm.1, hm.2, by simpa using hs, ?_, fun d hd hg => hmax d (List.mem_filter.2 ⟨hd, hg⟩)⟩
      unfold conclusion at h
      split at h
      · next hsu => simpa using hsu
      · split at h
        · cases h
        · split at h <;> cases h
    · cases h

theorem gateOf_cancelled {head : Sha} {cs : List Check} {c : Check}
    (hn : newest (cs.filter (isGate head)) = some c) (h : gateOf head cs = .cancelled) :
    c.status = "completed" ∧ c.conclusion = "cancelled" := by
  simp only [gateOf, hn] at h
  split at h
  · next hs =>
    refine ⟨by simpa using hs, ?_⟩
    unfold conclusion at h
    split at h
    · cases h
    · split at h
      · next hc => simpa using hc
      · split at h <;> cases h
  · cases h

private theorem fromRun_cancelled {head : Sha} {c : Check} {y : GateRun}
    (h : fromRun head c y = .cancelled) :
    ∃ attempt jobs notes, y = .completed c.id head attempt "cancelled" jobs notes ∧
      c.id ∈ jobs ∧ attempt < rerunLimit ∧
      (∃ m ∈ notes, cancelledBy m = true) ∧ ∀ m ∈ notes, timedOut m = false := by
  unfold fromRun at h
  split at h
  · cases h
  · next hid =>
    cases y with
    | running => cases h
    | completed ci hh attempt conclusion jobs ns =>
      simp only at h
      split at h
      · next hok =>
        simp only [GateRun.checkId, GateRun.head, Bool.or_eq_true, bne_iff_ne, ne_eq, not_or,
          Decidable.not_not] at hid
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
          List.contains_iff_mem, List.any_eq_true, List.any_eq_false] at hok
        obtain ⟨⟨⟨⟨hj, hco⟩, hat⟩, ⟨m, hm, hmc⟩⟩, hto⟩ := hok
        obtain ⟨rfl, rfl⟩ := hid
        subst hco
        exact ⟨attempt, jobs, ns, rfl, hj, hat, ⟨m, hm, hmc⟩, fun m hm => by simpa using hto m hm⟩
      · cases h

theorem gateReadOnlyNarrowsCancelled : GateReadOnlyNarrowsCancelled := by
  intro head cs x
  unfold gateRead
  cases hg : gateOf head cs with
  | cancelled =>
    cases newest (cs.filter (isGate head)) with
    | none => exact .inr (.inl ⟨by simp, .inr rfl⟩)
    | some c =>
      cases x with
      | none => exact .inr (.inl ⟨by simp, .inr rfl⟩)
      | some y =>
        simp only
        unfold fromRun
        split
        · exact .inr (.inl ⟨by simp, .inr rfl⟩)
        · cases y with
          | running => exact .inr (.inl ⟨by simp, .inl rfl⟩)
          | completed =>
            simp only
            split
            · exact .inl rfl
            · exact .inr (.inl ⟨by simp, .inr rfl⟩)
  | failure =>
    cases newest (cs.filter (isGate head)) with
    | none => exact .inl rfl
    | some c =>
      cases x with
      | none => exact .inl rfl
      | some y =>
        simp only
        split
        · unfold fromRun
          split
          · exact .inl rfl
          · cases y with
            | running => exact .inr (.inr ⟨by simp, .inl rfl⟩)
            | completed =>
              simp only
              split
              · exact .inr (.inr ⟨by simp, .inr rfl⟩)
              · exact .inl rfl
        · exact .inl rfl
  | _ => exact .inl rfl

theorem cancelledGateMayBeRerun : CancelledGateMayBeRerun := by
  intro head cs x h
  unfold gateRead at h
  cases hg : gateOf head cs with
  | cancelled =>
    rw [hg] at h
    cases hn : newest (cs.filter (isGate head)) with
    | none => rw [hn] at h; cases h
    | some c =>
      rw [hn] at h
      obtain ⟨hs, hc⟩ := gateOf_cancelled hn hg
      cases x with
      | none => cases h
      | some y =>
        simp only at h
        obtain ⟨attempt, jobs, ns, hy, hj, hat, hm, hto⟩ := fromRun_cancelled h
        subst hy
        exact ⟨c, attempt, jobs, ns, rfl, hs, .inl hc, rfl, hj, hat, hm, hto⟩
  | failure =>
    rw [hg] at h
    cases hn : newest (cs.filter (isGate head)) with
    | none => rw [hn] at h; cases h
    | some c =>
      rw [hn] at h
      have hs : c.status = "completed" := by
        simp only [gateOf, hn] at hg
        split at hg
        · next hst => simpa using hst
        · cases hg
      cases x with
      | none => cases h
      | some y =>
        simp only at h
        split at h
        · next hconc =>
          obtain ⟨attempt, jobs, ns, hy, hj, hat, hm, hto⟩ := fromRun_cancelled h
          subst hy
          exact ⟨c, attempt, jobs, ns, rfl, hs, .inr (by simpa using hconc), rfl, hj, hat, hm, hto⟩
        · cases h
  | _ => rw [hg] at h; cases h

end MitosGate.Snapshot
