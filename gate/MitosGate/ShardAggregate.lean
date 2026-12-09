module

public import MitosGate.DecideList
public import MitosGate.IndexMod

@[expose] public section

namespace MitosGate.ShardAggregate

open MitosGate.DecideList MitosGate.IndexMod

structure JobStatus where
  name : String
  conclusion : Conclusion
  deriving DecidableEq, Repr

structure ShardPolicy (Item Slot Fault : Type) where
  itemId : Item → String
  checkSlot : (expected : List Item) → (shardIndex : Nat) → (shardCount : Nat) →
    Slot → Except Fault (List String)

structure AggregateInput (Item Slot : Type) where
  jobs : List JobStatus
  count : Nat
  inventory : List Item
  shards : List Slot

inductive AggregateReject (Fault : Type) where
  | failedJob (name : String) (got : Conclusion)
  | badCount
  | emptyInventory
  | duplicateInventoryId (id : String)
  | emptyShard (k : Nat)
  | slotFault (k : Nat) (fault : Fault)
  | duplicateRecorded (id : String)
  | incompleteCoverage
  deriving DecidableEq, Repr

inductive ShardVerdict (Fault : Type) where
  | accept (coveredIds : List String)
  | reject (why : AggregateReject Fault)
  deriving DecidableEq, Repr

def firstFailedJob : List JobStatus → Option (String × Conclusion)
  | [] => none
  | j :: js =>
    match j.conclusion with
    | .success => firstFailedJob js
    | other => some (j.name, other)

theorem firstFailedJob_none_iff (jobs : List JobStatus) :
    firstFailedJob jobs = none ↔ ∀ j ∈ jobs, j.conclusion = .success := by
  induction jobs with
  | nil => simp [firstFailedJob]
  | cons j js ih =>
    cases hc : j.conclusion with
    | success =>
      simp only [firstFailedJob, hc, ih, List.mem_cons, forall_eq_or_imp, true_and]
    | other raw =>
      simp only [firstFailedJob, hc, reduceCtorEq, false_iff]
      intro hall
      have h := hall j List.mem_cons_self
      rw [hc] at h
      cases h

def collectSlots {Item Slot Fault : Type}
    (policy : ShardPolicy Item Slot Fault) (input : AggregateInput Item Slot) :
    List Nat → Except (AggregateReject Fault) (List (List String))
  | [] => .ok []
  | k :: ks =>
    match input.shards[k]? with
    | none => .error .badCount
    | some slot =>
      match policy.checkSlot (byMod input.inventory input.count k) k input.count slot with
      | .error f => .error (.slotFault k f)
      | .ok ids =>
        match collectSlots policy input ks with
        | .error e => .error e
        | .ok rest => .ok (ids :: rest)

theorem collectSlots_ok_iff {Item Slot Fault : Type}
    (policy : ShardPolicy Item Slot Fault) (input : AggregateInput Item Slot)
    (ks : List Nat) (out : List (List String)) :
    collectSlots policy input ks = .ok out ↔
      ∃ hlen : out.length = ks.length,
        ∀ j, (hj : j < ks.length) →
          ∃ slot, input.shards[ks[j]]? = some slot ∧
            policy.checkSlot (byMod input.inventory input.count ks[j]) ks[j] input.count slot =
              .ok (out[j]'(hlen ▸ hj)) := by
  induction ks generalizing out with
  | nil =>
    cases out with
    | nil => simp [collectSlots]
    | cons x xs => simp [collectSlots]
  | cons k ks ih =>
    constructor
    · intro h
      unfold collectSlots at h
      cases hs : input.shards[k]? with
      | none => simp [hs] at h
      | some slot =>
        simp only [hs] at h
        cases hc : policy.checkSlot (byMod input.inventory input.count k) k input.count slot with
        | error f => simp [hc] at h
        | ok ids =>
          simp only [hc] at h
          cases hr : collectSlots policy input ks with
          | error e => simp [hr] at h
          | ok rest =>
            simp only [hr] at h
            injection h with hout
            subst hout
            rcases (ih rest).1 hr with ⟨hlen, hall⟩
            refine ⟨by simp [hlen], fun j hj => ?_⟩
            cases j with
            | zero => exact ⟨slot, hs, hc⟩
            | succ j => exact hall j (Nat.lt_of_succ_lt_succ hj)
    · rintro ⟨hlen, hall⟩
      cases out with
      | nil => simp at hlen
      | cons ids rest =>
        have hlen' : rest.length = ks.length := by simpa using hlen
        have h0 := hall 0 (Nat.succ_pos ks.length)
        rcases h0 with ⟨slot, hs, hc⟩
        simp only [List.getElem_cons_zero] at hs hc
        have hrest : collectSlots policy input ks = .ok rest :=
          (ih rest).2 ⟨hlen', fun j hj => hall (j + 1) (Nat.succ_lt_succ hj)⟩
        simp [collectSlots, hs, hc, hrest]

theorem collectSlots_range_ok_iff {Item Slot Fault : Type}
    (policy : ShardPolicy Item Slot Fault) (input : AggregateInput Item Slot)
    (recordedByShard : List (List String)) :
    collectSlots policy input (List.range input.count) = .ok recordedByShard ↔
      ∃ hlen : recordedByShard.length = input.count,
        ∀ k, (hk : k < input.count) →
          ∃ slot, input.shards[k]? = some slot ∧
            policy.checkSlot (byMod input.inventory input.count k) k input.count slot =
              .ok (recordedByShard[k]'(hlen ▸ hk)) := by
  rw [collectSlots_ok_iff]
  constructor
  · rintro ⟨hlen, hall⟩
    have hlen' : recordedByShard.length = input.count := by simpa [List.length_range] using hlen
    refine ⟨hlen', fun k hk => ?_⟩
    have hkr : k < (List.range input.count).length := by simpa [List.length_range] using hk
    simpa [List.getElem_range] using hall k hkr
  · rintro ⟨hlen, hall⟩
    refine ⟨by simpa [List.length_range] using hlen, fun j hj => ?_⟩
    have hjk : j < input.count := by simpa [List.length_range] using hj
    simpa [List.getElem_range] using hall j hjk

def verify {Item Slot Fault : Type}
    (policy : ShardPolicy Item Slot Fault)
    (input : AggregateInput Item Slot) : ShardVerdict Fault :=
  match firstFailedJob input.jobs with
  | some (name, got) => .reject (.failedJob name got)
  | none =>
    if !(input.count != 0 && input.shards.length == input.count) then
      .reject .badCount
    else if input.inventory.isEmpty then
      .reject .emptyInventory
    else
      let invIds := input.inventory.map policy.itemId
      match firstDup invIds with
      | some dup => .reject (.duplicateInventoryId dup)
      | none =>
        match firstEmpty input.inventory input.count with
        | some k => .reject (.emptyShard k)
        | none =>
          match collectSlots policy input (List.range input.count) with
          | .error e => .reject e
          | .ok recordedByShard =>
            let u := recordedByShard.flatten
            match firstDup u with
            | some dup => .reject (.duplicateRecorded dup)
            | none =>
              if sameNames u invIds then .accept u else .reject .incompleteCoverage

theorem verify_eq_accept_iff {Item Slot Fault : Type}
    (policy : ShardPolicy Item Slot Fault) (input : AggregateInput Item Slot)
    (covered : List String) :
    verify policy input = .accept covered ↔
      (∀ j ∈ input.jobs, j.conclusion = .success) ∧
      0 < input.count ∧
      input.shards.length = input.count ∧
      input.inventory ≠ [] ∧
      (input.inventory.map policy.itemId).Nodup ∧
      (∀ k, k < input.count → byMod input.inventory input.count k ≠ []) ∧
      (∃ recordedByShard : List (List String),
        ∃ hlen : recordedByShard.length = input.count,
          (∀ k, (hk : k < input.count) →
            ∃ slot, input.shards[k]? = some slot ∧
              policy.checkSlot (byMod input.inventory input.count k) k input.count slot =
                .ok (recordedByShard[k]'(hlen ▸ hk))) ∧
          firstDup recordedByShard.flatten = none ∧
          sameNames recordedByShard.flatten (input.inventory.map policy.itemId) = true ∧
          covered = recordedByShard.flatten) := by
  constructor
  · intro h
    unfold verify at h
    cases hjobs : firstFailedJob input.jobs with
    | some p => simp [hjobs] at h
    | none =>
      simp only [hjobs] at h
      cases hcnt : (input.count != 0 && input.shards.length == input.count) with
      | false => simp [hcnt] at h
      | true =>
        simp only [hcnt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        rw [Bool.and_eq_true] at hcnt
        have hpos : 0 < input.count := Nat.pos_iff_ne_zero.2 (bne_iff_ne.1 hcnt.1)
        have hslen : input.shards.length = input.count := beq_iff_eq.1 hcnt.2
        cases hinv : input.inventory.isEmpty with
        | true => simp [hinv] at h
        | false =>
          simp only [hinv, Bool.false_eq_true, ↓reduceIte] at h
          have hinvne : input.inventory ≠ [] := by
            cases hi : input.inventory with
            | nil => simp [hi] at hinv
            | cons _ _ => simp
          cases hdup : firstDup (input.inventory.map policy.itemId) with
          | some d => simp [hdup] at h
          | none =>
            simp only [hdup] at h
            cases hemp : firstEmpty input.inventory input.count with
            | some k => simp [hemp] at h
            | none =>
              simp only [hemp] at h
              cases hcol : collectSlots policy input (List.range input.count) with
              | error e => simp [hcol] at h
              | ok rec =>
                simp only [hcol] at h
                cases hrdup : firstDup rec.flatten with
                | some d => simp [hrdup] at h
                | none =>
                  simp only [hrdup] at h
                  cases hsame : sameNames rec.flatten (input.inventory.map policy.itemId) with
                  | false => simp [hsame] at h
                  | true =>
                    simp only [hsame, ↓reduceIte] at h
                    injection h with hcov
                    rcases (collectSlots_range_ok_iff policy input rec).1 hcol with ⟨hlen, hslots⟩
                    exact ⟨(firstFailedJob_none_iff input.jobs).1 hjobs, hpos, hslen, hinvne,
                      (firstDup_none_iff_nodup _).1 hdup,
                      (firstEmpty_none_iff hpos).1 hemp,
                      rec, hlen, hslots, hrdup, hsame, hcov.symm⟩
  · rintro ⟨hjobs, hpos, hslen, hinvne, hnd, hemp, rec, hlen, hslots, hrdup, hsame, rfl⟩
    have hfj : firstFailedJob input.jobs = none := (firstFailedJob_none_iff input.jobs).2 hjobs
    have hcnt : (input.count != 0 && input.shards.length == input.count) = true := by
      rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      exact ⟨Nat.ne_of_gt hpos, hslen⟩
    have hinv : input.inventory.isEmpty = false := by
      cases hi : input.inventory with
      | nil => exact absurd hi hinvne
      | cons _ _ => rfl
    have hdup : firstDup (input.inventory.map policy.itemId) = none :=
      (firstDup_none_iff_nodup _).2 hnd
    have hfe : firstEmpty input.inventory input.count = none :=
      (firstEmpty_none_iff hpos).2 hemp
    have hcol : collectSlots policy input (List.range input.count) = .ok rec :=
      (collectSlots_range_ok_iff policy input rec).2 ⟨hlen, hslots⟩
    simp [verify, hfj, hcnt, hinv, hdup, hfe, hcol, hrdup, hsame]

theorem verify_accept_iff {Item Slot Fault : Type}
    (policy : ShardPolicy Item Slot Fault) (input : AggregateInput Item Slot) :
    (∃ covered, verify policy input = .accept covered) ↔
      (∀ j ∈ input.jobs, j.conclusion = .success) ∧
      0 < input.count ∧
      input.shards.length = input.count ∧
      input.inventory ≠ [] ∧
      (input.inventory.map policy.itemId).Nodup ∧
      (∀ k, k < input.count → byMod input.inventory input.count k ≠ []) ∧
      (∃ recordedByShard : List (List String),
        ∃ hlen : recordedByShard.length = input.count,
          (∀ k, (hk : k < input.count) →
            ∃ slot, input.shards[k]? = some slot ∧
              policy.checkSlot (byMod input.inventory input.count k) k input.count slot =
                .ok (recordedByShard[k]'(hlen ▸ hk))) ∧
          firstDup recordedByShard.flatten = none ∧
          sameNames recordedByShard.flatten (input.inventory.map policy.itemId) = true) := by
  constructor
  · rintro ⟨covered, h⟩
    rcases (verify_eq_accept_iff policy input covered).1 h with
      ⟨h1, h2, h3, h4, h5, h6, rec, hlen, h7, h8, h9, _⟩
    exact ⟨h1, h2, h3, h4, h5, h6, rec, hlen, h7, h8, h9⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, rec, hlen, h7, h8, h9⟩
    exact ⟨rec.flatten, (verify_eq_accept_iff policy input rec.flatten).2
      ⟨h1, h2, h3, h4, h5, h6, rec, hlen, h7, h8, h9, rfl⟩⟩

namespace Fixture

def echoPolicy : ShardPolicy String (Except String (List String)) String where
  itemId := id
  checkSlot _ _ _ slot := slot

def goodInput : AggregateInput String (Except String (List String)) where
  jobs := [⟨"checks", .success⟩, ⟨"shards", .success⟩]
  count := 2
  inventory := ["a", "b", "c"]
  shards := [.ok ["a", "c"], .ok ["b"]]

theorem acceptComplete :
    verify echoPolicy goodInput = .accept ["a", "c", "b"] := by
  decide

theorem rejectFailedJob :
    verify echoPolicy { goodInput with jobs := [⟨"checks", .other "failure"⟩] } =
      .reject (.failedJob "checks" (.other "failure")) := by
  decide

theorem rejectBadCountZero :
    verify echoPolicy { goodInput with count := 0, shards := [] } =
      .reject .badCount := by
  decide

theorem rejectBadCountMismatch :
    verify echoPolicy { goodInput with count := 3 } =
      .reject .badCount := by
  decide

theorem rejectEmptyInventory :
    verify echoPolicy { goodInput with inventory := [] } =
      .reject .emptyInventory := by
  decide

theorem rejectDuplicateInventory :
    verify echoPolicy { goodInput with inventory := ["a", "a", "b"] } =
      .reject (.duplicateInventoryId "a") := by
  decide

theorem rejectEmptyShard :
    verify echoPolicy { goodInput with inventory := ["a"], count := 2, shards := [.ok ["a"], .ok []] } =
      .reject (.emptyShard 1) := by
  decide

theorem rejectSlotFault :
    verify echoPolicy { goodInput with shards := [.ok ["a", "c"], .error "boom"] } =
      .reject (.slotFault 1 "boom") := by
  decide

theorem rejectDuplicateRecorded :
    verify echoPolicy { goodInput with shards := [.ok ["a", "c"], .ok ["a", "b"]] } =
      .reject (.duplicateRecorded "a") := by
  decide

theorem rejectIncompleteCoverage :
    verify echoPolicy { goodInput with shards := [.ok ["a"], .ok ["b"]] } =
      .reject .incompleteCoverage := by
  decide

end Fixture

end MitosGate.ShardAggregate
