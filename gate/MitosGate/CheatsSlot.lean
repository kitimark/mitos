module

public import MitosGate.CheatsRecord
public import MitosGate.IndexMod

@[expose] public section

namespace MitosGate.CheatsAggregate

open MitosGate.CheatsShard
open MitosGate.IndexMod

/-- The first witness check that fails, or `none` when timing, both logs and the table all hold.
The shard index is only the reject text: `none` does not depend on it. -/
def witnessFault (k : Nat) (files : List String) (timing table name : String) : Option CorpusReject :=
  if !(timingHas timing name modeLint) || !(timingHas timing name modeComparator) then
    some (.timingDrops k name)
  else if !files.contains (logName name modeLint) then
    some (.missingLog k name modeLint)
  else if !files.contains (logName name modeComparator) then
    some (.missingLog k name modeComparator)
  else if !tableOk table name then
    some (.tableDrops k name)
  else
    none

def witnessOk (files : List String) (timing table name : String) : Bool :=
  (witnessFault 0 files timing table name).isNone

theorem witnessOk_iff (k : Nat) (files : List String) (timing table name : String) :
    witnessOk files timing table name = true ↔ witnessFault k files timing table name = none := by
  unfold witnessOk
  have hsame :
      (witnessFault 0 files timing table name).isNone =
        (witnessFault k files timing table name).isNone := by
    simp only [witnessFault]
    repeat (first | rfl | split)
  rw [hsame]
  cases witnessFault k files timing table name <;> simp

def witnessProblem (k : Nat) (files : List String) (timing table : String) :
    List String → Option CorpusReject
  | [] => none
  | name :: names =>
    match witnessFault k files timing table name with
    | some r => some r
    | none => witnessProblem k files timing table names

def slotFault (expected : List String) (f : ShardFiles) (k : Nat) :
    Option CorpusReject :=
  match f.exitText with
  | none => some (.noExit k)
  | some t =>
    if !exitOk t then
      some (.badExit k (normalizeExit t))
    else
      match f.casesText with
      | none => some (.noCaseList k)
      | some ct =>
        if parseCaseList ct == expected then
          match f.timingText with
          | none => some (.noTiming k)
          | some timing =>
            if !timingHeaded timing then
              some (.timingHeader k)
            else
              match f.tableText with
              | none => some (.noTable k)
              | some table =>
                witnessProblem k f.regularFiles timing table (parseCaseList ct)
        else
          some (.caseList k)

def slotProblem (expected : List String) (slot : ShardSlot) (k : Nat) : Option CorpusReject :=
  match slot with
  | .absent => some (.missingShard k)
  | .present f => slotFault expected f k

theorem slotFault_none_iff (expected : List String) (f : ShardFiles) (k : Nat) :
    slotFault expected f k = none ↔
      ∃ t ct timing table,
        f.exitText = some t ∧ exitOk t = true ∧
          f.casesText = some ct ∧ parseCaseList ct = expected ∧
          f.timingText = some timing ∧ timingHeaded timing = true ∧ f.tableText = some table ∧
          witnessProblem k f.regularFiles timing table (parseCaseList ct) = none := by
  unfold slotFault
  repeat' split
  all_goals simp_all

theorem witnessFault_none_iff (k : Nat) (files : List String) (timing table name : String) :
    witnessFault k files timing table name = none ↔
      timingHas timing name modeLint = true ∧ timingHas timing name modeComparator = true ∧
        files.contains (logName name modeLint) = true ∧
        files.contains (logName name modeComparator) = true ∧
        tableOk table name = true := by
  unfold witnessFault
  constructor
  · intro h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · simp_all
  · intro h
    rcases h with ⟨h1, h2, h3, h4, h5⟩
    simp only [List.contains_eq_mem, decide_eq_true_eq] at h3 h4
    simp [h1, h2, h3, h4, h5]

theorem witness_none_iff (k : Nat) (files : List String) (timing table : String) (names : List String) :
    witnessProblem k files timing table names = none ↔
      ∀ name ∈ names,
        timingHas timing name modeLint = true ∧ timingHas timing name modeComparator = true ∧
          files.contains (logName name modeLint) = true ∧
          files.contains (logName name modeComparator) = true ∧
          tableOk table name = true := by
  induction names with
  | nil => simp [witnessProblem]
  | cons name names ih =>
    cases hf : witnessFault k files timing table name with
    | some r =>
      constructor
      · intro h
        simp [witnessProblem, hf] at h
      · intro hall
        have hn :=
          (witnessFault_none_iff k files timing table name).mpr
            (hall name (List.mem_cons_self (a := name)))
        simp [hf] at hn
    | none =>
      simp only [witnessProblem, hf]
      constructor
      · intro hrest n hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact (witnessFault_none_iff k files timing table n).mp hf
        · exact (ih.mp hrest) n hmem
      · intro hall
        exact ih.mpr fun n hmem => hall n (List.mem_cons_of_mem name hmem)

theorem slotProblem_none_iff (expected : List String) (slot : ShardSlot) (k : Nat) :
    slotProblem expected slot k = none ↔
      ∃ f t ct timing table,
        slot = .present f ∧
          f.exitText = some t ∧ exitOk t = true ∧
          f.casesText = some ct ∧ parseCaseList ct = expected ∧
          f.timingText = some timing ∧ timingHeaded timing = true ∧ f.tableText = some table ∧
          witnessProblem k f.regularFiles timing table (parseCaseList ct) = none := by
  cases slot <;> simp [slotProblem, slotFault_none_iff]

/-- The case ids of a slot in which `slotProblem` finds nothing, or what it finds. -/
def checkSlot (expected : List String) (k _count : Nat) (slot : ShardSlot) :
    Except CorpusReject (List String) :=
  match slotProblem expected slot k with
  | some r => .error r
  | none => .ok expected

theorem checkSlot_ok_iff (expected : List String) (k count : Nat) (slot : ShardSlot)
    (ids : List String) :
    checkSlot expected k count slot = .ok ids ↔
      slotProblem expected slot k = none ∧ ids = expected := by
  cases h : slotProblem expected slot k <;> simp [checkSlot, h, eq_comm]

end MitosGate.CheatsAggregate
