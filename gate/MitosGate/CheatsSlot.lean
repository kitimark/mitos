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
  if !(timingHas timing name modeFull) || !(timingHas timing name modeComparator) then
    some (.timingDrops k name)
  else if !files.contains (logName name modeFull) then
    some (.missingLog k name modeFull)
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

def slotFault (directory : List String) (count : Nat) (f : ShardFiles) (k : Nat) :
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
        if parseCaseList ct == byMod directory count k then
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

def slotProblem (directory : List String) (count : Nat) (slot : ShardSlot) (k : Nat) :
    Option CorpusReject :=
  match slot with
  | .absent => some (.missingShard k)
  | .present f => slotFault directory count f k

theorem slotFault_noExit {directory : List String} {count : Nat} {f : ShardFiles} {k : Nat}
    (he : f.exitText = none) :
    slotFault directory count f k = some (.noExit k) := by
  simp [slotFault, he]

theorem slotFault_badExit {directory : List String} {count : Nat} {f : ShardFiles} {k : Nat} {t : String}
    (he : f.exitText = some t) (hok : exitOk t = false) :
    slotFault directory count f k = some (.badExit k (normalizeExit t)) := by
  simp [slotFault, he, hok]

theorem slotFault_noCaseList {directory : List String} {count : Nat} {f : ShardFiles} {k : Nat}
    {t : String} (he : f.exitText = some t) (hok : exitOk t = true) (hc : f.casesText = none) :
    slotFault directory count f k = some (.noCaseList k) := by
  simp [slotFault, he, hok, hc]

theorem slotFault_wrongCases {directory : List String} {count : Nat} {f : ShardFiles} {k : Nat}
    {t ct : String} (he : f.exitText = some t) (hok : exitOk t = true)
    (hc : f.casesText = some ct) (hlist : (parseCaseList ct == byMod directory count k) = false) :
    slotFault directory count f k = some (.caseList k) := by
  simp [slotFault, he, hok, hc, hlist]

theorem slotFault_noTiming {directory : List String} {count : Nat} {f : ShardFiles} {k : Nat}
    {t ct : String} (he : f.exitText = some t) (hok : exitOk t = true)
    (hc : f.casesText = some ct) (hlist : parseCaseList ct = byMod directory count k)
    (hti : f.timingText = none) :
    slotFault directory count f k = some (.noTiming k) := by
  simp [slotFault, he, hok, hc, hti, hlist]

theorem slotFault_timingHeader {directory : List String} {count : Nat} {f : ShardFiles} {k : Nat}
    {t ct timing : String} (he : f.exitText = some t) (hok : exitOk t = true)
    (hc : f.casesText = some ct) (hlist : parseCaseList ct = byMod directory count k)
    (hti : f.timingText = some timing) (hhd : timingHeaded timing = false) :
    slotFault directory count f k = some (.timingHeader k) := by
  simp [slotFault, he, hok, hc, hti, hhd, hlist]

theorem slotFault_noTable {directory : List String} {count : Nat} {f : ShardFiles} {k : Nat}
    {t ct timing : String} (he : f.exitText = some t) (hok : exitOk t = true)
    (hc : f.casesText = some ct) (hlist : parseCaseList ct = byMod directory count k)
    (hti : f.timingText = some timing) (hhd : timingHeaded timing = true)
    (hta : f.tableText = none) :
    slotFault directory count f k = some (.noTable k) := by
  simp [slotFault, he, hok, hc, hti, hhd, hta, hlist]

theorem slotFault_witness {directory : List String} {count : Nat} {f : ShardFiles} {k : Nat}
    {t ct timing table : String} (he : f.exitText = some t) (hok : exitOk t = true)
    (hc : f.casesText = some ct) (hlist : parseCaseList ct = byMod directory count k)
    (hti : f.timingText = some timing) (hhd : timingHeaded timing = true)
    (hta : f.tableText = some table) :
    slotFault directory count f k =
      witnessProblem k f.regularFiles timing table (parseCaseList ct) := by
  simp [slotFault, he, hok, hc, hti, hhd, hta, hlist]

theorem some_ne_none {α : Type} {a : α} {o : Option α} (hs : o = some a) (hn : o = none) :
    False := by
  simp [hs] at hn

theorem slotFault_none_iff (directory : List String) (count : Nat) (f : ShardFiles) (k : Nat) :
    slotFault directory count f k = none ↔
      ∃ t ct timing table,
        f.exitText = some t ∧ exitOk t = true ∧
          f.casesText = some ct ∧ parseCaseList ct = byMod directory count k ∧
          f.timingText = some timing ∧ timingHeaded timing = true ∧ f.tableText = some table ∧
          witnessProblem k f.regularFiles timing table (parseCaseList ct) = none := by
  constructor
  · intro h
    cases he : f.exitText with
    | none => exact absurd h (fun hnone => some_ne_none (slotFault_noExit he) hnone)
    | some t =>
      cases hok : exitOk t with
      | false => exact absurd h (fun hnone => some_ne_none (slotFault_badExit he hok) hnone)
      | true =>
        cases hc : f.casesText with
        | none => exact absurd h (fun hnone => some_ne_none (slotFault_noCaseList he hok hc) hnone)
        | some ct =>
          cases hbeq : (parseCaseList ct == byMod directory count k) with
          | false =>
            exact absurd h (fun hnone => some_ne_none (slotFault_wrongCases he hok hc hbeq) hnone)
          | true =>
            have hlist : parseCaseList ct = byMod directory count k := (beq_iff_eq).mp hbeq
            cases hti : f.timingText with
            | none =>
              exact absurd h (fun hnone =>
                some_ne_none (slotFault_noTiming he hok hc hlist hti) hnone)
            | some timing =>
              cases hhd : timingHeaded timing with
              | false =>
                exact absurd h (fun hnone =>
                  some_ne_none (slotFault_timingHeader he hok hc hlist hti hhd) hnone)
              | true =>
                cases hta : f.tableText with
                | none =>
                  exact absurd h (fun hnone =>
                    some_ne_none (slotFault_noTable he hok hc hlist hti hhd hta) hnone)
                | some table =>
                  refine ⟨t, ct, timing, table, rfl, hok, rfl, hlist, rfl, hhd, rfl, ?_⟩
                  simpa [slotFault_witness he hok hc hlist hti hhd hta] using h
  · intro hex
    rcases hex with ⟨t, ct, timing, table, he, hok, hc, hlist, hti, hhd, hta, hw⟩
    simpa [slotFault_witness he hok hc hlist hti hhd hta] using hw

theorem witnessFault_none_iff (k : Nat) (files : List String) (timing table name : String) :
    witnessFault k files timing table name = none ↔
      timingHas timing name modeFull = true ∧ timingHas timing name modeComparator = true ∧
        files.contains (logName name modeFull) = true ∧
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
        timingHas timing name modeFull = true ∧ timingHas timing name modeComparator = true ∧
          files.contains (logName name modeFull) = true ∧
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

theorem slotProblem_none_iff (directory : List String) (count : Nat) (slot : ShardSlot) (k : Nat) :
    slotProblem directory count slot k = none ↔
      ∃ f t ct timing table,
        slot = .present f ∧
          f.exitText = some t ∧ exitOk t = true ∧
          f.casesText = some ct ∧ parseCaseList ct = byMod directory count k ∧
          f.timingText = some timing ∧ timingHeaded timing = true ∧ f.tableText = some table ∧
          witnessProblem k f.regularFiles timing table (parseCaseList ct) = none := by
  cases slot with
  | absent =>
    simp [slotProblem]
  | present f =>
    simp [slotProblem, slotFault_none_iff]

def checkSlot (expected : List String) (k _count : Nat) (slot : ShardSlot) :
    Except CorpusReject (List String) :=
  match slot with
  | .absent => .error (.missingShard k)
  | .present f =>
    match f.exitText with
    | none => .error (.noExit k)
    | some t =>
      if !exitOk t then
        .error (.badExit k (normalizeExit t))
      else
        match f.casesText with
        | none => .error (.noCaseList k)
        | some ct =>
          if parseCaseList ct == expected then
            match f.timingText with
            | none => .error (.noTiming k)
            | some timing =>
              if !timingHeaded timing then
                .error (.timingHeader k)
              else
                match f.tableText with
                | none => .error (.noTable k)
                | some table =>
                  match witnessProblem k f.regularFiles timing table (parseCaseList ct) with
                  | some r => .error r
                  | none => .ok (parseCaseList ct)
          else
            .error (.caseList k)

theorem checkSlot_ok_iff (directory : List String) (count : Nat) (k : Nat) (slot : ShardSlot)
    (ids : List String) :
    checkSlot (byMod directory count k) k count slot = .ok ids ↔
      slotProblem directory count slot k = none ∧ ids = byMod directory count k := by
  cases slot with
  | absent => simp [checkSlot, slotProblem]
  | present f =>
    constructor
    · intro h
      unfold checkSlot at h
      cases he : f.exitText with
      | none => simp [he] at h
      | some t =>
        simp only [he] at h
        cases hok : exitOk t with
        | false => simp [hok] at h
        | true =>
          simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hc : f.casesText with
          | none => simp [hc] at h
          | some ct =>
            simp only [hc] at h
            cases hbeq : (parseCaseList ct == byMod directory count k) with
            | false => simp [hbeq] at h
            | true =>
              simp only [hbeq, ↓reduceIte] at h
              have hlist : parseCaseList ct = byMod directory count k := beq_iff_eq.1 hbeq
              cases hti : f.timingText with
              | none => simp [hti] at h
              | some timing =>
                simp only [hti] at h
                cases hhd : timingHeaded timing with
                | false => simp [hhd] at h
                | true =>
                  simp only [hhd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  cases hta : f.tableText with
                  | none => simp [hta] at h
                  | some table =>
                    simp only [hta] at h
                    cases hw : witnessProblem k f.regularFiles timing table (parseCaseList ct) with
                    | some r => simp [hw] at h
                    | none =>
                      simp only [hw] at h
                      injection h with hids
                      refine ⟨(slotProblem_none_iff directory count (.present f) k).2 ?_, hids.symm.trans hlist⟩
                      exact ⟨f, t, ct, timing, table, rfl, he, hok, hc, hlist, hti, hhd, hta, hw⟩
    · rintro ⟨hprob, rfl⟩
      rcases (slotFault_none_iff directory count f k).1 hprob with
        ⟨t, ct, timing, table, he, hok, hc, hlist, hti, hhd, hta, hw⟩
      have hbeq : (parseCaseList ct == byMod directory count k) = true := beq_iff_eq.2 hlist
      simp only [checkSlot, he, hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hc, hbeq, hti,
        hhd, hta, hw]
      rw [hlist]

end MitosGate.CheatsAggregate
