module

public import MitosGate.DecideList
public import MitosGate.ShardAggregate
public import MitosGate.SuitesRecord
import all Init.Data.Repr

@[expose] public section

namespace MitosGate.SuitesVerify

open MitosGate.DecideList MitosGate.IndexMod MitosGate.ShardAggregate MitosGate.SuitesRecord

inductive ShardSlot where
  | absent
  | notRegularDir
  | hasNonRegularEntry
  | missingRecord
  | badRecord (err : RecordParseError)
  | present (dirName : String) (record : ShardRecord) (regularFiles : List String)
  deriving DecidableEq, Repr

inductive SuiteSlotFault where
  | absent
  | notRegularDir
  | nonRegularEntry
  | wrongDirName (expected got : String)
  | missingRecord
  | badRecord (err : RecordParseError)
  | badVersion (got : Nat)
  | identityMismatch (got : CheckoutIdentity)
  | shardCoordsMismatch
  | rowCountMismatch (expected got : Nat)
  | rowMismatch (pos : Nat)
  | nonZeroExit (path : String) (code : Nat)
  | evidenceSetMismatch
  deriving DecidableEq, Repr

structure VerifyInput where
  dirPrefix : String
  jobs : List JobStatus
  expectedId : CheckoutIdentity
  count : Nat
  parentEntries : List String
  inventory : List SuiteEntry
  shards : List ShardSlot
  deriving DecidableEq, Repr

inductive VerifyVerdict where
  | accept (verifiedSuites : Nat) (shardCount : Nat)
  | rejectParentLayout
  | reject (why : AggregateReject SuiteSlotFault)
  deriving DecidableEq, Repr

/-- Where `suites verify` finds the suites of a prefix, relative to the checkout root: the
directory, the suffix of a suite's file name there, and whether the suites are shell scripts. A
script is an executable file (Git mode 100755) beside other entries that are not suites. A Lean
suite of `lake test` is a source file (Git mode 100644) in a directory that holds nothing else. -/
structure InventorySpec where
  dir : String
  suffix : String
  script : Bool
  deriving DecidableEq, Repr

def gateScripts : InventorySpec := ⟨"gate", "-test.sh", true⟩

def leanSuites : InventorySpec := ⟨"gate-test/MitosGateTest/Suite", ".lean", false⟩

def benchSuites : InventorySpec := ⟨"tools/BenchTest/Suite", ".lean", false⟩

def prSuites : InventorySpec := ⟨"tools/PRTest/Suite", ".lean", false⟩

def runSuites : InventorySpec := ⟨"run/RunTest/Suite", ".lean", false⟩

/-- The ordered suite roots of each prefix that `prove` verifies. Any other prefix has none, so
`suites verify` refuses it before it reads a record. -/
def inventoryFor (dirPrefix : String) : Option (List InventorySpec) :=
  if dirPrefix = "gate-tests" then some [gateScripts]
  else if dirPrefix = "lean-tests" then some [leanSuites, benchSuites, prSuites]
  else if dirPrefix = "run-tests" then some [runSuites]
  else none

theorem inventoryFor_eq_some_iff (dirPrefix : String) (spec : List InventorySpec) :
    inventoryFor dirPrefix = some spec ↔
      (dirPrefix = "gate-tests" ∧ spec = [gateScripts]) ∨
        (dirPrefix = "lean-tests" ∧ spec = [leanSuites, benchSuites, prSuites]) ∨
          (dirPrefix = "run-tests" ∧ spec = [runSuites]) := by
  unfold inventoryFor
  by_cases h1 : dirPrefix = "gate-tests"
  · subst h1
    simp only [↓reduceIte, Option.some.injEq, true_and]
    constructor
    · exact fun h => .inl h.symm
    · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
      · exact h.symm
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  · by_cases h2 : dirPrefix = "lean-tests"
    · subst h2
      simp only [h1, ↓reduceIte, Option.some.injEq, false_and, true_and, false_or]
      constructor
      · exact fun h => .inl h.symm
      · rintro (h | ⟨h, _⟩)
        · exact h.symm
        · exact absurd h (by decide)
    · by_cases h3 : dirPrefix = "run-tests"
      · subst h3
        simp only [h1, h2, ↓reduceIte, Option.some.injEq, false_and, true_and, false_or]
        exact ⟨fun h => h.symm, fun h => h.symm⟩
      · simp [h1, h2, h3]

def expectedDirName (dirPrefix : String) (k : Nat) : String :=
  dirPrefix ++ "-" ++ Nat.repr k

def expectedEvidenceFiles (rowCount : Nat) : List String :=
  "record.tsv" :: (List.range rowCount).map logFileName

def rowsMatch : List RecordedRow → List SuiteEntry → Nat → Option SuiteSlotFault
  | [], [], _ => none
  | r :: rs, e :: es, pos =>
    if r.path != e.path || r.digest != e.digest || r.logFile != logFileName pos then
      some (.rowMismatch pos)
    else if r.exitCode != 0 then
      some (.nonZeroExit r.path r.exitCode)
    else
      rowsMatch rs es (pos + 1)
  | rows, expected, _ => some (.rowCountMismatch expected.length rows.length)

def checkSlot (dirPrefix : String) (expectedId : CheckoutIdentity)
    (expected : List SuiteEntry) (k count : Nat) (slot : ShardSlot) :
    Except SuiteSlotFault (List String) :=
  match slot with
  | .absent => .error .absent
  | .notRegularDir => .error .notRegularDir
  | .hasNonRegularEntry => .error .nonRegularEntry
  | .missingRecord => .error .missingRecord
  | .badRecord err => .error (.badRecord err)
  | .present dirName rec files =>
    let wantDir := expectedDirName dirPrefix k
    if dirName != wantDir then
      .error (.wrongDirName wantDir dirName)
    else if rec.version != recordVersion then
      .error (.badVersion rec.version)
    else if rec.identity != expectedId then
      .error (.identityMismatch rec.identity)
    else if rec.shard.modulus != count || rec.shard.residue != k then
      .error .shardCoordsMismatch
    else if rec.rows.length != expected.length then
      .error (.rowCountMismatch expected.length rec.rows.length)
    else
      match rowsMatch rec.rows expected 0 with
      | some fault => .error fault
      | none =>
        if !sameNames files (expectedEvidenceFiles rec.rows.length) then
          .error .evidenceSetMismatch
        else
          .ok (rec.rows.map (·.path))

def verdict (i : VerifyInput) : VerifyVerdict :=
  if i.count == 0 || i.shards.length != i.count then
    .reject .badCount
  else if i.parentEntries.length != i.count then
    .rejectParentLayout
  else if !sameNames i.parentEntries ((List.range i.count).map (expectedDirName i.dirPrefix)) then
    .rejectParentLayout
  else
    match ShardAggregate.verify
      { itemId := (·.path), checkSlot := checkSlot i.dirPrefix i.expectedId }
      { jobs := i.jobs, count := i.count, inventory := i.inventory, shards := i.shards } with
    | .accept covered => .accept covered.length i.count
    | .reject why => .reject why

def renderParseError : RecordParseError → String
  | .missingHeader => "missing or unterminated record header"
  | .badVersion got => s!"unsupported record version: {got}"
  | .badRunId got => s!"invalid run id: {got}"
  | .badCommit got => s!"invalid commit hash: {got}"
  | .badTree got => s!"invalid tree hash: {got}"
  | .badShard got => s!"invalid shard coordinate: {got}"
  | .badRow lineNo => s!"malformed record row at line {lineNo}"

def SuiteSlotFault.render : SuiteSlotFault → String
  | .absent => "missing shard directory"
  | .notRegularDir => "not a regular shard directory"
  | .nonRegularEntry => "shard directory contains a non-regular entry"
  | .wrongDirName expected got => s!"expected shard directory {expected}, got {got}"
  | .missingRecord => "missing or non-regular record.tsv"
  | .badRecord err => s!"invalid record.tsv: {renderParseError err}"
  | .badVersion got => s!"unsupported record version {got}"
  | .identityMismatch _ => "record has a different run/checkout identity"
  | .shardCoordsMismatch => "record shard coordinates do not match slot"
  | .rowCountMismatch expected got => s!"expected {expected} suite rows, got {got}"
  | .rowMismatch pos => s!"suite row {pos} does not match expected path, digest, or log file"
  | .nonZeroExit path code => s!"suite {path} exited {code}"
  | .evidenceSetMismatch => "extra or incomplete shard evidence files"

def AggregateReject.render : AggregateReject SuiteSlotFault → String
  | .failedJob name got => s!"job {name} result is {got.render}, not success"
  | .badCount => "expected positive shard count matching directory count"
  | .emptyInventory => "the suite inventory is empty"
  | .duplicateInventoryId id => s!"duplicate suite id in inventory: {id}"
  | .emptyShard k => s!"shard {k} would be empty"
  | .slotFault k fault => s!"shard {k}: {fault.render}"
  | .duplicateRecorded id => s!"suite recorded in more than one shard: {id}"
  | .incompleteCoverage => "suite union is incomplete or does not match inventory"

def VerifyVerdict.render (dirPrefix : String) : VerifyVerdict → String
  | .accept n c => s!"{dirPrefix}: verified {n} suites across {c} shards"
  | .rejectParentLayout => "missing or extra shard directory in parent"
  | .reject why => s!"{dirPrefix}: {AggregateReject.render why}"

theorem rowsMatch_none_iff (rows : List RecordedRow) (expected : List SuiteEntry) (pos : Nat) :
    rowsMatch rows expected pos = none ↔
      ∃ hlen : rows.length = expected.length,
        ∀ j, (hj : j < expected.length) →
          let r := rows[j]'(hlen ▸ hj)
          let e := expected[j]
          r.path = e.path ∧ r.digest = e.digest ∧ r.exitCode = 0 ∧ r.logFile = logFileName (pos + j) := by
  induction rows generalizing expected pos with
  | nil =>
    cases expected with
    | nil => simp [rowsMatch]
    | cons e es => simp [rowsMatch]
  | cons r rs ih =>
    cases expected with
    | nil => simp [rowsMatch]
    | cons e es =>
      constructor
      · intro h
        unfold rowsMatch at h
        cases hcond : (r.path != e.path || r.digest != e.digest || r.logFile != logFileName pos) with
        | true => simp [hcond] at h
        | false =>
          simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
          cases hexit : (r.exitCode != 0) with
          | true => simp [hexit] at h
          | false =>
            simp only [hexit, Bool.false_eq_true, ↓reduceIte] at h
            have hcond' : r.path = e.path ∧ r.digest = e.digest ∧ r.logFile = logFileName pos := by
              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcond
              exact ⟨hcond.1.1, hcond.1.2, hcond.2⟩
            have hexit' : r.exitCode = 0 := by simpa [bne_eq_false_iff_eq] using hexit
            rcases (ih es (pos + 1)).1 h with ⟨hlen, hall⟩
            refine ⟨by simp [hlen], fun j hj => ?_⟩
            cases j with
            | zero =>
              simpa [Nat.add_zero] using ⟨hcond'.1, hcond'.2.1, hexit', hcond'.2.2⟩
            | succ j =>
              have hj' : j < es.length := Nat.lt_of_succ_lt_succ hj
              have hstep := hall j hj'
              have hadd : pos + (j + 1) = pos + 1 + j := by omega
              simpa [hadd] using hstep
      · rintro ⟨hlen, hall⟩
        have hlen' : rs.length = es.length := by simpa using hlen
        have h0 := hall 0 (Nat.succ_pos es.length)
        simp only [List.getElem_cons_zero, Nat.add_zero] at h0
        have hrest : rowsMatch rs es (pos + 1) = none := by
          apply (ih es (pos + 1)).2
          refine ⟨hlen', fun j hj => ?_⟩
          have hstep := hall (j + 1) (Nat.succ_lt_succ hj)
          have hadd : pos + 1 + j = pos + (j + 1) := by omega
          simpa [hadd] using hstep
        simp [rowsMatch, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, hrest]

theorem rowsMatch_map_path {rows : List RecordedRow} {expected : List SuiteEntry} {pos : Nat}
    (h : rowsMatch rows expected pos = none) :
    rows.map (·.path) = expected.map (·.path) := by
  induction rows generalizing expected pos with
  | nil =>
    cases expected with
    | nil => rfl
    | cons _ _ => simp [rowsMatch] at h
  | cons r rs ih =>
    cases expected with
    | nil => simp [rowsMatch] at h
    | cons e es =>
      rcases (rowsMatch_none_iff (r :: rs) (e :: es) pos).1 h with ⟨hlen, hall⟩
      have h0 := hall 0 (Nat.succ_pos es.length)
      simp only [List.getElem_cons_zero] at h0
      have hrest : rowsMatch rs es (pos + 1) = none := by
        apply (rowsMatch_none_iff rs es (pos + 1)).2
        refine ⟨by simpa using hlen, fun j hj => ?_⟩
        have hstep := hall (j + 1) (Nat.succ_lt_succ hj)
        have hadd : pos + 1 + j = pos + (j + 1) := by omega
        simpa [hadd] using hstep
      simp [h0.1, ih hrest]

theorem checkSlot_ok_iff (dirPrefix : String) (expectedId : CheckoutIdentity)
    (expected : List SuiteEntry) (k count : Nat) (slot : ShardSlot) (ids : List String) :
    checkSlot dirPrefix expectedId expected k count slot = .ok ids ↔
      ∃ rec files,
        slot = .present (expectedDirName dirPrefix k) rec files ∧
        rec.version = recordVersion ∧
        rec.identity = expectedId ∧
        rec.shard.modulus = count ∧ rec.shard.residue = k ∧
        rowsMatch rec.rows expected 0 = none ∧
        sameNames files (expectedEvidenceFiles rec.rows.length) = true ∧
        ids = expected.map (·.path) := by
  cases slot with
  | absent => simp [checkSlot]
  | notRegularDir => simp [checkSlot]
  | hasNonRegularEntry => simp [checkSlot]
  | missingRecord => simp [checkSlot]
  | badRecord err => simp [checkSlot]
  | present dirName rec files =>
    constructor
    · intro h
      unfold checkSlot at h
      cases hdir : (dirName != expectedDirName dirPrefix k) with
      | true => simp [hdir] at h
      | false =>
        simp only [hdir, Bool.false_eq_true, ↓reduceIte] at h
        have hdir' : dirName = expectedDirName dirPrefix k := by simpa [bne_eq_false_iff_eq] using hdir
        cases hver : (rec.version != recordVersion) with
        | true => simp [hver] at h
        | false =>
          simp only [hver, Bool.false_eq_true, ↓reduceIte] at h
          have hver' : rec.version = recordVersion := by simpa [bne_eq_false_iff_eq] using hver
          cases hid : (rec.identity != expectedId) with
          | true => simp [hid] at h
          | false =>
            simp only [hid, Bool.false_eq_true, ↓reduceIte] at h
            have hid' : rec.identity = expectedId := by simpa [bne_eq_false_iff_eq] using hid
            cases hsh : (rec.shard.modulus != count || rec.shard.residue != k) with
            | true => simp [hsh] at h
            | false =>
              simp only [hsh, Bool.false_eq_true, ↓reduceIte] at h
              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hsh
              cases hlen : (rec.rows.length != expected.length) with
              | true => simp [hlen] at h
              | false =>
                simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
                cases hrm : rowsMatch rec.rows expected 0 with
                | some fault => simp [hrm] at h
                | none =>
                  simp only [hrm] at h
                  cases hev : sameNames files (expectedEvidenceFiles rec.rows.length) with
                  | false => simp [hev] at h
                  | true =>
                    simp only [hev, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                    injection h with hids
                    exact ⟨rec, files, by simp [hdir'], hver', hid', hsh.1, hsh.2, hrm, hev,
                      hids.symm.trans (rowsMatch_map_path hrm)⟩
    · rintro ⟨rec', files', hslot, hver, hid, hmod, hres, hrm, hev, rfl⟩
      injection hslot with hdir hrec hfiles
      subst hdir
      subst hrec
      subst hfiles
      have hlen : rec.rows.length = expected.length := ((rowsMatch_none_iff _ _ _).1 hrm).1
      rw [hlen] at hev
      simp [checkSlot, hver, hid, hmod, hres, hlen, hrm, hev, rowsMatch_map_path hrm]

private theorem flatten_map_eq_flatMap {α β : Type} (l : List α) (f : α → List β) :
    (l.map f).flatten = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem verdict_eq_accept_length {i : VerifyInput} {n c : Nat}
    (h : verdict i = .accept n c) :
    n = i.inventory.length ∧ c = i.count := by
  unfold verdict at h
  cases hcnt : (i.count == 0 || i.shards.length != i.count) with
  | true => simp [hcnt] at h
  | false =>
    simp only [hcnt, Bool.false_eq_true, ↓reduceIte] at h
    cases hplen : (i.parentEntries.length != i.count) with
    | true => simp [hplen] at h
    | false =>
      simp only [hplen, Bool.false_eq_true, ↓reduceIte] at h
      cases hpar : sameNames i.parentEntries ((List.range i.count).map (expectedDirName i.dirPrefix)) with
      | false => simp [hpar] at h
      | true =>
        simp only [hpar, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hv : ShardAggregate.verify
            { itemId := (·.path), checkSlot := checkSlot i.dirPrefix i.expectedId }
            { jobs := i.jobs, count := i.count, inventory := i.inventory, shards := i.shards } with
        | reject why => simp [hv] at h
        | accept covered =>
          simp only [hv] at h
          injection h with hn hc
          rcases (ShardAggregate.verify_eq_accept_iff _ _ covered).1 hv with
            ⟨_, _, _, _, _, _, rec, _, _, _, hsame, hcov⟩
          have hsame' := (sameNames_iff rec.flatten (i.inventory.map (·.path))).1 hsame
          have hperm := (List.perm_ext_iff_of_nodup hsame'.1 hsame'.2.1).2 hsame'.2.2
          have hlen : covered.length = i.inventory.length := by
            rw [hcov, hperm.length_eq, List.length_map]
          exact ⟨hn.symm.trans hlen, hc.symm⟩

theorem verifyAccepts (i : VerifyInput) :
    verdict i = .accept i.inventory.length i.count ↔
      sameNames i.parentEntries ((List.range i.count).map (expectedDirName i.dirPrefix)) = true ∧
      (∀ j ∈ i.jobs, j.conclusion = .success) ∧
      0 < i.count ∧ i.shards.length = i.count ∧
      i.inventory ≠ [] ∧ (i.inventory.map (·.path)).Nodup ∧
      (∀ k, k < i.count → byMod i.inventory i.count k ≠ []) ∧
      (∀ k, k < i.count →
        ∃ rec files,
          i.shards[k]? = some (.present (expectedDirName i.dirPrefix k) rec files) ∧
          rec.version = recordVersion ∧
          rec.identity = i.expectedId ∧
          rec.shard.modulus = i.count ∧ rec.shard.residue = k ∧
          rowsMatch rec.rows (byMod i.inventory i.count k) 0 = none ∧
          sameNames files (expectedEvidenceFiles rec.rows.length) = true) := by
  let policy : ShardPolicy SuiteEntry ShardSlot SuiteSlotFault :=
    { itemId := (·.path), checkSlot := checkSlot i.dirPrefix i.expectedId }
  let aggIn : AggregateInput SuiteEntry ShardSlot :=
    { jobs := i.jobs, count := i.count, inventory := i.inventory, shards := i.shards }
  constructor
  · intro h
    unfold verdict at h
    cases hcnt : (i.count == 0 || i.shards.length != i.count) with
    | true => simp [hcnt] at h
    | false =>
      simp only [hcnt, Bool.false_eq_true, ↓reduceIte] at h
      cases hplen : (i.parentEntries.length != i.count) with
      | true => simp [hplen] at h
      | false =>
        simp only [hplen, Bool.false_eq_true, ↓reduceIte] at h
        cases hpar : sameNames i.parentEntries ((List.range i.count).map (expectedDirName i.dirPrefix)) with
        | false => simp [hpar] at h
        | true =>
          simp only [hpar, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hv : ShardAggregate.verify policy aggIn with
          | reject why => simp [policy, aggIn, hv] at h
          | accept covered =>
            rcases (ShardAggregate.verify_eq_accept_iff policy aggIn covered).1 hv with
              ⟨hjobs, hpos, hslen, hinv, hnd, hemp, recByShard, hlen, hslots, _, _, _⟩
            refine ⟨rfl, hjobs, hpos, hslen, hinv, hnd, hemp, fun k hk => ?_⟩
            rcases hslots k hk with ⟨slot, hs, hchk⟩
            rcases (checkSlot_ok_iff _ _ _ _ _ _ _).1 hchk with
              ⟨rec, files, rfl, hver, hid, hmod, hres, hrm, hev, _⟩
            exact ⟨rec, files, hs, hver, hid, hmod, hres, hrm, hev⟩
  · rintro ⟨hpar, hjobs, hpos, hslen, hinv, hnd, hemp, hslots⟩
    let recByShard : List (List String) :=
      (List.range i.count).map fun k => (byMod i.inventory i.count k).map (·.path)
    have hrecLen : recByShard.length = i.count := by simp [recByShard]
    have hflat : recByShard.flatten = (List.range i.count).flatMap (byMod (i.inventory.map (·.path)) i.count) := by
      simp only [recByShard, flatten_map_eq_flatMap]
      apply IndexMod.flatMap_range_congr
      intro k _
      exact (IndexMod.byMod_map (·.path) i.inventory i.count k).symm
    have hperm : recByShard.flatten.Perm (i.inventory.map (·.path)) := by
      rw [hflat]
      exact IndexMod.byMod_join_perm (i.inventory.map (·.path)) hpos
    have hflatNd : recByShard.flatten.Nodup := hperm.nodup_iff.2 hnd
    have hflatDup : firstDup recByShard.flatten = none := (firstDup_none_iff_nodup _).2 hflatNd
    have hflatSame : sameNames recByShard.flatten (i.inventory.map (·.path)) = true :=
      (sameNames_iff _ _).2 ⟨hflatNd, hnd, fun x => hperm.mem_iff⟩
    have hflatLen : recByShard.flatten.length = i.inventory.length := by
      rw [hperm.length_eq, List.length_map]
    have hv : ShardAggregate.verify policy aggIn = .accept recByShard.flatten := by
      apply (ShardAggregate.verify_eq_accept_iff policy aggIn recByShard.flatten).2
      refine ⟨hjobs, hpos, hslen, hinv, hnd, hemp, recByShard, hrecLen, ?_, hflatDup, hflatSame, rfl⟩
      intro k hk
      rcases hslots k hk with ⟨rec, files, hs, hver, hid, hmod, hres, hrm, hev⟩
      refine ⟨.present (expectedDirName i.dirPrefix k) rec files, hs, ?_⟩
      have hget : recByShard[k]'(hrecLen ▸ hk) = (byMod i.inventory i.count k).map (·.path) := by
        simp [recByShard]
      rw [hget]
      exact (checkSlot_ok_iff _ _ _ _ _ _ _).2 ⟨rec, files, rfl, hver, hid, hmod, hres, hrm, hev, rfl⟩
    have hpar' := (sameNames_iff i.parentEntries ((List.range i.count).map (expectedDirName i.dirPrefix))).1 hpar
    have hparPerm := (List.perm_ext_iff_of_nodup hpar'.1 hpar'.2.1).2 hpar'.2.2
    have hparLen : i.parentEntries.length = i.count := by
      simpa [List.length_map, List.length_range] using hparPerm.length_eq
    have hcntNe : i.count ≠ 0 := Nat.ne_of_gt hpos
    show (if i.count == 0 || i.shards.length != i.count then
      VerifyVerdict.reject .badCount
      else if i.parentEntries.length != i.count then
      VerifyVerdict.rejectParentLayout
      else if !sameNames i.parentEntries ((List.range i.count).map (expectedDirName i.dirPrefix)) then
      VerifyVerdict.rejectParentLayout
      else match ShardAggregate.verify policy aggIn with
      | .accept covered => .accept covered.length i.count
      | .reject why => .reject why) = .accept i.inventory.length i.count
    simp [hcntNe, hslen, hparLen, hpar, hv, hflatLen]

theorem verifyAccepts_covers_all_zero_exit {i : VerifyInput} {n c : Nat}
    (h : verdict i = .accept n c) (spec : SuiteEntry) (hmem : spec ∈ i.inventory) :
    ∃ (k : Nat) (rec : ShardRecord) (files : List String) (pos : Nat) (row : RecordedRow),
      k < i.count ∧
      i.shards[k]? = some (.present (expectedDirName i.dirPrefix k) rec files) ∧
      rec.rows[pos]? = some row ∧
      row.path = spec.path ∧ row.digest = spec.digest ∧ row.exitCode = 0 ∧
      row.logFile ∈ files := by
  rcases verdict_eq_accept_length h with ⟨rfl, rfl⟩
  rcases (verifyAccepts i).1 h with ⟨_, _, hpos, _, _, _, _, hslots⟩
  rcases List.mem_iff_getElem.1 hmem with ⟨idx, hidx, rfl⟩
  let k := idx % i.count
  have hk : k < i.count := Nat.mod_lt idx hpos
  have hmodMem : i.inventory[idx] ∈ byMod i.inventory i.count k := get_mem_byMod hidx
  rcases List.mem_iff_getElem.1 hmodMem with ⟨pos, hposLt, hposEq⟩
  rcases hslots k hk with ⟨rec, files, hs, _, _, _, _, hrm, hev⟩
  rcases (rowsMatch_none_iff rec.rows (byMod i.inventory i.count k) 0).1 hrm with ⟨hlen, hall⟩
  have hrowLt : pos < rec.rows.length := hlen ▸ hposLt
  let row := rec.rows[pos]'hrowLt
  have hmatch := hall pos hposLt
  simp only [Nat.zero_add] at hmatch
  have hrowGet : rec.rows[pos]? = some row := List.getElem?_eq_some_iff.2 ⟨hrowLt, rfl⟩
  have hlogInExp : logFileName pos ∈ expectedEvidenceFiles rec.rows.length := by
    unfold expectedEvidenceFiles
    apply List.mem_cons_of_mem
    exact List.mem_map.2 ⟨pos, List.mem_range.2 hrowLt, rfl⟩
  have hlogInFiles : row.logFile ∈ files := by
    rw [hmatch.2.2.2]
    exact ((sameNames_iff _ _).1 hev).2.2 (logFileName pos) |>.2 hlogInExp
  refine ⟨k, rec, files, pos, row, hk, hs, hrowGet, ?_, ?_, hmatch.2.2.1, hlogInFiles⟩
  · simpa [hposEq] using hmatch.1
  · simpa [hposEq] using hmatch.2.1

namespace Fixture

set_option maxRecDepth 8192

def hex40a : String := "0123456789abcdef0123456789abcdef01234567"
def hex40b : String := "fedcba9876543210fedcba9876543210fedcba98"
def hex40c : String := "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
def hex64a : String := "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
def hex64b : String := "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210"
def hex64c : String := "1111111111111111111111111111111111111111111111111111111111111111"

def sampleId : CheckoutIdentity :=
  ⟨⟨"12345", by decide⟩, ⟨hex40a, by decide⟩, ⟨hex40b, by decide⟩⟩

def otherId : CheckoutIdentity :=
  ⟨⟨"99999", by decide⟩, ⟨hex40c, by decide⟩, ⟨hex40b, by decide⟩⟩

def s0 : SuiteEntry := ⟨"gate/00-test.sh", ⟨hex64a, by decide⟩, by decide⟩
def s1 : SuiteEntry := ⟨"gate/01 space-test.sh", ⟨hex64b, by decide⟩, by decide⟩
def s2 : SuiteEntry := ⟨"gate/02-test.sh", ⟨hex64c, by decide⟩, by decide⟩
def s3 : SuiteEntry := ⟨"gate/03-test.sh", ⟨hex64a, by decide⟩, by decide⟩

def rowOf (s : SuiteEntry) (pos : Nat) (hlog : isSafeField (logFileName pos) = true := by decide)
    (code : Nat := 0) : RecordedRow :=
  ⟨s.path, s.digest, code, logFileName pos, s.safe, hlog⟩

def rec0 : ShardRecord :=
  ⟨recordVersion, sampleId, ⟨3, 0, by decide, by decide⟩, [rowOf s0 0, rowOf s3 1]⟩

def rec1 : ShardRecord :=
  ⟨recordVersion, sampleId, ⟨3, 1, by decide, by decide⟩, [rowOf s1 0]⟩

def rec2 : ShardRecord :=
  ⟨recordVersion, sampleId, ⟨3, 2, by decide, by decide⟩, [rowOf s2 0]⟩

def goodInput : VerifyInput where
  dirPrefix := "gate-tests"
  jobs := [⟨"checks-eval", .success⟩, ⟨"gate-tests", .success⟩]
  expectedId := sampleId
  count := 3
  parentEntries := ["gate-tests-0", "gate-tests-1", "gate-tests-2"]
  inventory := [s0, s1, s2, s3]
  shards := [
    .present "gate-tests-0" rec0 ["record.tsv", "000.log", "001.log"],
    .present "gate-tests-1" rec1 ["record.tsv", "000.log"],
    .present "gate-tests-2" rec2 ["record.tsv", "000.log"]
  ]

def setSlot (i : VerifyInput) (k : Nat) (slot : ShardSlot) : VerifyInput :=
  { i with shards := i.shards.zipIdx.map fun p => if p.2 == k then slot else p.1 }

theorem acceptComplete :
    verdict goodInput = .accept 4 3 := by
  decide

theorem rejectParentExtra :
    verdict { goodInput with parentEntries := ["gate-tests-0", "gate-tests-1", "gate-tests-2", "gate-tests-3"] } =
      .rejectParentLayout := by
  decide

theorem rejectFailedJob :
    verdict { goodInput with jobs := [⟨"checks-eval", .other "unset"⟩, ⟨"gate-tests", .success⟩] } =
      .reject (.failedJob "checks-eval" (.other "unset")) := by
  decide

theorem rejectBadCount :
    verdict { goodInput with count := 0, parentEntries := [], shards := [] } =
      .reject .badCount := by
  decide

theorem rejectEmptyInventory :
    verdict { goodInput with inventory := [] } =
      .reject .emptyInventory := by
  decide

theorem rejectDuplicateInventory :
    verdict { goodInput with inventory := [s0, s0, s2] } =
      .reject (.duplicateInventoryId "gate/00-test.sh") := by
  decide

theorem rejectEmptyShard :
    verdict { goodInput with inventory := [s0, s1] } =
      .reject (.emptyShard 2) := by
  decide

theorem rejectSlotAbsent :
    verdict (setSlot goodInput 1 .absent) =
      .reject (.slotFault 1 .absent) := by
  decide

theorem rejectSlotNotRegularDir :
    verdict (setSlot goodInput 1 .notRegularDir) =
      .reject (.slotFault 1 .notRegularDir) := by
  decide

theorem rejectSlotNonRegularEntry :
    verdict (setSlot goodInput 1 .hasNonRegularEntry) =
      .reject (.slotFault 1 .nonRegularEntry) := by
  decide

theorem rejectSlotMissingRecord :
    verdict (setSlot goodInput 1 .missingRecord) =
      .reject (.slotFault 1 .missingRecord) := by
  decide

theorem rejectSlotBadRecord :
    verdict (setSlot goodInput 1 (.badRecord .missingHeader)) =
      .reject (.slotFault 1 (.badRecord .missingHeader)) := by
  decide

theorem rejectWrongDirName :
    verdict (setSlot goodInput 1 (.present "gate-tests-9" rec1 ["record.tsv", "000.log"])) =
      .reject (.slotFault 1 (.wrongDirName "gate-tests-1" "gate-tests-9")) := by
  decide

theorem rejectBadVersion :
    verdict (setSlot goodInput 1 (.present "gate-tests-1" { rec1 with version := 2 } ["record.tsv", "000.log"])) =
      .reject (.slotFault 1 (.badVersion 2)) := by
  decide

theorem rejectIdentityMismatch :
    verdict (setSlot goodInput 1 (.present "gate-tests-1" { rec1 with identity := otherId } ["record.tsv", "000.log"])) =
      .reject (.slotFault 1 (.identityMismatch otherId)) := by
  decide

theorem rejectShardCoordsMismatch :
    verdict (setSlot goodInput 1 (.present "gate-tests-1" { rec1 with shard := ⟨3, 2, by decide, by decide⟩ } ["record.tsv", "000.log"])) =
      .reject (.slotFault 1 .shardCoordsMismatch) := by
  decide

theorem rejectRowCountMismatch :
    verdict (setSlot goodInput 0 (.present "gate-tests-0" { rec0 with rows := [rowOf s0 0] } ["record.tsv", "000.log"])) =
      .reject (.slotFault 0 (.rowCountMismatch 2 1)) := by
  decide

theorem rejectReorderedRows :
    verdict (setSlot goodInput 0 (.present "gate-tests-0" { rec0 with rows := [rowOf s3 0, rowOf s0 1] } ["record.tsv", "000.log", "001.log"])) =
      .reject (.slotFault 0 (.rowMismatch 0)) := by
  decide

theorem rejectTamperedDigest :
    verdict (setSlot goodInput 1 (.present "gate-tests-1"
      { rec1 with rows := [⟨s1.path, ⟨hex64a, by decide⟩, 0, "000.log", s1.safe, by decide⟩] }
      ["record.tsv", "000.log"])) =
      .reject (.slotFault 1 (.rowMismatch 0)) := by
  decide

theorem rejectLogTraversal :
    verdict (setSlot goodInput 1 (.present "gate-tests-1"
      { rec1 with rows := [⟨s1.path, s1.digest, 0, "../outside", s1.safe, by decide⟩] }
      ["record.tsv", "000.log"])) =
      .reject (.slotFault 1 (.rowMismatch 0)) := by
  decide

theorem rejectNonZeroExit :
    verdict (setSlot goodInput 1 (.present "gate-tests-1"
      { rec1 with rows := [rowOf s1 0 (code := 1)] }
      ["record.tsv", "000.log"])) =
      .reject (.slotFault 1 (.nonZeroExit "gate/01 space-test.sh" 1)) := by
  decide

theorem rejectEvidenceExtraFile :
    verdict (setSlot goodInput 1 (.present "gate-tests-1" rec1 ["record.tsv", "000.log", "extra"])) =
      .reject (.slotFault 1 .evidenceSetMismatch) := by
  decide

theorem rejectEvidenceMissingLog :
    verdict (setSlot goodInput 1 (.present "gate-tests-1" rec1 ["record.tsv"])) =
      .reject (.slotFault 1 .evidenceSetMismatch) := by
  decide

theorem rejectLargeCountMismatch :
    verdict { goodInput with count := 50000 } =
      .reject .badCount := by
  decide

end Fixture

end MitosGate.SuitesVerify
