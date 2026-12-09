module

public import MitosGate.CheatsPlan
public import MitosGate.CheatsShard
public import MitosGate.CheatsSlot
public import MitosGate.DecideList
public import MitosGate.IndexMod
public import MitosGate.ShardAggregate

@[expose] public section

namespace MitosGate.CheatsAggregate

open MitosGate.CheatsShard
open MitosGate.DecideList
open MitosGate.IndexMod
open MitosGate.ShardAggregate

def recordedUnion (i : AggregateInput) : List String :=
  (List.range i.count).flatMap (recorded i)

def cheatsPolicy : ShardPolicy String ShardSlot CorpusReject where
  itemId := id
  checkSlot := checkSlot

def toAggregateInput (i : AggregateInput) : ShardAggregate.AggregateInput String ShardSlot where
  jobs := [⟨"checks", Conclusion.parse i.checks⟩, ⟨"shards", Conclusion.parse i.shardsJob⟩]
  count := i.count
  inventory := i.directory
  shards := i.shards

def mapReject (i : AggregateInput) : AggregateReject CorpusReject → CorpusReject
  | .failedJob _ _ => jobReject i
  | .badCount => .badCount
  | .emptyInventory => .noCases
  | .duplicateInventoryId name => .duplicate name
  | .emptyShard k => .emptyShard k
  | .slotFault _ fault => fault
  | .duplicateRecorded name => .duplicate name
  | .incompleteCoverage => .notTheDirectory

inductive CorpusVerdict
  | accept (plan : MergePlan)
  | reject (why : CorpusReject)
  deriving DecidableEq, Repr

def verdict (i : AggregateInput) : CorpusVerdict :=
  match ShardAggregate.verify cheatsPolicy (toAggregateInput i) with
  | .accept _ => .accept (plan i)
  | .reject why => .reject (mapReject i why)

private theorem conclusion_parse_eq_success_iff (s : String) :
    Conclusion.parse s = .success ↔ s = "success" := by
  unfold Conclusion.parse
  split
  · simp
  · simp
  · rename_i h1 _
    simp only [reduceCtorEq, false_iff]
    exact h1

private theorem flatten_eq_flatMap_of_get {α : Type} (xs : List (List α)) (n : Nat)
    (hlen : xs.length = n) (f : Nat → List α)
    (hget : ∀ k, (hk : k < n) → xs[k]'(hlen ▸ hk) = f k) :
    xs.flatten = (List.range n).flatMap f := by
  have hmap : xs = (List.range n).map f := by
    apply List.ext_getElem
    · simp [hlen]
    · intro k hk1 hk2
      have hkn : k < n := by simpa [List.length_range] using hk2
      simpa [List.getElem_range] using hget k hkn
  rw [hmap]
  clear hmap hlen hget xs
  induction List.range n with
  | nil => rfl
  | cons a as ih => simp [ih]

def AggregateAccepts : Prop :=
  ∀ i, (∃ plan, verdict i = .accept plan) ↔
    i.checks = "success" ∧ i.shardsJob = "success" ∧
      0 < i.count ∧ i.shards.length = i.count ∧ i.directory ≠ [] ∧
      (∀ k, k < i.count → byMod i.directory i.count k ≠ []) ∧
      (∀ k, k < i.count →
        ∃ f t ct timing table,
          i.shards[k]? = some (.present f) ∧
            f.exitText = some t ∧ exitOk t = true ∧
            f.casesText = some ct ∧ parseCaseList ct = byMod i.directory i.count k ∧
            f.timingText = some timing ∧ f.tableText = some table ∧
            (∀ name ∈ parseCaseList ct,
              timingHas timing name modeFull = true ∧
                timingHas timing name modeComparator = true ∧
                f.regularFiles.contains (logName name modeFull) = true ∧
                f.regularFiles.contains (logName name modeComparator) = true ∧
                tableOk table name = true)) ∧
      firstDup (recordedUnion i) = none ∧
      sameNames (recordedUnion i) i.directory = true

theorem aggregateAccepts : AggregateAccepts := by
  intro i
  have hverdict :
      (∃ plan, verdict i = .accept plan) ↔
        ∃ covered, ShardAggregate.verify cheatsPolicy (toAggregateInput i) = .accept covered := by
    cases h : ShardAggregate.verify cheatsPolicy (toAggregateInput i) <;> simp [verdict, h]
  rw [hverdict, ShardAggregate.verify_accept_iff]
  simp only [cheatsPolicy, toAggregateInput, List.map_id]
  constructor
  · rintro ⟨hjobs, hpos, hslen, hdir, _, hemp, rec, hlen, hslots, hdup, hsame⟩
    have hchecks : i.checks = "success" :=
      (conclusion_parse_eq_success_iff i.checks).1
        (hjobs ⟨"checks", Conclusion.parse i.checks⟩ (by simp))
    have hshards : i.shardsJob = "success" :=
      (conclusion_parse_eq_success_iff i.shardsJob).1
        (hjobs ⟨"shards", Conclusion.parse i.shardsJob⟩ (by simp))
    have hflat : rec.flatten = recordedUnion i := by
      unfold recordedUnion
      apply flatten_eq_flatMap_of_get rec i.count hlen (recorded i)
      intro k hk
      rcases hslots k hk with ⟨slot, hs, hchk⟩
      rcases (checkSlot_ok_iff i.directory i.count k slot _).1 hchk with ⟨hprob, heq⟩
      rcases (slotProblem_none_iff i.directory i.count slot k).1 hprob with
        ⟨f, _, ct, _, _, rfl, _, _, hct, hlist, _, _, _⟩
      simp [recorded, hs, hct, heq, hlist]
    refine ⟨hchecks, hshards, hpos, hslen, hdir, hemp, ?_, ?_, ?_⟩
    · intro k hk
      rcases hslots k hk with ⟨slot, hs, hchk⟩
      rcases (checkSlot_ok_iff i.directory i.count k slot _).1 hchk with ⟨hprob, _⟩
      rcases (slotProblem_none_iff i.directory i.count slot k).1 hprob with
        ⟨f, t, ct, timing, table, rfl, ht, hok, hct, hlist, htiming, htable, hw⟩
      refine ⟨f, t, ct, timing, table, hs, ht, hok, hct, hlist, htiming, htable, ?_⟩
      exact (witness_none_iff k f.regularFiles timing table (parseCaseList ct)).1 hw
    · simpa [hflat] using hdup
    · simpa [hflat] using hsame
  · rintro ⟨hchecks, hshards, hpos, hslen, hdir, hemp, hslots, hdup, hsame⟩
    have hjobs : ∀ j ∈ ([JobStatus.mk "checks" (Conclusion.parse i.checks),
        JobStatus.mk "shards" (Conclusion.parse i.shardsJob)] : List JobStatus),
        j.conclusion = .success := by
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact (conclusion_parse_eq_success_iff i.checks).2 hchecks
      · exact (conclusion_parse_eq_success_iff i.shardsJob).2 hshards
    have hnd : i.directory.Nodup := ((sameNames_iff (recordedUnion i) i.directory).1 hsame).2.1
    let recordedByShard : List (List String) := (List.range i.count).map (recorded i)
    have hlen : recordedByShard.length = i.count := by simp [recordedByShard]
    have hflat : recordedByShard.flatten = recordedUnion i := by
      unfold recordedUnion
      apply flatten_eq_flatMap_of_get recordedByShard i.count hlen (recorded i)
      intro k hk
      simp [recordedByShard]
    refine ⟨hjobs, hpos, hslen, hdir, hnd, hemp, recordedByShard, hlen, ?_, ?_, ?_⟩
    · intro k hk
      rcases hslots k hk with ⟨f, t, ct, timing, table, hs, ht, hok, hct, hlist, htiming, htable, hw⟩
      refine ⟨.present f, hs, ?_⟩
      have hget : recordedByShard[k]'(hlen ▸ hk) = byMod i.directory i.count k := by
        simp [recordedByShard, recorded, hs, hct, hlist]
      rw [hget]
      apply (checkSlot_ok_iff i.directory i.count k (.present f) _).2
      refine ⟨(slotProblem_none_iff i.directory i.count (.present f) k).2 ?_, rfl⟩
      exact ⟨f, t, ct, timing, table, rfl, ht, hok, hct, hlist, htiming, htable,
        (witness_none_iff k f.regularFiles timing table (parseCaseList ct)).2 hw⟩
    · simpa [hflat] using hdup
    · simpa [hflat] using hsame

end MitosGate.CheatsAggregate
