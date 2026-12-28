module

public import MitosGate.CheatsPlan
public import MitosGate.CheatsShard
public import MitosGate.CheatsSlot
public import MitosGate.DecideList
public import MitosGate.IndexMod
public import MitosGate.ShardAggregate
import all Init.Data.List.SplitOn.Basic

@[expose] public section

namespace MitosGate.CheatsAggregate

open MitosGate.Base.Text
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
  rw [hmap, List.flatMap_def]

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
            f.timingText = some timing ∧ timingHeaded timing = true ∧ f.tableText = some table ∧
            (∀ name ∈ parseCaseList ct,
              timingHas timing name modeLint = true ∧
                timingHas timing name modeComparator = true ∧
                f.regularFiles.contains (logName name modeLint) = true ∧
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
      rcases (checkSlot_ok_iff (byMod i.directory i.count k) k i.count slot _).1 hchk with
        ⟨hprob, heq⟩
      rcases (slotProblem_none_iff (byMod i.directory i.count k) slot k).1 hprob with
        ⟨f, _, ct, _, _, rfl, _, _, hct, hlist, _, _, _, _⟩
      simp [recorded, hs, hct, heq, hlist]
    refine ⟨hchecks, hshards, hpos, hslen, hdir, hemp, ?_, ?_, ?_⟩
    · intro k hk
      rcases hslots k hk with ⟨slot, hs, hchk⟩
      rcases (checkSlot_ok_iff (byMod i.directory i.count k) k i.count slot _).1 hchk with
        ⟨hprob, _⟩
      rcases (slotProblem_none_iff (byMod i.directory i.count k) slot k).1 hprob with
        ⟨f, t, ct, timing, table, rfl, ht, hok, hct, hlist, htiming, hhead, htable, hw⟩
      refine ⟨f, t, ct, timing, table, hs, ht, hok, hct, hlist, htiming, hhead, htable, ?_⟩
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
      rcases hslots k hk with ⟨f, t, ct, timing, table, hs, ht, hok, hct, hlist, htiming, hhead, htable, hw⟩
      refine ⟨.present f, hs, ?_⟩
      have hget : recordedByShard[k]'(hlen ▸ hk) = byMod i.directory i.count k := by
        simp [recordedByShard, recorded, hs, hct, hlist]
      rw [hget]
      apply (checkSlot_ok_iff (byMod i.directory i.count k) k i.count (.present f) _).2
      refine ⟨(slotProblem_none_iff (byMod i.directory i.count k) (.present f) k).2 ?_, rfl⟩
      exact ⟨f, t, ct, timing, table, rfl, ht, hok, hct, hlist, htiming, hhead, htable,
        (witness_none_iff k f.regularFiles timing table (parseCaseList ct)).2 hw⟩
    · simpa [hflat] using hdup
    · simpa [hflat] using hsame

theorem eq_plan_of_accept {i : AggregateInput} {p : MergePlan} (h : verdict i = .accept p) :
    p = plan i := by
  unfold verdict at h
  split at h
  · exact (CorpusVerdict.accept.inj h).symm
  · cases h

private def logsOf (name : String) : List String :=
  [modeLint, modeComparator].map (logName name)

/-- What an accepted corpus copies: both logs of every case in the directory, each once, under names
that do not collide, and each from a shard that holds that file. -/
theorem accept_copies {i : AggregateInput} {p : MergePlan} (h : verdict i = .accept p) :
    (p.copies.map (·.file)).Perm
        (i.directory.flatMap fun name => [logName name modeLint, logName name modeComparator]) ∧
      (p.copies.map (·.file)).Nodup ∧
      ∀ c ∈ p.copies, ∃ f, i.shards[c.shard]? = some (.present f) ∧ c.file ∈ f.regularFiles := by
  obtain ⟨_, _, _, _, _, _, hslots, _, hsame⟩ := (aggregateAccepts i).1 ⟨p, h⟩
  obtain rfl := eq_plan_of_accept h
  obtain ⟨hnd, hdir, hmem⟩ := (sameNames_iff _ _).1 hsame
  have hfiles : (plan i).copies.map (·.file) = (recordedUnion i).flatMap logsOf := by
    simp only [plan, recordedUnion, List.map_flatMap, List.flatMap_assoc, List.map_map]
    rfl
  have hperm := ((List.perm_ext_iff_of_nodup hnd hdir).2 hmem).flatMap_right logsOf
  rw [hfiles]
  refine ⟨hperm, hperm.nodup_iff.2 ?_, ?_⟩
  · refine List.nodup_flatMap.2 ⟨fun name _ => ?_, hdir.imp fun {a b} hab file ha hb => ?_⟩
    · refine List.Nodup.map_on (fun m hm n hn heq => (logName_inj hm hn heq).2) (by decide)
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ha
      obtain ⟨n, hn, heq⟩ := List.mem_map.1 hb
      exact hab (logName_inj hn hm heq).1.symm
  · intro c hc
    obtain ⟨hk, name, hname, mode, hmode, hfile⟩ := (mem_plan_copies_iff i c).1 hc
    obtain ⟨f, _, ct, _, _, hs, _, _, hct, _, _, _, _, hw⟩ := hslots c.shard hk
    obtain ⟨_, _, hfull, hcomp, _⟩ := hw name (by simpa [recorded, hs, hct] using hname)
    refine ⟨f, hs, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmode
    rcases hmode with rfl | rfl
    · simpa [hfile] using hfull
    · simpa [hfile] using hcomp

private theorem filterMap_eq_of_forall {α β : Type} {f : α → Option β} {q : α → β → Prop}
    (xs : List α) (h : ∀ x ∈ xs, ∃ y, f x = some y ∧ q x y) :
    List.Forall₂ q xs (xs.filterMap f) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨y, hy, hq⟩ := h x List.mem_cons_self
    rw [List.filterMap_cons_some hy]
    exact .cons hq (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- What an accepted corpus prints: a header, then one row per case in the directory's order, then
the closing line. Case `j`'s row names it, comes from the table of shard `j % count`, which ran it,
and does not carry the failure mark. -/
theorem accept_stdout {i : AggregateInput} {p : MergePlan} (h : verdict i = .accept p) :
    ∃ header rows,
      p.stdout = String.intercalate "\n" (header :: rows) ++ "\n\n" ++
        allBehave i.directory.length ++ "\n" ∧
      List.Forall₂ (fun (case : String × Nat) row =>
        firstToken row = case.1 ∧ lineHasNeedle row = false ∧
          ∃ f table, i.shards[case.2 % i.count]? = some (.present f) ∧ f.tableText = some table ∧
            row ∈ (linesOf table).drop 1) i.directory.zipIdx rows := by
  obtain ⟨_, _, hpos, _, _, _, hslots, _, _⟩ := (aggregateAccepts i).1 ⟨p, h⟩
  obtain rfl := eq_plan_of_accept h
  refine ⟨_, _, rfl, filterMap_eq_of_forall _ ?_⟩
  rintro ⟨name, j⟩ hj
  have hget := List.mk_mem_zipIdx_iff_getElem?.1 hj
  obtain ⟨hlt, hname⟩ := List.getElem?_eq_some_iff.1 hget
  have hmod := Nat.mod_lt j hpos
  obtain ⟨f, _, ct, _, table, hs, _, _, _, hlist, _, _, htable, hw⟩ := hslots (j % i.count) hmod
  have hmem : name ∈ parseCaseList ct := by
    rw [hlist, ← hname]
    exact get_mem_byMod hlt
  have hok := (hw name hmem).2.2.2.2
  have htab : (tableTexts i)[j % i.count]? = some table := by
    simp [tableTexts, hmod, hs, tableOfSlot, htable]
  simp only [tableOk, Bool.and_eq_true, List.all_eq_true, List.mem_filter, Bool.not_eq_true',
    List.isEmpty_eq_false_iff_exists_mem, and_imp] at hok
  obtain ⟨⟨row, hrow, hfirst⟩, hall⟩ := hok
  obtain ⟨found, hfound⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome (p := fun line => firstToken line == name).2 ⟨row, hrow, hfirst⟩)
  have hfmem := List.mem_of_find?_eq_some hfound
  have hftok := List.find?_some hfound
  refine ⟨found, by simpa only [htab, rowOf, Option.bind_some] using hfound, by simpa using hftok, hall _ hfmem hftok, f, table,
    hs, htable, hfmem⟩

/-- The merged `timing.tsv` of an accepted corpus has a row for both runs of every case. The merge
drops the first line of each shard's file, and refuses a shard whose first line is not its header. -/
theorem accept_timing {i : AggregateInput} {p : MergePlan} (h : verdict i = .accept p)
    {name mode : String} (hname : name ∈ i.directory) (hmode : mode ∈ [modeLint, modeComparator]) :
    timingHas p.timing name mode = true := by
  obtain ⟨_, _, hpos, _, _, _, hslots, _, _⟩ := (aggregateAccepts i).1 ⟨p, h⟩
  obtain rfl := eq_plan_of_accept h
  obtain ⟨j, hlt, hj⟩ := List.mem_iff_getElem.1 hname
  have hk := Nat.mod_lt j hpos
  obtain ⟨f, _, ct, timing, _, hs, _, _, _, hlist, htiming, hhead, _, hw⟩ := hslots (j % i.count) hk
  have hmem : name ∈ parseCaseList ct := by
    rw [hlist, ← hj]
    exact get_mem_byMod hlt
  have hhas : timingHas timing name mode = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmode
    rcases hmode with rfl | rfl
    · exact (hw name hmem).1
    · exact (hw name hmem).2.1
  obtain ⟨row, hrow, hfields⟩ := List.any_eq_true.1 hhas
  have hcols : ∃ rest, tabFields row = name :: mode :: rest := by
    split at hfields
    · rename_i c m rest heq
      simp only [Bool.and_eq_true, beq_iff_eq] at hfields
      exact ⟨rest, by rw [heq, hfields.1, hfields.2]⟩
    · cases hfields
  obtain ⟨rest, hcols⟩ := hcols
  have hdata : row ∈ (linesOf timing).drop 1 := by
    have hhd : (linesOf timing).head? = some shardHeader := by simpa [timingHeaded] using hhead
    cases hl : linesOf timing with
    | nil => simp [hl] at hhd
    | cons first others =>
      obtain rfl : first = shardHeader := by simpa [hl] using hhd
      rcases List.mem_cons.1 (hl ▸ hrow) with rfl | hin
      · have hfix : tabFields shardHeader =
            ["case", "mode", "start_ms", "end_ms", "exit", "timed_out"] := by decide +kernel
        rw [hfix] at hcols
        simp only [List.cons.injEq] at hcols
        rw [← hcols.2.1] at hmode
        exact absurd hmode (by decide)
      · simpa using hin
  have hne : row ≠ "" := by
    rintro rfl
    simp [tabFields, splitStr] at hcols
  obtain ⟨rows, hlines, hperm, _⟩ := linesOf_timingText i
  have hin : s!"{row}\t{j % i.count}" ∈ rows := hperm.mem_iff.2 <|
    (mem_shardLines_iff i _).2 ⟨_, f, timing, hk, hs, htiming, row, hdata, hne, rfl⟩
  refine List.any_eq_true.2 ⟨_, show _ ∈ linesOf (timingText i) from hlines ▸
    List.mem_cons_of_mem _ (List.mem_append_left _ hin), ?_⟩
  have := tabFields_append row (toString (j % i.count))
  simp only [hcols, List.cons_append] at this
  simp only [toString] at this ⊢
  simp [this]

end MitosGate.CheatsAggregate
