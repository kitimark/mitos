module

public import MitosGate.CheatsRecord
public import MitosGate.CheatsShard
public import MitosGate.Base.Text
public import Mathlib.Data.List.Sort
import all MitosGate.Base.Text
import all Init.Data.Repr

@[expose] public section

namespace MitosGate.CheatsAggregate

open MitosGate.CheatsShard
open MitosGate.Base.Text

def dataLines (text : String) (k : Nat) : List String :=
  ((linesOf text).drop 1).filter (· ≠ "") |>.map fun line => s!"{line}\t{k}"

def timingOfSlot (s : ShardSlot) (k : Nat) : List String :=
  match s with
  | .absent => []
  | .present f =>
    match f.timingText with
    | some t => dataLines t k
    | none => []

/-- Every shard's timing rows, each with its shard's number as the last field. -/
def shardLines (i : AggregateInput) : List String :=
  (List.range i.count).flatMap fun k =>
    match i.shards[k]? with
    | none => []
    | some s => timingOfSlot s k

def timingHeader : String := shardHeader ++ "\tshard"

/-- Sorted with `List.insertionSort`: `List.mergeSort` does not reduce under `decide`, which
`CheatsFixture` runs on this text. -/
def timingText (i : AggregateInput) : String :=
  let lines := List.insertionSort (· ≤ ·) (shardLines i)
  timingHeader ++ "\n" ++
    String.intercalate "\n" lines ++ if lines.isEmpty then "" else "\n"

def rowOf (text name : String) : Option String :=
  ((linesOf text).drop 1).find? fun line => firstToken line == name

/-- The row for directory index `i` comes from residue `i % count`, the shard `byMod` validated.
A same-named row in another shard's table is not printed. -/
def stdoutText (directory : List String) (count : Nat) (tables : List String) : String :=
  let header :=
    match tables with
    | [] => ""
    | t :: _ => (linesOf t).head?.getD ""
  let rows := directory.zipIdx.filterMap fun (name, i) =>
    (tables[i % count]?).bind (rowOf · name)
  String.intercalate "\n" (header :: rows) ++ "\n\n" ++ allBehave directory.length ++ "\n"

def tableOfSlot : ShardSlot → String
  | .absent => ""
  | .present f => f.tableText.getD ""

def tableTexts (i : AggregateInput) : List String :=
  (List.range i.count).map fun k =>
    match i.shards[k]? with
    | none => ""
    | some s => tableOfSlot s

def plan (i : AggregateInput) : MergePlan :=
  let copies := (List.range i.count).flatMap fun k =>
    (recorded i k).flatMap fun name =>
      [modeFull, modeComparator].map fun mode => { shard := k, file := logName name mode : LogCopy }
  { copies
    timing := timingText i
    stdout := stdoutText i.directory i.count (tableTexts i) }

theorem mem_shardLines_iff (i : AggregateInput) (line : String) :
    line ∈ shardLines i ↔ ∃ k f t, k < i.count ∧ i.shards[k]? = some (.present f) ∧
      f.timingText = some t ∧ ∃ row ∈ (linesOf t).drop 1, row ≠ "" ∧ line = s!"{row}\t{k}" := by
  simp only [shardLines, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨k, hk, h⟩
    split at h
    · simp at h
    · rename_i s hs
      cases s with
      | absent => simp [timingOfSlot] at h
      | present f =>
        simp only [timingOfSlot] at h
        split at h
        · rename_i t ht
          simp only [dataLines, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
          obtain ⟨row, ⟨hrow, hne⟩, rfl⟩ := h
          exact ⟨k, f, t, hk, hs, ht, row, hrow, hne, rfl⟩
        · simp at h
  · rintro ⟨k, f, t, hk, hs, ht, row, hrow, hne, rfl⟩
    refine ⟨k, hk, ?_⟩
    simp only [hs, timingOfSlot, ht, dataLines, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨row, ⟨hrow, hne⟩, rfl⟩

theorem newline_not_mem_linesOf {s line : String} (h : line ∈ linesOf s) :
    '\n' ∉ line.toList := by
  simp only [linesOf, splitStr, List.mem_map] at h
  obtain ⟨cs, hcs, rfl⟩ := h
  simpa using sep_not_mem_split '\n' s.toList cs hcs

private theorem newline_not_mem_shardLines {i : AggregateInput} {line : String}
    (h : line ∈ shardLines i) : '\n' ∉ line.toList := by
  obtain ⟨k, f, t, _, _, _, row, hrow, _, rfl⟩ := (mem_shardLines_iff i line).1 h
  have h1 := newline_not_mem_linesOf (List.mem_of_mem_drop hrow)
  have h2 : '\n' ∉ (Nat.repr k).toList := IndexMod.char_not_mem_repr (by decide)
  rw [Nat.toList_repr] at h2
  simp [String.toList_append, toString, h1, h2]

theorem linesOf_append_newline {l : String} (h : '\n' ∉ l.toList) (s : String) :
    linesOf (l ++ "\n" ++ s) = l :: linesOf s := by
  simp only [linesOf, splitStr, String.toList_append]
  rw [show "\n".toList = ['\n'] from rfl, List.append_assoc, List.singleton_append,
    List.splitOn_append_cons_self_of_not_mem h]
  simp

/-- A file written as the header, a newline and then rows is one that the merge takes. -/
theorem timingHeaded_header (rows : String) : timingHeaded (shardHeader ++ "\n" ++ rows) = true := by
  simp [timingHeaded, linesOf_append_newline (l := shardHeader) (by decide)]

private theorem linesOf_empty : linesOf "" = [""] := by simp [linesOf, splitStr]

theorem linesOf_intercalate {ls : List String} (h : ∀ l ∈ ls, '\n' ∉ l.toList) :
    linesOf (String.intercalate "\n" ls ++ if ls.isEmpty then "" else "\n") = ls ++ [""] := by
  induction ls with
  | nil => simpa using linesOf_empty
  | cons l ls ih =>
    have hl := h l List.mem_cons_self
    have ih := ih fun m hm => h m (List.mem_cons_of_mem _ hm)
    cases ls with
    | nil =>
      have := linesOf_append_newline hl ""
      simpa [linesOf_empty] using this
    | cons m ms =>
      rw [String.intercalate_cons_cons, String.append_assoc, linesOf_append_newline hl]
      simpa using ih

/-- The merged `timing.tsv` is the header and then every shard's rows, sorted: no row is lost,
invented, repeated or run together with another. -/
theorem linesOf_timingText (i : AggregateInput) :
    ∃ rows, linesOf (timingText i) = timingHeader :: (rows ++ [""]) ∧
      rows.Perm (shardLines i) ∧ rows.Pairwise (· ≤ ·) := by
  have hperm := List.perm_insertionSort (· ≤ ·) (shardLines i)
  refine ⟨_, ?_, hperm, List.pairwise_insertionSort (· ≤ ·) (shardLines i)⟩
  unfold timingText
  rw [String.append_assoc, linesOf_append_newline (by decide), linesOf_intercalate]
  exact fun l hl => newline_not_mem_shardLines (hperm.mem_iff.1 hl)

theorem tabFields_append (row s : String) :
    tabFields s!"{row}\t{s}" = tabFields row ++ tabFields s := by
  simp [tabFields, splitStr, toString, String.toList_append, List.splitOn_append_cons_self]

theorem mem_plan_copies_iff (i : AggregateInput) (c : LogCopy) :
    c ∈ (plan i).copies ↔ c.shard < i.count ∧ ∃ name ∈ recorded i c.shard,
      ∃ mode ∈ [modeFull, modeComparator], c.file = logName name mode := by
  obtain ⟨k, file⟩ := c
  simp only [plan, List.mem_flatMap, List.mem_range, List.mem_map, LogCopy.mk.injEq]
  constructor
  · rintro ⟨k', hk, name, hn, mode, hm, rfl, rfl⟩
    exact ⟨hk, name, hn, mode, hm, rfl⟩
  · rintro ⟨hk, name, hn, mode, hm, rfl⟩
    exact ⟨k, hk, name, hn, mode, hm, rfl, rfl⟩

theorem logName_inj {a b m n : String} (hm : m ∈ [modeFull, modeComparator])
    (hn : n ∈ [modeFull, modeComparator]) (h : logName a m = logName b n) : a = b ∧ m = n := by
  have h : a ++ "." ++ m = b ++ "." ++ n := by simpa [logName, toString] using h
  have hlast := congrArg (·.toList.getLast?) h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm hn
  rcases hm with rfl | rfl <;> rcases hn with rfl | rfl
  · simpa using h
  · simp [modeFull, modeComparator, String.toList_append] at hlast
  · simp [modeFull, modeComparator, String.toList_append] at hlast
  · simpa using h

end MitosGate.CheatsAggregate
