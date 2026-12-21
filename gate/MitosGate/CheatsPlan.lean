module

public import MitosGate.CheatsRecord
public import MitosGate.CheatsShard
public import MitosGate.Base.Text
public import Mathlib.Data.List.Sort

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

/-- Sorted with `List.insertionSort`: `List.mergeSort` does not reduce under `decide`, which
`CheatsFixture` runs on this text. -/
def timingText (i : AggregateInput) : String :=
  let lines := List.insertionSort (· ≤ ·) <| (List.range i.count).flatMap fun k =>
    match i.shards[k]? with
    | none => []
    | some s => timingOfSlot s k
  "case\tmode\tstart_ms\tend_ms\texit\ttimed_out\tshard\n" ++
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

end MitosGate.CheatsAggregate
