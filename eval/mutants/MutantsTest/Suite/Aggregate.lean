module

public import MutantsTest.Support
meta import MitosGateTest.Suite

@[expose] public section

/-!
A1 to A20, C1 to C11: a shard record reads back as it was written, the records of
three shards of `Mutants.Aggregate.Fixture`, in every order, aggregate to the unsharded run, and
every set that is not one record per shard of one run is refused. `mitos-mutants --aggregate` on
records written to a scratch folder prints the case lines in case-list order and the unsharded
summary, prints the same for the records in another order, exits 1 on a theorem that no case
breaks, and exits 2 on a missing shard, a file that is no record, a missing file or a flag. A
judging run started in the scratch folder deletes the record an earlier run left there, then stops
because there is no core. The suite judges nothing.
-/

namespace MutantsTest.Suite.Aggregate

open MitosGateTest
open Mutants Mutants.Aggregate
open System (FilePath)

def isError {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

def passes : Except String Aggregated → Bool
  | .ok a => a.pass
  | .error _ => false

def gives (e : Except String Aggregated) (a : Aggregated) : Bool :=
  match e with
  | .ok b => b == a
  | .error _ => false

def honest : List ShardRecord := [Fixture.shardOf 0, Fixture.shardOf 1, Fixture.shardOf 2]

/-- The aggregate of an honest run of `Fixture.cases`, which `aggregate_honest` states. -/
def whole : Aggregated :=
  { paranoid := true, theorems := ["t1", "t2"], cases := Fixture.cases, control := .accepted,
    results := Fixture.cases.map Fixture.judge }

/-- The pure checks, A1 to A20: a record reads back, and `aggregate` takes the records of one run
in any order and refuses every set that is not one record per shard of one run. -/
def pureChecks : CheckM Unit := do
  let r0 := Fixture.shardOf 0
  let r1 := Fixture.shardOf 1
  let r2 := Fixture.shardOf 2
  expect "A1 an empty text is no record" (decode "").isNone
  expect "A2 a record with a line after it is no record" (decode (encode r0 ++ "x")).isNone
  expect "A3 a record of another version is no record"
    (decode ((encode r0).replace recordVersion (recordVersion ++ "0"))).isNone
  expect "A4 a record whose text fields hold a tab, a newline and a backslash reads back"
    (decode (encode { r1 with results := [Fixture.invalid "b", Fixture.survived "x"] }) ==
      some { r1 with results := [Fixture.invalid "b", Fixture.survived "x"] })
  expect "A5 the records of three shards, in every order, aggregate to the unsharded run"
    ([[r0, r1, r2], [r0, r2, r1], [r1, r0, r2], [r1, r2, r0], [r2, r0, r1], [r2, r1, r0]].all
      fun rs => gives (aggregate rs) whole)
  expect "A6 its cases are the case list, in order, and its verdict is a pass"
    (match aggregate [r2, r0, r1] with
      | .ok a => a.results.map (·.name) == Fixture.cases && a.pass
      | .error _ => false)
  expect "A7 a missing shard is refused" (isError (aggregate [r0, r2]))
  expect "A8 a shard given twice is refused" (isError (aggregate [r0, r0, r2]))
  expect "A9 a fourth record is refused" (isError (aggregate (honest ++ [r1])))
  expect "A10 a record cut from another case list is refused"
    (isError (aggregate [r0, { r1 with cases := Fixture.cases ++ ["e"] }, r2]))
  expect "A11 a record run without --paranoid is refused"
    (isError (aggregate [r0, { r1 with paranoid := false }, r2]))
  expect "A12 a record that read other obligations is refused"
    (isError (aggregate [r0, r1, { r2 with theorems := ["t1"] }]))
  expect "A13 a record that judged less than its share is refused"
    (isError (aggregate [r0, { r1 with results := [] }, r2]))
  expect "A14 a record that judged a case twice is refused"
    (isError (aggregate [r0, { r1 with results := r1.results ++ r1.results }, r2]))
  let some half := MitosGate.IndexMod.Shard.mk? 2 1 | throw (IO.userError "no shard 1/2")
  expect "A15 a record of another shard count is refused"
    (isError (aggregate [r0, { r1 with shard := half }, r2]))
  expect "A16 a control rejected in one shard fails the aggregate"
    (!passes (aggregate [r0, { r1 with control := .rejected }, r2]))
  let r0' := { r0 with control := .rejected }
  let r2' := { r2 with control := .failed }
  expect "A17 controls that differ between shards combine to one control in every order"
    ([[r0', r1, r2'], [r2', r1, r0'], [r1, r0', r2']].all fun rs =>
      gives (aggregate rs) { whole with control := .failed })
  let three := honest.map fun r => { r with theorems := ["t1", "t2", "t3"] }
  expect "A18 a theorem that no case breaks fails the aggregate, though no shard can see it"
    (!passes (aggregate three) && !isError (aggregate three) &&
      three.all fun r => runPasses (Scope.ofRun [] true) r.control (MitosGate.IndexMod.byMod Fixture.cases 3
        r.shard.residue) (r.results.map (·.result)) r.theorems)
  expect "A19 a case that did not run fails the aggregate"
    (!passes (aggregate [r0, { r1 with results := [Fixture.invalid "b"] }, r2]))
  let some one := MitosGate.IndexMod.Shard.mk? 1 0 | throw (IO.userError "no shard 0/1")
  expect "A20 one shard of one aggregates to itself"
    (gives (aggregate [{ r0 with shard := one, results := Fixture.cases.map Fixture.judge }]) whole)

/-- The checks of `mitos-mutants --aggregate`, C1 to C10, on records written to `tmp`, and C11, that a
judging run deletes a stale record. -/
def cli (exe tmp : FilePath) : CheckM Unit := do
  let write (name : String) (r : ShardRecord) : IO String := do
    let f := tmp / name
    IO.FS.writeFile f (encode r)
    return f.toString
  let f0 ← write "r0.tsv" (Fixture.shardOf 0)
  let f1 ← write "r1.tsv" (Fixture.shardOf 1)
  let f2 ← write "r2.tsv" (Fixture.shardOf 2)
  let agg (files : List String) : IO Ran := exec exe.toString (#["--aggregate"] ++ files.toArray) tmp
  let a ← agg [f2, f0, f1]
  expect "C1 the records of one run exit 0" (a.code == 0) s!"exit {a.code}: {a.err}"
  let out := (lines a.out).filter (!·.isEmpty)
  expect "C2 it names the shards and the flags first"
    (out.head? == some "aggregate: 3 shards, 4 case(s), --paranoid") a.out
  expect "C3 it prints the cases in the order of the case list"
    ((out.filterMap fun l => Fixture.cases.find? fun c => l.startsWith (c ++ "  ")) == Fixture.cases) a.out
  expect "C4 it ends in the unsharded run's summary, with the slowest shard's time"
    (out.getLast? == some "mutants: all 4 cases as expected, 3 refuted, 1 known gap(s), 0 cheat case(s) rejected (20s)")
    a.out
  let b ← agg [f0, f1, f2]
  expect "C5 the records in another order print the same" (b.code == 0 && b.out == a.out) b.out
  let t3 (k : Nat) (h : k < 3) := { Fixture.shardOf k h with theorems := ["t1", "t2", "t3"] }
  let g0 ← write "t0.tsv" (t3 0 (by decide))
  let g1 ← write "t1.tsv" (t3 1 (by decide))
  let g2 ← write "t2.tsv" (t3 2 (by decide))
  let c ← agg [g0, g1, g2]
  expect "C6 an obligation that no case breaks exits 1 and is named"
    (c.code == 1 && has c.out "UNBROKEN OBLIGATIONS" && (lines c.out).contains "t3") c.out
  let d ← agg [f0, f2]
  expect "C7 a missing shard exits 2 and prints no report"
    (d.code == 2 && d.out.isEmpty && has d.err "do not make one run") s!"exit {d.code}: {d.err}"
  let junk := tmp / "junk.tsv"
  IO.FS.writeFile junk "CASE  RESULT\n"
  let e ← agg [f0, f1, f2, junk.toString]
  expect "C8 a file that is no record exits 2" (e.code == 2 && e.out.isEmpty) s!"exit {e.code}: {e.err}"
  let m ← agg [f0, f1, (tmp / "none.tsv").toString]
  expect "C9 a missing file exits 2" (m.code == 2 && m.out.isEmpty) s!"exit {m.code}: {m.err}"
  let n ← agg []
  let o ← agg ["--paranoid", f0, f1, f2]
  expect "C10 no record, or a flag, exits 2" (n.code == 2 && o.code == 2 && n.out.isEmpty && o.out.isEmpty)
    s!"exit {n.code} and {o.code}"
  let stale := tmp / ".lake" / "mutants" / "shard.tsv"
  IO.FS.createDirAll (tmp / ".lake" / "mutants")
  IO.FS.writeFile stale (encode (Fixture.shardOf 0))
  let j ← exec exe.toString #["--shard", "0/3"] tmp
  expect "C11 a judging run deletes the shard record an earlier run left, before it stops on a missing core"
    (j.code == 2 && !(← stale.pathExists)) s!"exit {j.code}: {j.err}"

def run (_ : Context) : CheckM Unit := do
  pureChecks
  let exe ← program "mitos-mutants"
  IO.FS.withTempDir (cli exe)

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MutantsTest.Suite.Aggregate
