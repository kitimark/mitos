module

public import Mutants

@[expose] public section

open Mutants

def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError s!"FAIL: {msg}")

def names (d : System.FilePath) : IO (List String) := do
  if ← d.isDir then pure (((← d.readDir).map (·.fileName)).qsort (· < ·)).toList else pure []

def readAll (d : System.FilePath) : IO (List (String × String)) := do
  (← names d).mapM fun (n : String) => do pure (n, ← IO.FS.readFile (d / n / "mutant"))

def testFile (file : String) : IO Unit := do
  let tmp : System.FilePath := ".lake" / "gen-test"
  if ← tmp.isDir then IO.FS.removeDirAll tmp
  let sel : Gen.Sel := {}
  let run (sub : String) (s : Gen.Sel) : IO (List (String × String)) := do
    check ((← Gen.run "eval/mutants/cases" (tmp / sub) file s) == 0) s!"{file}: --generate exits 0"
    readAll (tmp / sub)
  let a ← run "a" sel
  let b ← run "b" sel
  check (!a.isEmpty) s!"{file}: candidates were written"
  check (a == b) s!"{file}: two runs wrote different folders"
  for (n, t) in a do
    check ((t.splitOn "\nsurvives=unjudged generated candidate\n").length == 2) s!"{n} claims a verdict"
    check ((t.splitOn "\nfind=").length == 2) s!"{n} does not hold exactly one edit"
    check (Gen.generatedName n) s!"{n} is not a generated name"
  let lim : Gen.Sel := { seed := 7, limit := some 5 }
  let c ← run "c" lim
  let d ← run "d" lim
  check (c == d && c.length == 5) s!"{file}: a fixed --seed and --limit give the same 5"
  let e ← run "e" { lim with seed := 8 }
  check (c != e) s!"{file}: --seed 7 and --seed 8 picked the same 5"
  let mut shards : List String := []
  for i in [0, 1, 2] do
    shards := shards ++ (← run s!"s{i}" { shard := MitosGate.IndexMod.Shard.mk? 3 i }).map (·.1)
  check (shards.mergeSort (· ≤ ·) == a.map (·.1)) s!"{file}: three shards partition the set"
  IO.println s!"gen-test: {a.length} candidates for {file}, identical on a second run, shards partition them"

def main : IO UInt32 := do
  try
    testFile "core/Mitos/Impl/Resolve.lean"
    testFile "core/Mitos/Impl/Impact.lean"
    check ((← Gen.run "eval/mutants/cases" ".lake/gen-test/x" "core/Mitos/Proofs/Resolve/Basic.lean" {}) != 0)
      "a Proofs file was accepted"
    check ((← Gen.run "eval/mutants/cases" "eval/mutants/cases/x" "core/Mitos/Impl/Resolve.lean" {}) != 0)
      "--out inside cases/ was accepted"
    check (!(← System.FilePath.pathExists "eval/mutants/cases/x")) "eval/mutants/cases/ changed"
    return 0
  catch e =>
    IO.eprintln (toString e)
    return 1
