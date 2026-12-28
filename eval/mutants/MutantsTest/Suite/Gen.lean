module

public import MutantsTest.Support
meta import MitosGateTest.Suite

@[expose] public section

/-!
`mitos-mutants --generate` writes the same candidates on a second run, a fixed `--seed` and
`--limit` pick the same subset, three shards partition the candidates, text that is not ASCII
earlier in the file changes no edit, and it refuses a Proofs file and an `--out` inside
`eval/mutants/cases/`.
-/

namespace MutantsTest.Suite.Gen

open MitosGateTest
open Mutants
open System (FilePath)

def names (d : FilePath) : IO (List String) := do
  if ← d.isDir then pure (((← d.readDir).map (·.fileName)).qsort (· < ·)).toList else pure []

def readAll (d : FilePath) : IO (List (String × String)) := do
  (← names d).mapM fun (n : String) => do pure (n, ← IO.FS.readFile (d / n / "mutant"))

def cases : FilePath := "eval/mutants/cases"

/-- Run the generator in this process, and keep what it prints out of the driver's output. -/
def generate (out : FilePath) (file : String) (sel : Gen.Sel := {}) : IO UInt32 :=
  return (← IO.FS.withIsolatedStreams (Gen.run cases out file sel)).2

def testFile (tmp : FilePath) (file : String) : CheckM Unit := do
  let run (sub : String) (sel : Gen.Sel := {}) : CheckM (List (String × String)) := do
    check s!"{file}: --generate exits 0 ({sub})" ((← generate (tmp / sub) file sel) == 0)
    readAll (tmp / sub)
  let a ← run "a"
  let b ← run "b"
  expect s!"{file}: candidates are written" (!a.isEmpty)
  expect s!"{file}: two runs write the same folders" (a == b)
  let without (p : String → String → Bool) : String :=
    ", ".intercalate ((a.filter fun (n, t) => !p n t).map (·.1))
  let everyOne (name : String) (p : String → String → Bool) : CheckM Unit :=
    expect s!"{file}: {name}" (a.all fun (n, t) => p n t) (without p)
  everyOne "no candidate claims a verdict" fun _ t =>
    (t.splitOn "\nsurvives=unjudged generated candidate\n").length == 2
  everyOne "every candidate holds exactly one edit" fun _ t => (t.splitOn "\nfind=").length == 2
  everyOne "every candidate has a generated name" fun n _ => Gen.generatedName n
  let lim : Gen.Sel := { seed := 7, limit := some 5 }
  let c ← run "c" lim
  let d ← run "d" lim
  expect s!"{file}: a fixed --seed and --limit give the same 5" (c == d && c.length == 5)
  let e ← run "e" { lim with seed := 8 }
  expect s!"{file}: --seed 7 and --seed 8 pick different candidates" (c != e)
  let mut shards : List String := []
  for i in [0, 1, 2] do
    shards := shards ++ (← run s!"s{i}" { shard := MitosGate.IndexMod.Shard.mk? 3 i }).map (·.1)
  expect s!"{file}: three shards partition the set" (shards.mergeSort (· ≤ ·) == a.map (·.1))

/-- The edits of a source whose comment repeats `c`. No edit reaches back to the comment. -/
def editsAfter (c : String) : IO (List (String × String × String)) := do
  let src := s!"/- {String.join (List.replicate 60 c)} -/\ndef f (x : Nat) : Nat := x + 1\n" ++
    "def g (x : Nat) : Nat := x + 1\n"
  match ← Gen.parseIs src "Mitos/Impl/Rules/Resolve.lean" with
  | .error e => throw (IO.userError e)
  | .ok cmds =>
    let g := Gen.generateText "Mitos/Impl/Rules/Resolve.lean" src cmds
    pure (g.outs.toList.flatMap fun o => o.mutant.edits.map fun e => (o.id, e.find, e.replace))

def run (_ : Context) : CheckM Unit := IO.FS.withTempDir fun tmp => do
  testFile (tmp / "resolve") "core/Mitos/Impl/Rules/Resolve.lean"
  testFile (tmp / "impact") "core/Mitos/Impl/Rules/Impact.lean"
  let ascii ← editsAfter "e"
  expect "six edits after an ASCII comment" (ascii.length == 6)
  for c in ["é", "→", "𝔸"] do
    expect s!"the same edits after a comment of {c}" ((← editsAfter c) == ascii)
  expect "a Proofs file is refused" ((← generate (tmp / "x") "core/Mitos/Proofs/Rules/Plain.lean") != 0)
  expect "--out inside cases/ is refused"
    ((← generate (cases / "x") "core/Mitos/Impl/Rules/Resolve.lean") != 0)
  expect "and eval/mutants/cases/ is unchanged" (!(← (cases / "x").pathExists))

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MutantsTest.Suite.Gen
