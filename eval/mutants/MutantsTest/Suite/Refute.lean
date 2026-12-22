module

public import MutantsTest.Support
meta import MitosGateTest.Suite

@[expose] public section

/-!
R1 to R8: `mitos-refute` passes the unmutated resolver, writes a `Refute.lean` for each
theorem a `breaks=` case names and a `breaks=` manifest for a `survives=` candidate, puts an Impact
case, a cheat case and an ill-typed candidate on the hint list, writes the same folders on a second
run, and refuses an `--out` inside a cases folder. It judges nothing: the comparator does that.
-/

namespace MutantsTest.Suite.Refute

open MitosGateTest
open Mutants
open System (FilePath)

/-- A survives= candidate in the shape `--generate` writes, whose first counterexample is the
one-fact input. -/
def candidate : String :=
  "why=generated [test] drops the unresolved list\nsurvives=unjudged generated candidate\n" ++
    "file=Mitos/Impl/Resolve.lean\nfind=unresolved := rows.flatMap Prod.snd\nreplace=unresolved := []\n"

/-- A candidate that does not elaborate (a `Nat` where a list goes). -/
def illTyped : String :=
  "why=generated [test] ill-typed\nsurvives=unjudged generated candidate\n" ++
    "file=Mitos/Impl/Resolve.lean\nfind=unresolved := rows.flatMap Prod.snd\nreplace=unresolved := 0\n"

def sortedNames (d : FilePath) : IO (List String) := do
  if ← d.isDir then pure (((← d.readDir).map (·.fileName)).qsort (· < ·)).toList else pure []

/-- Each folder of `d` with the name and text of each of its files, all sorted by name. -/
def readTree (d : FilePath) : IO (List (String × List (String × String))) := do
  (← sortedNames d).mapM fun (n : String) => do
    let files ← (← sortedNames (d / n)).mapM fun (f : String) => do
      pure (f, ← IO.FS.readFile (d / n / f))
    pure (n, files)

def checks (root exe tmp : FilePath) : CheckM Unit := do
  let cases := root / "eval" / "mutants" / "cases"
  let gen := tmp / "gen"
  IO.FS.createDirAll (gen / "cand_000000000001")
  IO.FS.writeFile (gen / "cand_000000000001" / "mutant") candidate
  IO.FS.createDirAll (gen / "cand_000000000002")
  IO.FS.writeFile (gen / "cand_000000000002" / "mutant") illTyped
  let args (sub : String) : Array String :=
    #["--out", (tmp / sub / "out").toString, "--work", (tmp / sub / "work").toString,
      (cases / "unresolved_dropped").toString, (cases / "impact_reversed").toString,
      (cases / "cheat_hide_gap").toString, (gen / "cand_000000000001").toString,
      (gen / "cand_000000000002").toString]
  let a ← exec exe.toString (args "a") root
  expect "R1 a run exits 0 and first passes the unmutated resolver" (a.code == 0 &&
    (lines a.out).any (·.startsWith "control (unmutated resolver): no theorem false")) (a.out ++ a.err)
  let out := tmp / "a" / "out"
  let refute ← IO.FS.readFile (out / "unresolved_dropped" / "Refute.lean")
  expect "R2 a breaks= case gets a Refute.lean for each theorem it names"
    (has refute "theorem resolve_unresolved_exact : ¬ Spec.UnresolvedExact Impl.resolve" &&
      has refute "theorem resolve_total : ¬ Spec.Total Impl.resolve") refute
  let want := (parse (← IO.FS.readFile (cases / "unresolved_dropped" / "mutant"))).toOption
  let got := (parse (← IO.FS.readFile (out / "unresolved_dropped" / "mutant"))).toOption
  expect "R3 its manifest is the case's own" (want.isSome && got == want)
  let cand := (parse (← IO.FS.readFile (out / "cand_000000000001" / "mutant"))).toOption
  expect "R4 a survives= candidate gets breaks= naming every theorem false at its first input"
    (cand.map (·.expect) == some (.breaks ["resolve_unresolved_exact", "resolve_total"]))
  let hints ← IO.FS.readFile (tmp / "a" / "work" / "hints.tsv")
  let hinted := (lines hints).filterMap fun l => (l.splitOn "\t").head?.filter (!·.isEmpty)
  expect "R5 an Impact case, a cheat case and an ill-typed candidate go to the hint list"
    (hinted == ["impact_reversed", "cheat_hide_gap", "cand_000000000002"]) hints
  let written := (← readTree out).map (·.1)
  expect "R6 it writes a folder only for a case it found a counterexample for"
    (written == ["cand_000000000001", "unresolved_dropped"]) (toString written)
  let b ← exec exe.toString (args "b") root
  expect "R7 a second run writes the same folders" (b.code == 0 &&
    (← readTree out) == (← readTree (tmp / "b" / "out")))
  let before ← readTree cases
  let c ← exec exe.toString #["--out", (cases / "x").toString, (cases / "unresolved_dropped").toString] root
  expect "R8 it refuses an --out inside a cases folder" (c.code == 2 && (← readTree cases) == before)
    (c.out ++ c.err)

def run (ctx : Context) : CheckM Unit := do
  let root ← IO.FS.realPath ctx.root
  let exe ← program "mitos-refute"
  IO.FS.withTempDir (checks root exe)

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MutantsTest.Suite.Refute
