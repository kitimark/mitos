module

public import MutantsTest.Support
meta import MitosGateTest.Suite

@[expose] public section

/-!
R1 to R9: `mitos-refute` passes the unmutated resolver, writes a `Refute.lean` for each
obligation a `breaks=` case names and a `breaks=` manifest for a `survives=` candidate, puts an Impact
case, a cheat case and an ill-typed candidate on the hint list, writes the same folders on a second
run, refuses an `--out` inside a cases folder, and names the obligations it does not decide. It
judges nothing: the comparator does that.
-/

namespace MutantsTest.Suite.Refute

open MitosGateTest
open Mutants
open System (FilePath)

/-- A survives= candidate in the shape `--generate` writes, whose first counterexample is the
one-fact input. -/
def candidate : String :=
  "why=generated [test] replaces the list of gaps\nsurvives=unjudged generated candidate\n" ++
    "file=Mitos/Impl/Rules/Resolve.lean\nfind=let gaps := a.gapsAt k s\nreplace=let gaps : List Gap := [.form 1, .form 1]\n"

/-- A candidate that does not elaborate (a `Nat` where a list goes). -/
def illTyped : String :=
  "why=generated [test] ill-typed\nsurvives=unjudged generated candidate\n" ++
    "file=Mitos/Impl/Rules/Resolve.lean\nfind=let gaps := a.gapsAt k s\nreplace=let gaps : List Gap := 0\n"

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
      (cases / "bound_key_legs_swapped").toString, (cases / "impact_reversed").toString,
      (cases / "cheat_hide_gap").toString, (gen / "cand_000000000001").toString,
      (gen / "cand_000000000002").toString]
  let a ← exec exe.toString (args "a") root
  expect "R1 a run exits 0 and first passes the unmutated resolver" (a.code == 0 &&
    (lines a.out).any (·.startsWith "control (unmutated resolver): no obligation false")) (a.out ++ a.err)
  let out := tmp / "a" / "out"
  let refute ← IO.FS.readFile (out / "bound_key_legs_swapped" / "Refute.lean")
  expect "R2 a breaks= case gets a Refute.lean for each obligation it names"
    (["resolve_sound", "resolve_complete"].all fun n =>
      has refute s!"theorem {n} : ¬ Obligation.Holds ⟨resolve, edges, impact⟩ .{n}") refute
  let want := (parse (← IO.FS.readFile (cases / "bound_key_legs_swapped" / "mutant"))).toOption
  let got := (parse (← IO.FS.readFile (out / "bound_key_legs_swapped" / "mutant"))).toOption
  expect "R3 its manifest is the case's own" (want.isSome && got == want)
  let cand := (parse (← IO.FS.readFile (out / "cand_000000000001" / "mutant"))).toOption
  expect "R4 a survives= candidate gets breaks= naming every obligation false at its first input"
    (cand.map (·.expect) == some (.breaks ["resolve_gaps_exact", "resolve_reasons_nodup"]))
  let hints ← IO.FS.readFile (tmp / "a" / "work" / "hints.tsv")
  let hinted := (lines hints).filterMap fun l => (l.splitOn "\t").head?.filter (!·.isEmpty)
  expect "R5 an Impact case, a cheat case and an ill-typed candidate go to the hint list"
    (hinted == ["impact_reversed", "cheat_hide_gap", "cand_000000000002"]) hints
  let written := (← readTree out).map (·.1)
  expect "R6 it writes a folder only for a case it found a counterexample for"
    (written == ["bound_key_legs_swapped", "cand_000000000001"]) (toString written)
  expect "R9 it says which obligations it does not decide"
    ((lines a.out).contains "control: the search does not decide resolve_unlinked_exact impact_correct impact_nodup") a.out
  let b ← exec exe.toString (args "b") root
  expect "R7 a second run writes the same folders" (b.code == 0 &&
    (← readTree out) == (← readTree (tmp / "b" / "out")))
  let before ← readTree cases
  let c ← exec exe.toString #["--out", (cases / "x").toString, (cases / "bound_key_legs_swapped").toString] root
  expect "R8 it refuses an --out inside a cases folder" (c.code == 2 && (← readTree cases) == before)
    (c.out ++ c.err)

def run (ctx : Context) : CheckM Unit := do
  let root ← IO.FS.realPath ctx.root
  let exe ← program "mitos-refute"
  IO.FS.withTempDir (checks root exe)

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MutantsTest.Suite.Refute
