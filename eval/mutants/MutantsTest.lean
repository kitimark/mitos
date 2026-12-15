module

public import Lean.Data.Json
public import Mutants

/-!
The `lake test` driver of `eval/mutants/`, `testDriver` in `eval/mutants/lakefile.toml`. Run it from
the repository root: `lake --dir eval/mutants test` runs the five suites, `packages` first, while
the driver holds little memory, and `-- gen`, `-- packages`, `-- aggregate`, `-- refute` or
`-- impl` runs one. It exits 0 only when every suite it ran passed.

`gen`: `mitos-mutants --generate` writes the same candidates on a second run, a fixed `--seed` and
`--limit` pick the same subset, three shards partition the candidates, and it refuses a Proofs file
and an `--out` inside `eval/mutants/cases/`.

`aggregate` (A1 to A20, C1 to C11): a shard record reads back as it was written, the records of
three shards of `Mutants.Aggregate.Fixture`, in every order, aggregate to the unsharded run, and
every set that is not one record per shard of one run is refused. `mitos-mutants --aggregate` on
records written to a scratch folder prints the case lines in case-list order and the unsharded
summary, prints the same for the records in another order, exits 1 on a theorem that no case
breaks, and exits 2 on a missing shard, a file that is no record, a missing file or a flag. A
judging run started in the scratch folder deletes the record an earlier run left there, then stops
because there is no core. The suite judges nothing.

`refute` (R1 to R8): `mitos-refute` passes the unmutated resolver, writes a `Refute.lean` for each
theorem a `breaks=` case names and a `breaks=` manifest for a `survives=` candidate, puts an Impact
case, a cheat case and an ill-typed candidate on the hint list, writes the same folders on a second
run, and refuses an `--out` inside a cases folder. It judges nothing: the comparator does that.

`packages` (P1 to P23): `mitos-mutants` reuses core's packages. It judges one case in the checkout,
then in a scratch copy of core whose lakefile requires a scratch git package that the Challenge and
a proof import. `lake update` (in the copy's core, root and `eval/mutants`, which share core's
packages) clones the packages from their URLs, and `lake build` builds core there. The second
verdict and summary must be the first's, the run must leave the copy's packages tree byte for byte
as it was and fetch nothing, and with the scratch package deleted the run must stop with exit 2
before it judges anything. Each check prints `ok   <name>`; the suite stops at its first failure.

`impl` (I1 to I7, #1184): in a scratch copy of core that reuses core's packages, a module under
`core/Mitos/Impl/` that proves facts about `resolve`, one of them `private`, makes
`mitos-mutants --prepare` exit 2, name both theorems and write no workspace. The same module under
`core/Mitos/Proofs/`, which no hole run builds, prepares the case. The suite judges nothing.
-/

open System (FilePath)
open Mutants

namespace MutantsTest

namespace GenSuite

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

def run : IO Unit := do
  testFile "core/Mitos/Impl/Resolve.lean"
  testFile "core/Mitos/Impl/Impact.lean"
  check ((← Gen.run "eval/mutants/cases" ".lake/gen-test/x" "core/Mitos/Proofs/Resolve/Basic.lean" {}) != 0)
    "a Proofs file was accepted"
  check ((← Gen.run "eval/mutants/cases" "eval/mutants/cases/x" "core/Mitos/Impl/Resolve.lean" {}) != 0)
    "--out inside cases/ was accepted"
  check (!(← System.FilePath.pathExists "eval/mutants/cases/x")) "eval/mutants/cases/ changed"

end GenSuite

namespace PackagesSuite

/-- The case that every run judges. -/
def case : String := "src_dst_swapped"

/-- What `mitos-mutants` prints when a package that core's manifest lists is not on disk. -/
def missing : String := "core's packages are not resolved: run cd core && lake build first"

def linkLine (l : String) : Bool :=
  l == "packages: symlink" || l == "packages: hardlink" || l == "packages: copy"

/-- Cleared for every program the suite starts, which the script started from a shell. `lake test`
sets both for its driver, and Lean puts `LEAN_PATH` ahead of the search path that `mitos-mutants`
builds, so the checkout's built modules would come before the copy's. -/
def env : Array (String × Option String) := #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none)]

structure Ran where
  code : UInt32
  out  : String
  err  : String

def exec (cmd : String) (args : Array String) (cwd : FilePath)
    (extra : Array (String × Option String) := #[]) : IO Ran := do
  let o ← IO.Process.output { cmd, args, cwd, env := env ++ extra }
  return { code := o.exitCode, out := o.stdout, err := o.stderr }

def check (name : String) (ok : Bool) (why : String := "") : IO Unit := do
  unless ok do
    throw <| IO.userError (s!"FAIL {name}" ++ if why.isEmpty then "" else s!": {why}")
  IO.println s!"ok   {name}"
  (← IO.getStdout).flush

def has (text pat : String) : Bool := (text.splitOn pat).length > 1

def lines (s : String) : List String := s.splitOn "\n"

/-- The second field of the first line of `out` whose first field is the case, as
`awk '$1 == c { print $2; exit }'` reads it, or `""`. -/
def verdict (out : String) : String :=
  ((lines out).findSome? fun l =>
    match ((l.map fun c => if c == '\t' then ' ' else c).splitOn " ").filter (!·.isEmpty) with
    | c :: v :: _ => if c == case then some v else none
    | _ => none).getD ""

/-- A line without the ` (<digits>s)` that ends it, if it has one. -/
def dropTime (l : String) : String :=
  match l.toList.reverse with
  | ')' :: 's' :: rest =>
    let digits := rest.takeWhile Char.isDigit
    match rest.drop digits.length with
    | '(' :: ' ' :: more => if digits.isEmpty then l else String.ofList more.reverse
    | _ => l
  | _ => l

/-- The `mutants: ` lines of a run's output, without their times. -/
def summary (out : String) : List String :=
  ((lines out).filter (·.startsWith "mutants: ")).map dropTime

#guard dropTime "mutants: all 1 cases as expected (71s)" == "mutants: all 1 cases as expected"
#guard dropTime "mutants: FAILURES (logs in .lake/mutants/) (0s)" == "mutants: FAILURES (logs in .lake/mutants/)"
#guard dropTime "mutants: x (s)" == "mutants: x (s)"
#guard dropTime "mutants: x (7m)" == "mutants: x (7m)"
#guard verdict "CASE  RESULT\nsrc_dst_swapped  REFUTED   1.0s\n" == "REFUTED"
#guard verdict "src_dst_swapped_2  REFUTED\nsrc_dst_swapped\tNO JUDGMENT\n" == "NO"
#guard verdict "control: ACCEPTED\n" == ""
#guard summary "x\nmutants: all 1 cases as expected (3s)\n mutants: no\n" == ["mutants: all 1 cases as expected"]

/-- Whether core's manifest lists a package, as `jq -e '.packages | length > 0'` reads it. -/
def listsPackages (manifest : FilePath) : IO Bool := do
  match Lean.Json.parse (← IO.FS.readFile manifest) with
  | .ok j =>
    match j.getObjVal? "packages" with
    | .ok (.arr a) => return !a.isEmpty
    | _ => return false
  | .error e => throw <| IO.userError s!"{manifest}: {e}"

def pump (src dst : IO.FS.Handle) : IO Unit := do
  repeat
    let b ← src.read 65536
    if b.isEmpty then break
    dst.write b
  dst.flush

/-- The SHA-256 of `tar -C dir -cf - .`, the tree's names, modes, times and bytes. -/
def treeHash (dir : FilePath) : IO String := do
  let args := #["-C", dir.toString, "-cf", "-", "."]
  let tar ← IO.Process.spawn { cmd := "tar", args, stdout := .piped }
  let sha ← IO.Process.spawn { cmd := "sha256sum", stdin := .piped, stdout := .piped }
  let sha ← do
    let (input, sha) ← sha.takeStdin
    pump tar.stdout input
    pure sha
  let digest ← sha.stdout.readToEnd
  let shaCode ← sha.wait
  let tarCode ← tar.wait
  let some h := (digest.splitOn " ").head? | throw <| IO.userError "sha256sum printed nothing"
  unless tarCode == 0 && shaCode == 0 && h.length == 64 do
    throw <| IO.userError s!"hashing {dir}: tar exit {tarCode}, sha256sum exit {shaCode}"
  return h

/-- Copy every file under `src` into `dst`, except what lies below a `.lake` folder, the files
`mitos-mutants` reads from core. -/
def copyTree (src dst : FilePath) : IO Unit := do
  let paths ← src.walkDir fun p => pure (p.fileName != some ".lake")
  for p in paths do
    if ← p.isDir then continue
    let rel := (p.toString.drop (src.toString.length + 1)).toString
    let out := dst / rel
    if let some d := out.parent then IO.FS.createDirAll d
    IO.FS.writeBinFile out (← IO.FS.readBinFile p)

def copyFile (src dst : FilePath) : IO Unit := do
  if let some d := dst.parent then IO.FS.createDirAll d
  IO.FS.writeBinFile dst (← IO.FS.readBinFile src)

/-- Add `public import ToyPkg` after the first `needle` of `path`. -/
def insertImport (path : FilePath) (needle : String) : IO Unit := do
  match (← IO.FS.readFile path).splitOn needle with
  | first :: rest@(_ :: _) =>
    IO.FS.writeFile path (first ++ needle ++ "public import ToyPkg\n" ++ needle.intercalate rest)
  | _ => throw <| IO.userError s!"replacement missed in {path}: no {needle.quote}"

/-- Run `lake <args>` in `dir`, and check that it exits 0. -/
def lake (name : String) (dir : FilePath) (args : Array String)
    (extra : Array (String × Option String) := #[]) : IO String := do
  let r ← exec "lake" args dir extra
  let log := r.out ++ r.err
  check name (r.code == 0) s!"lake {" ".intercalate args.toList} in {dir} exit {r.code}:\n{log}"
  return log

/-- The logs under `dir` that show Lake fetching a package. -/
def fetchLogs (dir : FilePath) : IO (List String) := do
  if !(← dir.isDir) then return []
  let mut found := []
  for p in ← dir.walkDir do
    if p.extension == some "log" && !(← p.isDir) then
      let t := (← IO.FS.readFile p).toLower
      if ["cloning", "materializing new dependency", "fetching revision"].any (has t ·) then
        found := found ++ [p.toString]
  return found

def git (dir : FilePath) (args : Array String) : IO String := do
  let r ← exec "git" args dir
  unless r.code == 0 do
    throw <| IO.userError s!"git {" ".intercalate args.toList} in {dir} exit {r.code}: {r.err}"
  return r.out

def suite (root exe tmp : FilePath) : IO Unit := do
  let judge (cwd : FilePath) : IO Ran := exec exe.toString #[case] cwd
  let plain ← judge root
  check "P1 the run in the checkout exits 0" (plain.code == 0) s!"exit {plain.code}: {plain.err}"
  check "P2 the run in the checkout prints its report" (!plain.out.isEmpty)
  let errLines := (lines plain.err).filter (!·.isEmpty)
  if ← listsPackages (root / "core" / "lake-manifest.json") then
    check "P3 core lists packages, and the run's standard error is one packages line"
      (errLines.length == 1 && errLines.all linkLine) plain.err
  else
    check "P3 core lists no packages, and the run's standard error is empty" plain.err.isEmpty plain.err
  let first := verdict plain.out
  check s!"P4 the run in the checkout has a verdict for {case}" (!first.isEmpty) plain.out
  let toy := tmp / "toy"
  IO.FS.createDirAll toy
  discard <| git tmp #["init", "-q", "-b", "main", "toy"]
  IO.FS.writeFile (toy / "ToyPkg.lean") "module\n\npublic def toy : Nat := 0\n"
  IO.FS.writeFile (toy / "lakefile.toml") "name = \"toypkg\"\n\n[[lean_lib]]\nname = \"ToyPkg\"\n"
  copyFile (root / "lean-toolchain") (toy / "lean-toolchain")
  discard <| git toy #["add", "ToyPkg.lean", "lakefile.toml", "lean-toolchain"]
  discard <| git toy #["-c", "user.email=packages-test@mitos.local", "-c", "user.name=packages-test",
    "commit", "-q", "-m", "toy"]
  let rev := (← git toy #["rev-parse", "HEAD"]).trimAscii.toString
  let wt := tmp / "wt"
  copyTree (root / "core") (wt / "core")
  for f in ["lean-toolchain", "lakefile.toml", "lake-manifest.json",
      "eval/mutants/lean-toolchain", "eval/mutants/lakefile.toml", "eval/mutants/lake-manifest.json"] do
    copyFile (root / f) (wt / f)
  copyTree (root / "eval" / "mutants" / "cases" / case) (wt / "eval" / "mutants" / "cases" / case)
  let h ← IO.FS.Handle.mk (wt / "core" / "lakefile.toml") .append
  h.putStr s!"\n[[require]]\nname = \"toypkg\"\ngit = \"{toy}\"\nrev = \"{rev}\"\n"
  h.flush
  insertImport (wt / "core" / "Challenge" / "Resolver.lean") "public import Mitos.Core.Spec\n"
  insertImport (wt / "core" / "Mitos" / "Proofs" / "Impact.lean") "public import Mitos.Impl.Impact\n"
  let noHook := #[("MATHLIB_NO_CACHE_ON_UPDATE", some "1")]
  for (n, d, w) in [(5, wt / "core", "core"), (7, wt, "root"),
      (9, wt / "eval" / "mutants", "eval/mutants")] do
    let log ← lake s!"P{n} lake update in the copy's {w} exits 0" d #["update"] noHook
    check s!"P{n + 1} lake update in the copy's {w} runs no Mathlib cache hook" (!has log "cache get") log
  discard <| lake "P11 lake build in the copy's core exits 0" (wt / "core") #["build"]
  let pkgs := wt / "core" / ".lake" / "packages"
  check "P12 the scratch package is in the copy's core/.lake/packages" (← (pkgs / "toypkg").isDir)
  let before ← treeHash pkgs
  let logs := wt / ".lake" / "mutants"
  if ← logs.isDir then IO.FS.removeDirAll logs
  let with_ ← judge wt
  let after ← treeHash pkgs
  check "P13 the run in the copy exits 0" (with_.code == 0) s!"exit {with_.code}: {with_.err}"
  check "P14 the run leaves the copy's core/.lake/packages as it was" (before == after)
    s!"{before} -> {after}"
  let second := verdict with_.out
  check s!"P15 the copy's verdict for {case} is the checkout's, {first}" (second == first) second
  check "P16 the copy's summary line is the checkout's, but for the time"
    (!(summary plain.out).isEmpty && summary with_.out == summary plain.out)
    s!"{summary with_.out}, wanted {summary plain.out}"
  check "P17 the control is accepted in the copy"
    (has with_.out "control (unmutated core, approved Challenge and proofs): ACCEPTED") with_.out
  check "P18 the run in the copy prints a packages line" ((lines with_.err).any linkLine) with_.err
  let fetched ← fetchLogs logs
  check "P19 no log of the run in the copy shows a fetch" fetched.isEmpty (", ".intercalate fetched)
  IO.println s!"packages-test: {case} {second}, {String.join (lines with_.err)}, tree unchanged"
  IO.FS.removeDirAll (pkgs / "toypkg")
  if ← logs.isDir then IO.FS.removeDirAll logs
  let miss ← judge wt
  check "P20 with the scratch package deleted, the run exits 2" (miss.code == 2) s!"exit {miss.code}"
  check "P21 it says that core's packages are not resolved" (miss.err == missing ++ "\n") miss.err.quote
  check "P22 it starts no run" (!(← (logs / "challenge.log").pathExists))
  check "P23 it writes nothing on standard output" miss.out.isEmpty miss.out
  IO.println "packages-test: missing package stops before any run"

def run : IO Unit := do
  let root ← IO.FS.realPath "."
  let some bin := (← IO.appPath).parent | throw <| IO.userError "no folder for the test binary"
  let exe := bin / "mitos-mutants"
  unless ← exe.pathExists do throw <| IO.userError s!"no {exe}: build eval/mutants first"
  let tmp ← IO.FS.createTempDir
  try suite root exe tmp finally IO.FS.removeDirAll tmp

end PackagesSuite

namespace AggregateSuite

open Mutants.Aggregate
open PackagesSuite (Ran check exec has lines)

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
def pureChecks : IO Unit := do
  let r0 := Fixture.shardOf 0
  let r1 := Fixture.shardOf 1
  let r2 := Fixture.shardOf 2
  check "A1 an empty text is no record" (decode "").isNone
  check "A2 a record with a line after it is no record" (decode (encode r0 ++ "x")).isNone
  check "A3 a record of another version is no record"
    (decode ((encode r0).replace recordVersion (recordVersion ++ "0"))).isNone
  check "A4 a record whose text fields hold a tab, a newline and a backslash reads back"
    (decode (encode { r1 with results := [Fixture.invalid "b", Fixture.survived "x"] }) ==
      some { r1 with results := [Fixture.invalid "b", Fixture.survived "x"] })
  check "A5 the records of three shards, in every order, aggregate to the unsharded run"
    ([[r0, r1, r2], [r0, r2, r1], [r1, r0, r2], [r1, r2, r0], [r2, r0, r1], [r2, r1, r0]].all
      fun rs => gives (aggregate rs) whole)
  check "A6 its cases are the case list, in order, and its verdict is a pass"
    (match aggregate [r2, r0, r1] with
      | .ok a => a.results.map (·.name) == Fixture.cases && a.pass
      | .error _ => false)
  check "A7 a missing shard is refused" (isError (aggregate [r0, r2]))
  check "A8 a shard given twice is refused" (isError (aggregate [r0, r0, r2]))
  check "A9 a fourth record is refused" (isError (aggregate (honest ++ [r1])))
  check "A10 a record cut from another case list is refused"
    (isError (aggregate [r0, { r1 with cases := Fixture.cases ++ ["e"] }, r2]))
  check "A11 a record run without --paranoid is refused"
    (isError (aggregate [r0, { r1 with paranoid := false }, r2]))
  check "A12 a record that read other Challenge theorems is refused"
    (isError (aggregate [r0, r1, { r2 with theorems := ["t1"] }]))
  check "A13 a record that judged less than its share is refused"
    (isError (aggregate [r0, { r1 with results := [] }, r2]))
  check "A14 a record that judged a case twice is refused"
    (isError (aggregate [r0, { r1 with results := r1.results ++ r1.results }, r2]))
  let some half := MitosGate.IndexMod.Shard.mk? 2 1 | throw (IO.userError "no shard 1/2")
  check "A15 a record of another shard count is refused"
    (isError (aggregate [r0, { r1 with shard := half }, r2]))
  check "A16 a control rejected in one shard fails the aggregate"
    (!passes (aggregate [r0, { r1 with control := .rejected }, r2]))
  let r0' := { r0 with control := .rejected }
  let r2' := { r2 with control := .failed }
  check "A17 controls that differ between shards combine to one control in every order"
    ([[r0', r1, r2'], [r2', r1, r0'], [r1, r0', r2']].all fun rs =>
      gives (aggregate rs) { whole with control := .failed })
  let three := honest.map fun r => { r with theorems := ["t1", "t2", "t3"] }
  check "A18 a theorem that no case breaks fails the aggregate, though no shard can see it"
    (!passes (aggregate three) && !isError (aggregate three) &&
      three.all fun r => runPasses (Scope.ofRun [] true) r.control (MitosGate.IndexMod.byMod Fixture.cases 3
        r.shard.residue) (r.results.map (·.result)) r.theorems)
  check "A19 a case that did not run fails the aggregate"
    (!passes (aggregate [r0, { r1 with results := [Fixture.invalid "b"] }, r2]))
  let some one := MitosGate.IndexMod.Shard.mk? 1 0 | throw (IO.userError "no shard 0/1")
  check "A20 one shard of one aggregates to itself"
    (gives (aggregate [{ r0 with shard := one, results := Fixture.cases.map Fixture.judge }]) whole)

/-- The checks of `mitos-mutants --aggregate`, C1 to C10, on records written to `tmp`, and C11, that a
judging run deletes a stale record. -/
def cli (exe tmp : FilePath) : IO Unit := do
  let write (name : String) (r : ShardRecord) : IO String := do
    let f := tmp / name
    IO.FS.writeFile f (encode r)
    return f.toString
  let f0 ← write "r0.tsv" (Fixture.shardOf 0)
  let f1 ← write "r1.tsv" (Fixture.shardOf 1)
  let f2 ← write "r2.tsv" (Fixture.shardOf 2)
  let agg (files : List String) : IO Ran := exec exe.toString (#["--aggregate"] ++ files.toArray) tmp
  let a ← agg [f2, f0, f1]
  check "C1 the records of one run exit 0" (a.code == 0) s!"exit {a.code}: {a.err}"
  let out := (lines a.out).filter (!·.isEmpty)
  check "C2 it names the shards and the flags first"
    (out.head? == some "aggregate: 3 shards, 4 case(s), --paranoid") a.out
  check "C3 it prints the cases in the order of the case list"
    ((out.filterMap fun l => Fixture.cases.find? fun c => l.startsWith (c ++ "  ")) == Fixture.cases) a.out
  check "C4 it ends in the unsharded run's summary, with the slowest shard's time"
    (out.getLast? == some "mutants: all 4 cases as expected, 3 refuted, 1 known gap(s), 0 cheat case(s) rejected (20s)")
    a.out
  let b ← agg [f0, f1, f2]
  check "C5 the records in another order print the same" (b.code == 0 && b.out == a.out) b.out
  let t3 (k : Nat) (h : k < 3) := { Fixture.shardOf k h with theorems := ["t1", "t2", "t3"] }
  let g0 ← write "t0.tsv" (t3 0 (by decide))
  let g1 ← write "t1.tsv" (t3 1 (by decide))
  let g2 ← write "t2.tsv" (t3 2 (by decide))
  let c ← agg [g0, g1, g2]
  check "C6 a theorem that no case breaks exits 1 and is named"
    (c.code == 1 && has c.out "UNBROKEN THEOREMS" && (lines c.out).contains "t3") c.out
  let d ← agg [f0, f2]
  check "C7 a missing shard exits 2 and prints no report"
    (d.code == 2 && d.out.isEmpty && has d.err "do not make one run") s!"exit {d.code}: {d.err}"
  let junk := tmp / "junk.tsv"
  IO.FS.writeFile junk "CASE  RESULT\n"
  let e ← agg [f0, f1, f2, junk.toString]
  check "C8 a file that is no record exits 2" (e.code == 2 && e.out.isEmpty) s!"exit {e.code}: {e.err}"
  let m ← agg [f0, f1, (tmp / "none.tsv").toString]
  check "C9 a missing file exits 2" (m.code == 2 && m.out.isEmpty) s!"exit {m.code}: {m.err}"
  let n ← agg []
  let o ← agg ["--paranoid", f0, f1, f2]
  check "C10 no record, or a flag, exits 2" (n.code == 2 && o.code == 2 && n.out.isEmpty && o.out.isEmpty)
    s!"exit {n.code} and {o.code}"
  let stale := tmp / ".lake" / "mutants" / "shard.tsv"
  IO.FS.createDirAll (tmp / ".lake" / "mutants")
  IO.FS.writeFile stale (encode (Fixture.shardOf 0))
  let j ← exec exe.toString #["--shard", "0/3"] tmp
  check "C11 a judging run deletes the shard record an earlier run left, before it stops on a missing core"
    (j.code == 2 && !(← stale.pathExists)) s!"exit {j.code}: {j.err}"

def run : IO Unit := do
  pureChecks
  let some bin := (← IO.appPath).parent | throw <| IO.userError "no folder for the test binary"
  let exe := bin / "mitos-mutants"
  unless ← exe.pathExists do throw <| IO.userError s!"no {exe}: build eval/mutants first"
  let tmp ← IO.FS.createTempDir
  try cli exe tmp finally IO.FS.removeDirAll tmp
  IO.println "aggregate-test: records read back, and three shards aggregate to the unsharded run"

end AggregateSuite

namespace RefuteSuite

open PackagesSuite (check exec has lines)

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

def suite (root exe tmp : FilePath) : IO Unit := do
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
  check "R1 a run exits 0 and first passes the unmutated resolver" (a.code == 0 &&
    (lines a.out).any (·.startsWith "control (unmutated resolver): no theorem false")) (a.out ++ a.err)
  let out := tmp / "a" / "out"
  let refute ← IO.FS.readFile (out / "unresolved_dropped" / "Refute.lean")
  check "R2 a breaks= case gets a Refute.lean for each theorem it names"
    (has refute "theorem resolve_unresolved_exact : ¬ Spec.UnresolvedExact Impl.resolve" &&
      has refute "theorem resolve_total : ¬ Spec.Total Impl.resolve") refute
  let want := (parse (← IO.FS.readFile (cases / "unresolved_dropped" / "mutant"))).toOption
  let got := (parse (← IO.FS.readFile (out / "unresolved_dropped" / "mutant"))).toOption
  check "R3 its manifest is the case's own" (want.isSome && got == want)
  let cand := (parse (← IO.FS.readFile (out / "cand_000000000001" / "mutant"))).toOption
  check "R4 a survives= candidate gets breaks= naming every theorem false at its first input"
    (cand.map (·.expect) == some (.breaks ["resolve_unresolved_exact", "resolve_total"]))
  let hints ← IO.FS.readFile (tmp / "a" / "work" / "hints.tsv")
  let hinted := (lines hints).filterMap fun l => (l.splitOn "\t").head?.filter (!·.isEmpty)
  check "R5 an Impact case, a cheat case and an ill-typed candidate go to the hint list"
    (hinted == ["impact_reversed", "cheat_hide_gap", "cand_000000000002"]) hints
  let written := (← readTree out).map (·.1)
  check "R6 it writes a folder only for a case it found a counterexample for"
    (written == ["cand_000000000001", "unresolved_dropped"]) (toString written)
  let b ← exec exe.toString (args "b") root
  check "R7 a second run writes the same folders" (b.code == 0 &&
    (← readTree out) == (← readTree (tmp / "b" / "out")))
  let before ← readTree cases
  let c ← exec exe.toString #["--out", (cases / "x").toString, (cases / "unresolved_dropped").toString] root
  check "R8 it refuses an --out inside a cases folder" (c.code == 2 && (← readTree cases) == before)
    (c.out ++ c.err)
  IO.println "refute-test: deterministic, refutes a breaks= case and a candidate, hints the rest"

def run : IO Unit := do
  let root ← IO.FS.realPath "."
  let some bin := (← IO.appPath).parent | throw <| IO.userError "no folder for the test binary"
  let exe := bin / "mitos-refute"
  unless ← exe.pathExists do throw <| IO.userError s!"no {exe}: build eval/mutants first"
  let tmp ← IO.FS.createTempDir
  try suite root exe tmp finally IO.FS.removeDirAll tmp

end RefuteSuite

namespace ImplSuite

open PackagesSuite (Ran check exec has lines copyTree copyFile)

/-- The case the suite prepares. -/
def case : String := "src_dst_swapped"

/-- An implementation module that states facts about `resolve`, as `Mitos.Impl.ResolveIndexed`
did from #1171 to #1184: a mutant of `resolve` would break them, and its case would read UNBOUND. -/
def facts : String :=
  "module\n\npublic import Mitos.Impl.Resolve\n\n@[expose] public section\n\nnamespace Mitos.Impl\n\n" ++
    "theorem resolve_nil_edges : (resolve []).edges = [] := rfl\n\n" ++
    "private theorem resolve_nil_unresolved : (resolve []).unresolved = [] := rfl\n\n" ++
    "end Mitos.Impl\n"

def factLine (name : String) : String :=
  s!"mitos-mutants: core/Mitos/Impl/Facts.lean: theorem {name} uses Mitos.Impl.resolve, which a mutant may edit"

def suite (root exe tmp : FilePath) : IO Unit := do
  let wt := tmp / "wt"
  copyTree (root / "core") (wt / "core")
  IO.FS.createDirAll (wt / "core" / ".lake")
  discard <| exec "ln" #["-s", (root / "core" / ".lake" / "packages").toString,
    (wt / "core" / ".lake" / "packages").toString] tmp
  copyFile (root / "lean-toolchain") (wt / "lean-toolchain")
  copyTree (root / "eval" / "mutants" / "cases" / case) (wt / "eval" / "mutants" / "cases" / case)
  let impl := wt / "core" / "Mitos" / "Impl" / "Facts.lean"
  IO.FS.writeFile impl facts
  let prepare (out : String) : IO Ran := exec exe.toString #["--prepare", (tmp / out).toString, case] wt
  let a ← prepare "a"
  check "I1 with a theorem about resolve in core/Mitos/Impl/, --prepare exits 2" (a.code == 2)
    s!"exit {a.code}: {a.out}{a.err}"
  check "I2 it names the theorem and the definition it uses"
    (has a.err (factLine "Mitos.Impl.resolve_nil_edges")) a.err
  check "I3 it names a private theorem too"
    (has a.err (factLine "_private.Mitos.Impl.Facts.0.Mitos.Impl.resolve_nil_unresolved")) a.err
  check "I4 it writes no workspace" (!(← (tmp / "a").pathExists))
  let proofs := wt / "core" / "Mitos" / "Proofs" / "Facts.lean"
  IO.FS.rename impl proofs
  let b ← prepare "b"
  check "I5 with the module under core/Mitos/Proofs/, --prepare exits 0" (b.code == 0)
    s!"exit {b.code}: {b.out}{b.err}"
  check "I6 it reports no written theorem that names the implementation modules"
    ((lines b.out).any (·.startsWith "implementation modules (what a hole run builds): ")) b.out
  check "I7 it writes the case's workspace, with the module"
    (← (tmp / "b" / case / "Mitos" / "Proofs" / "Facts.lean").pathExists)
  IO.println "impl-test: a theorem about resolve under core/Mitos/Impl/ stops the run; under Proofs/ it does not"

def run : IO Unit := do
  let root ← IO.FS.realPath "."
  let some bin := (← IO.appPath).parent | throw <| IO.userError "no folder for the test binary"
  let exe := bin / "mitos-mutants"
  unless ← exe.pathExists do throw <| IO.userError s!"no {exe}: build eval/mutants first"
  let tmp ← IO.FS.createTempDir
  try suite root exe tmp finally IO.FS.removeDirAll tmp

end ImplSuite

/-- The suites to run, by name, or `none` for arguments the driver does not take. -/
def select : List String → Option (List String)
  | [] => some ["packages", "gen", "aggregate", "refute", "impl"]
  | ["gen"] => some ["gen"]
  | ["packages"] => some ["packages"]
  | ["aggregate"] => some ["aggregate"]
  | ["refute"] => some ["refute"]
  | ["impl"] => some ["impl"]
  | _ => none

theorem select_takes :
    select [] = some ["packages", "gen", "aggregate", "refute", "impl"] ∧
      select ["gen"] = some ["gen"] ∧ select ["packages"] = some ["packages"] ∧
      select ["aggregate"] = some ["aggregate"] ∧ select ["refute"] = some ["refute"] ∧
      select ["impl"] = some ["impl"] := by
  decide

theorem select_refuses :
    select ["gen", "packages"] = none ∧ select ["--suite", "gen"] = none ∧ select ["x"] = none ∧
      select ["aggregate", "gen"] = none := by
  decide

end MutantsTest

open MutantsTest in
public def main (args : List String) : IO UInt32 := do
  let some names := select args
    | IO.eprintln "usage: lake --dir eval/mutants test [-- gen | -- packages | -- aggregate | -- refute | -- impl]"
      return 2
  let mut failed : List String := []
  for n in names do
    let suite :=
      if n == "gen" then GenSuite.run else if n == "aggregate" then AggregateSuite.run
      else if n == "refute" then RefuteSuite.run else if n == "impl" then ImplSuite.run
      else PackagesSuite.run
    try suite
    catch e =>
      IO.eprintln (toString e)
      failed := failed ++ [n]
  IO.println s!"mitos-mutants-test: {names.length} suite(s), {failed.length} failed {failed}"
  return if failed.isEmpty then 0 else 1
