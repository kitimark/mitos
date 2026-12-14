module

public import Lean.Data.Json
public import Mutants

/-!
The `lake test` driver of `eval/mutants/`, `testDriver` in `eval/mutants/lakefile.toml`. Run it from
the repository root: `lake --dir eval/mutants test` runs both suites, `packages` first, while the
driver holds little memory, and `-- gen` or `-- packages` runs one. It exits 0 only when every suite
it ran passed.

`gen`: `mitos-mutants --generate` writes the same candidates on a second run, a fixed `--seed` and
`--limit` pick the same subset, three shards partition the candidates, and it refuses a Proofs file
and an `--out` inside `eval/mutants/cases/`.

`packages` (P1 to P23): `mitos-mutants` reuses core's packages. It judges one case in the checkout,
then in a scratch copy of core whose lakefile requires a scratch git package that the Challenge and
a proof import. `lake update` (in the copy's core, root and `eval/mutants`, which share core's
packages) clones the packages from their URLs, and `lake build` builds core there. The second
verdict and summary must be the first's, the run must leave the copy's packages tree byte for byte
as it was and fetch nothing, and with the scratch package deleted the run must stop with exit 2
before it judges anything. Each check prints `ok   <name>`; the suite stops at its first failure.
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

/-- The suites to run, by name, or `none` for arguments the driver does not take. -/
def select : List String → Option (List String)
  | [] => some ["packages", "gen"]
  | ["gen"] => some ["gen"]
  | ["packages"] => some ["packages"]
  | _ => none

theorem select_takes :
    select [] = some ["packages", "gen"] ∧ select ["gen"] = some ["gen"] ∧
      select ["packages"] = some ["packages"] := by
  decide

theorem select_refuses :
    select ["gen", "packages"] = none ∧ select ["--suite", "gen"] = none ∧ select ["x"] = none := by
  decide

end MutantsTest

open MutantsTest in
public def main (args : List String) : IO UInt32 := do
  let some names := select args
    | IO.eprintln "usage: lake --dir eval/mutants test [-- gen | -- packages]"
      return 2
  let mut failed : List String := []
  for n in names do
    let suite := if n == "gen" then GenSuite.run else PackagesSuite.run
    try suite
    catch e =>
      IO.eprintln (toString e)
      failed := failed ++ [n]
  IO.println s!"mitos-mutants-test: {names.length} suite(s), {failed.length} failed {failed}"
  return if failed.isEmpty then 0 else 1
