module

public import Lean.Data.Json
public import MutantsTest.Support
meta import MitosGateTest.Suite
meta import MutantsTest.Support

@[expose] public section

/-!
P1 to P25: `mitos-mutants` reuses core's packages. While judging one case in the checkout,
it prepares a scratch copy of core, then judges the case there. The copy requires a scratch git
package that the Challenge, the list of theorems the runner reads and a proof import, and the proof
runs a command of that package which appends to one of the package's files. `lake update` (in the copy's core, root and
`eval/mutants`, which share core's packages) clones the packages from their URLs. `lake build`
builds core there. The second verdict and summary must match the first. The run must leave the
copy's packages tree byte for byte as it was, though that command tried to write in it, and fetch
nothing. With the scratch package deleted,
the run must stop with exit 2 before it judges anything. The suite stops at its first failed check.
-/

namespace MutantsTest.Suite.Packages

open MitosGateTest
open System (FilePath)

/-- The case that every run judges. -/
def case : String := "src_dst_swapped"

/-- What `mitos-mutants` prints when a package that core's manifest lists is not on disk. -/
def missing : String := "core's packages are not resolved: run cd core && lake build first"

def mountLine (l : String) : Bool := l == "packages: read-only mount"

/-- The scratch package. Its command `toy_write` appends to the package's file `.lake/probe`
while the module that holds it elaborates, and reports whether it could. -/
def toySource : String := "module

public meta import Lean

public def toy : Nat := 0

open Lean Elab Command in
public meta def toyWrite : CommandElabM Unit := do
  let file : System.FilePath := \".lake/packages/toypkg/.lake/probe\"
  let write : IO Unit := IO.FS.withFile file .append fun h => do h.putStr \"x\"; h.flush
  match ← write.toBaseIO with
  | .ok () => logInfo \"toy_write: written\"
  | .error e => logInfo m!\"toy_write: refused: {toString e}\"

syntax (name := toyWriteCmd) \"toy_write\" : command

@[command_elab toyWriteCmd] public meta def elabToyWrite : Lean.Elab.Command.CommandElab :=
  fun _ => toyWrite
"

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
    (extra : Array (String × Option String) := #[]) : CheckM String := do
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

/-- Give the copy the packages that core's build in the checkout resolved and built, so that `lake`
in the copy replays them instead of building Mathlib again. This is a copy of the bytes, never a link,
because the copy's build may write in its packages (P25). -/
def seedPackages (root wt : FilePath) : IO Unit := do
  let built := root / "core" / ".lake" / "packages"
  unless ← built.isDir do return
  let r ← exec "cp" #["-a", "--reflink=auto", built.toString,
    (wt / "core" / ".lake" / "packages").toString] root
  unless r.code == 0 do throw <| IO.userError s!"copying core's packages exit {r.code}: {r.err}"

def prepareCopy (root tmp : FilePath) : CheckM FilePath := do
  let toy := tmp / "toy"
  IO.FS.createDirAll toy
  discard <| git tmp #["init", "-q", "-b", "main", "toy"]
  IO.FS.writeFile (toy / "ToyPkg.lean") toySource
  IO.FS.writeFile (toy / "lakefile.toml") "name = \"toypkg\"\n\n[[lean_lib]]\nname = \"ToyPkg\"\n"
  copyFile (root / "lean-toolchain") (toy / "lean-toolchain")
  discard <| git toy #["add", "ToyPkg.lean", "lakefile.toml", "lean-toolchain"]
  discard <| git toy #["-c", "user.email=packages-test@mitos.local", "-c", "user.name=packages-test",
    "-c", "maintenance.auto=false", "-c", "gc.auto=0", "commit", "-q", "-m", "toy"]
  let rev := (← git toy #["rev-parse", "HEAD"]).trimAscii.toString
  let wt := tmp / "wt"
  copyTree (root / "core") (wt / "core")
  IO.FS.createDirAll (wt / "core" / ".lake")
  seedPackages root wt
  for f in ["lean-toolchain", "lakefile.toml", "lake-manifest.json",
      "eval/mutants/lean-toolchain", "eval/mutants/lakefile.toml", "eval/mutants/lake-manifest.json"] do
    copyFile (root / f) (wt / f)
  copyTree (root / "eval" / "mutants" / "cases" / case) (wt / "eval" / "mutants" / "cases" / case)
  let h ← IO.FS.Handle.mk (wt / "core" / "lakefile.toml") .append
  h.putStr s!"\n[[require]]\nname = \"toypkg\"\ngit = \"{toy}\"\nrev = \"{rev}\"\n"
  h.flush
  insertImport (wt / "core" / "Mitos" / "Core" / "Spec" / "Rules" / "Obligation.lean") "public import Mitos.Core.Spec.Rules\n"
  insertImport (wt / "core" / "Mitos" / "Proofs" / "Rules" / "Impact.lean") "public import Mitos.Impl.Rules.Impact\n"
  let impact := wt / "core" / "Mitos" / "Proofs" / "Rules" / "Impact.lean"
  IO.FS.writeFile impact ((← IO.FS.readFile impact) ++ "\ntoy_write\n")
  let noHook := #[("MATHLIB_NO_CACHE_ON_UPDATE", some "1")]
  for (n, d, w) in [(5, wt / "core", "core"), (7, wt, "root"),
      (9, wt / "eval" / "mutants", "eval/mutants")] do
    let log ← lake s!"P{n} lake update in the copy's {w} exits 0" d #["update"] noHook
    check s!"P{n + 1} lake update in the copy's {w} runs no Mathlib cache hook" (!has log "cache get") log
  discard <| lake "P11 lake build in the copy's core exits 0" (wt / "core") #["build"]
  return wt

/-- What the run in the copy showed, and the state of the copy's packages around it. -/
structure CopyRun where
  wt      : FilePath
  hasToy  : Bool
  probed  : Bool
  before  : String
  ran     : Ran
  after   : String

def runCopy (root tmp : FilePath) (judge : FilePath → IO Ran) : CheckM CopyRun := do
  let wt ← prepareCopy root tmp
  let pkgs := wt / "core" / ".lake" / "packages"
  let hasToy ← (pkgs / "toypkg").isDir
  let probed ← (pkgs / "toypkg" / ".lake" / "probe").pathExists
  let before ← treeHash pkgs
  let logs := wt / ".lake" / "mutants"
  if ← logs.isDir then IO.FS.removeDirAll logs
  let ran ← judge wt
  return { wt, hasToy, probed, before, ran, after := ← treeHash pkgs }

def checks (root exe tmp : FilePath) : CheckM Unit := do
  let judge (cwd : FilePath) : IO Ran := exec exe.toString #["--jobs", "4", case] cwd
  -- The checkout writes its own logs. The copy reads sources and copies the packages, then has its
  -- own packages and build tree, so the two runs overlap. Collect the copy's checks and error as data so
  -- we always join the checkout task before cleanup, and record the checks in their original order.
  let checkout ← IO.asTask (judge root) .dedicated
  let log ← IO.mkRef #[]
  let copied ← (ReaderT.run (runCopy root tmp judge) log).toBaseIO
  let plain ← IO.ofExcept (← IO.wait checkout)
  check "P1 the run in the checkout exits 0" (plain.code == 0) s!"exit {plain.code}: {plain.err}"
  check "P2 the run in the checkout prints its report" (!plain.out.isEmpty)
  let errLines := (lines plain.err).filter (!·.isEmpty)
  if ← listsPackages (root / "core" / "lake-manifest.json") then
    check "P3 core lists packages, and the run's standard error is one packages line"
      (errLines.length == 1 && errLines.all mountLine) plain.err
  else
    check "P3 core lists no packages, and the run's standard error is empty" plain.err.isEmpty plain.err
  let first := verdict plain.out
  check s!"P4 the run in the checkout has a verdict for {case}" (!first.isEmpty) plain.out
  let prepared ← log.get
  modify (· ++ prepared)
  let { wt, hasToy, probed, before, ran := with_, after } ← IO.ofExcept copied
  let pkgs := wt / "core" / ".lake" / "packages"
  let logs := wt / ".lake" / "mutants"
  check "P12 the scratch package is in the copy's core/.lake/packages" hasToy
  -- `lake build` in the copy's core has the packages writable, so there `toy_write` works.
  check "P25 the scratch package's command writes in a package that is writable"
    probed
  check "P13 the run in the copy exits 0" (with_.code == 0) s!"exit {with_.code}: {with_.err}"
  check "P14 the run leaves the copy's core/.lake/packages as it was" (before == after)
    s!"{before} -> {after}"
  let control ← IO.FS.readFile (logs / "control.log")
  check "P24 code that the comparator builds tries to write in a package, and cannot"
    (has control "toy_write: refused" &&
      !has control "toy_write: written") control
  let second := verdict with_.out
  check s!"P15 the copy's verdict for {case} is the checkout's, {first}" (second == first) second
  check "P16 the copy's summary line is the checkout's, but for the time"
    (!(summary plain.out).isEmpty && summary with_.out == summary plain.out)
    s!"{summary with_.out}, wanted {summary plain.out}"
  check "P17 the control is accepted in the copy"
    (has with_.out "control (unmutated core, approved Challenge and proofs): ACCEPTED") with_.out
  check "P18 the run in the copy prints a packages line" ((lines with_.err).any mountLine) with_.err
  let fetched ← fetchLogs logs
  check "P19 no log of the run in the copy shows a fetch" fetched.isEmpty (", ".intercalate fetched)
  IO.FS.removeDirAll (pkgs / "toypkg")
  if ← logs.isDir then IO.FS.removeDirAll logs
  let miss ← judge wt
  check "P20 with the scratch package deleted, the run exits 2" (miss.code == 2) s!"exit {miss.code}"
  check "P21 it says that core's packages are not resolved" (miss.err == missing ++ "\n") miss.err.quote
  check "P22 it starts no run" (!(← (logs / "challenge.log").pathExists))
  check "P23 it writes nothing on standard output" miss.out.isEmpty miss.out

def run (ctx : Context) : CheckM Unit := do
  let root ← IO.FS.realPath ctx.root
  let exe ← program "mitos-mutants"
  IO.FS.withTempDir (checks root exe)

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MutantsTest.Suite.Packages
