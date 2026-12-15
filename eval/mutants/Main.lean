module

public import Lean.Data.Json
public import MitosGate.Parallel
public import Mutants

@[expose] public section

open Mutants Lean

def usage : String := "usage: mitos-mutants [--paranoid] [--keep] [--jobs N] [--shard I/N] [<case>...]
       mitos-mutants --prepare <dir> [<case>...]
       mitos-mutants --generate <file> [--seed N] [--shard I/N] [--limit K] [--out <dir>]
       mitos-mutants --aggregate <record>...
       mitos-mutants --cases-dir <dir> [...]
  Run from the repository root. Lints each case's Lean text, then judges every case in
  eval/mutants/cases/, or the named ones, with the sandboxed lake comparator. --paranoid also runs
  the external kernels. --keep keeps the workspaces. Logs go to .lake/mutants/. Exit 0: every case
  as expected and, when no case is named and no --shard is given, every Challenge theorem broken by a
  refuted case; 1: not;
  2: could not run.
  --jobs N judges up to N cases at once (default 1). Each case runs up to three lake comparator
  builds, so N is the number of heavy builds at once. The lint and the case lines stay in input
  order whatever N is; an exception inside one case's judging marks that case INVALID and the rest
  still run.
  --shard I/N judges the cases at the positions I mod N of the sorted case list: the N shards
  together judge every case once. A shard has no say on whether every Challenge theorem is broken,
  so it skips that check, and it writes what it judged to the shard record .lake/mutants/shard.tsv.
  It cannot be combined with named cases, and it refuses an empty share. Every judging run first
  deletes the shard record that an earlier run left.
  --aggregate <record>... reads the shard records of the N shards of one run, in any order. When
  they are one record per shard, each judged its share of the same case list with the same
  Challenge theorems and flags, it prints the case lines, in case-list order, and the report of the
  unsharded run, the check that every Challenge theorem is broken included, and exits as that run
  does, 0 or 1. Its time is the slowest shard's. Exit 2 when the records are not such a set.
  --generate writes candidate cases for one implementation file, Mitos/Impl/*.lean, to <dir>
  (default .lake/mutants-gen/), never to eval/mutants/cases/. Each is a folder with a mutant file
  that expects survives=unjudged, so nothing it writes is a verdict. The same file and flags give
  the same folders. --seed N and --limit K keep the first K by a hash of the seed and the id,
  --shard I/N keeps the ids at the positions I mod N of that order (before --limit). It reports which current cases a candidate
  reproduces. Judge the candidates with --cases-dir <dir> <id>...: an ill-typed one reads UNBOUND.
  --cases-dir <dir> reads the cases from <dir> in place of eval/mutants/cases/. Name the cases when
  you do: a whole-folder run also wants every Challenge theorem broken by a refuted case, so a folder
  of generated candidates exits 1. A candidate the comparator still accepts prints as a known gap.
  --prepare writes the workspaces of every case, or of the named ones, to <dir>/<case>/
  (approved run, and refutation run for breaks=) and <dir>/<case>.holes/ (hole run), and judges
  nothing; it writes none for a case the lint refuses. Exit 1 when a case does not prepare, when
  the lint refuses a case whose manifest has no rejects=lint or does not refuse one whose manifest
  has it, or, when no case is named and no --shard is given, when no case with breaks= and no rejects= names a Challenge
  theorem.
  REFUSED BY LINT: the case's Lean text holds code that runs or declares syntax while Lean
  elaborates it, imports a module outside the approved core and the implementation, declares,
  enters or opens a name outside the namespaces it may use, changes an edited file's header, or
  adds, moves or removes a `module`, `prelude`, `public`, `meta` or `all`.
  UNBOUND: the mutant's implementation alone does not build the approved definition holes.
  Before anything else, it builds the approved Challenge and compares what Lean declares in it
  and how Lean's parser reads it with what its line reader read, and it builds every Challenge it
  will generate for the cases and compares what Lean declares in each with what it must state; any
  difference stops it (exit 2). It also stops (exit 2) when a theorem written in a module under
  core/Mitos/Impl/ names a constant of those modules: a mutant of that constant would break it and
  read UNBOUND. Such facts go under core/Mitos/Proofs/, which no hole run builds."

structure Config where
  paranoid : Bool := false
  keep     : Bool := false
  prepare  : Option System.FilePath := none
  cases    : List String := []
  generate : Option String := none
  seed     : Nat := 0
  shard    : Option MitosGate.IndexMod.Shard := none
  jobs     : Nat := 1
  limit    : Option Nat := none
  out      : System.FilePath := ".lake/mutants-gen"
  casesDir : System.FilePath := "eval/mutants/cases"

def parseArgs : List String → Config → Except String Config
  | [], c => .ok c
  | "--paranoid" :: rest, c => parseArgs rest { c with paranoid := true }
  | "--keep" :: rest, c => parseArgs rest { c with keep := true }
  | "--prepare" :: d :: rest, c => parseArgs rest { c with prepare := some d }
  | "--generate" :: f :: rest, c => parseArgs rest { c with generate := some f }
  | "--cases-dir" :: d :: rest, c => parseArgs rest { c with casesDir := d }
  | "--out" :: d :: rest, c => parseArgs rest { c with out := d }
  | "--seed" :: n :: rest, c =>
    match n.toNat? with
    | some v => parseArgs rest { c with seed := v }
    | none => .error s!"--seed takes a number, not {n}"
  | "--limit" :: n :: rest, c =>
    match n.toNat? with
    | some v => parseArgs rest { c with limit := some v }
    | none => .error s!"--limit takes a number, not {n}"
  | "--jobs" :: n :: rest, c =>
    match n.toNat? with
    | some v => if 0 < v then parseArgs rest { c with jobs := v } else .error "--jobs takes a positive number"
    | none => .error s!"--jobs takes a number, not {n}"
  | "--shard" :: sh :: rest, c =>
    match MitosGate.IndexMod.Shard.parse sh with
    | some s => parseArgs rest { c with shard := some s }
    | none => .error s!"--shard takes I/N with I < N, not {sh}"
  | a :: rest, c =>
    if a.startsWith "-" then .error s!"unknown option {a}" else parseArgs rest { c with cases := c.cases ++ [a] }

def clean (s : String) : String :=
  String.join <| s.toList.map fun c =>
    let n := c.toNat
    if n < 0x20 || (0x7F ≤ n && n ≤ 0x9F) || (0x200B ≤ n && n ≤ 0x200F) || (0x2028 ≤ n && n ≤ 0x202E) ||
        (0x2066 ≤ n && n ≤ 0x2069) || n == 0xFEFF || c == '\\' then
      s!"\\u\{{String.ofList (Nat.toDigits 16 n)}}"
    else c.toString

def inPackage (dirName : String) (names : List String) (path : String) : Bool :=
  names.any fun n =>
    let dir := ((dirName : System.FilePath) / n).toString
    path == dir || (dir ++ System.FilePath.pathSeparator.toString).isPrefixOf path

def sourcesOnly (dirName : String) (names : List String) (files : List (String × String)) :
    List (String × String) :=
  files.filter fun (path, _) => !inPackage dirName names path

theorem inPackage_iff (dirName : String) (names : List String) (path : String) :
    inPackage dirName names path = true ↔
      ∃ n, n ∈ names ∧
        (path = ((dirName : System.FilePath) / n).toString ∨
          (((dirName : System.FilePath) / n).toString ++
              System.FilePath.pathSeparator.toString).isPrefixOf path = true) := by
  simp only [inPackage, List.any_eq_true, Bool.or_eq_true_iff, beq_iff_eq]

theorem sourcesOnly_excludes {dirName : String} {names : List String}
    {files : List (String × String)} {path body : String}
    (h : inPackage dirName names path = true) :
    (path, body) ∉ sourcesOnly dirName names files := by
  simp [sourcesOnly, List.mem_filter, h]

theorem sourcesOnly_keeps {dirName : String} {names : List String}
    {files : List (String × String)} {path body : String}
    (hmem : (path, body) ∈ files) (h : inPackage dirName names path = false) :
    (path, body) ∈ sourcesOnly dirName names files := by
  simp [sourcesOnly, List.mem_filter, hmem, h]

def coreFiles (core : System.FilePath) (skip : List String := []) : IO (List (String × String)) := do
  let paths ← core.walkDir fun p => do
    if p.fileName == some ".lake" then return false
    let rel := if p.toString.length ≤ core.toString.length then ""
      else (p.toString.drop (core.toString.length + 1)).toString
    return !(skip.any fun dir => rel == dir || (dir ++ System.FilePath.pathSeparator.toString).isPrefixOf rel)
  let mut out := #[]
  for p in paths do
    if ← p.isDir then continue
    let rel := (p.toString.drop (core.toString.length + 1)).toString
    out := out.push (rel, ← IO.FS.readFile p)
  return (out.qsort (·.1 < ·.1)).toList

def readPackageSpec (manifest : Json) : Except String (Option (String × List String)) := do
  let arr ← match manifest.getObjVal? "packages" with
    | .ok (.arr a) => pure a
    | .ok _ => throw "packages is not an array"
    | .error _ => pure (#[] : Array Json)
  if arr.isEmpty then return none
  let dirName ← match manifest.getObjVal? "packagesDir" with
    | .ok (.str s) => pure s
    | .ok _ => throw "packagesDir is not a string"
    | .error _ => pure ".lake/packages"
  let p : System.FilePath := dirName
  let comps := p.components.filter fun c => c != "." && !c.isEmpty
  if p.isAbsolute || comps.isEmpty || comps.any (· == "..") then
    throw "packagesDir must be a relative path inside the workspace"
  let mut names : Array String := #[]
  for p in arr do
    match p.getObjValAs? String "name" with
    | .ok n => names := names.push n
    | .error _ => throw "a package has no string name"
  return some (dirName, names.toList)

private def specOf (s : String) : Except String (Option (String × List String)) := do
  readPackageSpec (← Json.parse s)

private def specNone (s : String) : Bool :=
  match specOf s with | .ok none => true | _ => false

private def specSome (s dir : String) (names : List String) : Bool :=
  match specOf s with | .ok (some p) => p.1 == dir && p.2 == names | _ => false

private def specBad (s : String) : Bool :=
  match specOf s with | .error _ => true | .ok _ => false

#guard specNone "{}"
#guard specNone "{\"packages\":[]}"
#guard specNone "{\"packagesDir\":\".lake/packages\",\"packages\":[]}"
#guard specSome "{\"packages\":[{\"name\":\"batteries\"}]}" ".lake/packages" ["batteries"]
#guard specSome "{\"packagesDir\":\"deps\",\"packages\":[{\"name\":\"a\"}]}" "deps" ["a"]
#guard specBad "{\"packagesDir\":\"/opt/pkgs\",\"packages\":[{\"name\":\"a\"},{\"name\":\"b\"}]}"
#guard specBad "{\"packagesDir\":\"..\",\"packages\":[{\"name\":\"a\"}]}"
#guard specBad "{\"packagesDir\":\"../x\",\"packages\":[{\"name\":\"a\"}]}"
#guard specBad "{\"packagesDir\":\"\",\"packages\":[{\"name\":\"a\"}]}"
#guard specBad "{\"packagesDir\":\".\",\"packages\":[{\"name\":\"a\"}]}"
#guard specBad "{\"packages\":[{}]}"
#guard specBad "{\"packages\":1}"

def pathTop (p : System.FilePath) : Option String :=
  (p.components.filter fun c => c != "." && !c.isEmpty).head?

def overlapsSources (rel : System.FilePath) (files : List (String × String)) : Bool :=
  match pathTop rel with
  | none => true
  | some top => files.any fun (path, _) => pathTop path == some top

#guard overlapsSources ".lake/packages" [("Mitos/Core.lean", "")] == false
#guard overlapsSources "deps" [("Challenge/Resolver.lean", "")] == false
#guard overlapsSources "Mitos" [] == false
#guard overlapsSources "Mitos" [("Mitos/Core.lean", "")]
#guard overlapsSources "Mitos/Proofs" [("Mitos/Core.lean", "")]
#guard overlapsSources "lakefile.toml" [("lakefile.toml", "")]
#guard inPackage "deps" ["batteries"] "deps/batteries/Foo.lean"
#guard inPackage "deps" ["batteries"] "deps/Extra.lean" == false
#guard inPackage "deps" ["batteries"] "deps/batteries-extra/Foo.lean" == false
#guard overlapsSources "deps" (sourcesOnly "deps" ["batteries"] [("deps/batteries/Foo.lean", "")]) == false
#guard overlapsSources "deps" (sourcesOnly "deps" ["batteries"]
  [("deps/batteries/Foo.lean", ""), ("deps/Extra.lean", "")])

def packagesMissing : String :=
  "core's packages are not resolved: run cd core && lake build first"

structure ResolvedPackages where
  dir   : System.FilePath
  rel   : System.FilePath
  names : List String

inductive PackageLink where
  | symlink
  | hardlink
  | copy
  deriving DecidableEq

def PackageLink.name : PackageLink → String
  | .symlink => "symlink"
  | .hardlink => "hardlink"
  | .copy => "copy"

structure PackageReuse where
  packages : ResolvedPackages
  link     : PackageLink

def resolvedPackages (core : System.FilePath) : ExceptT String IO (Option ResolvedPackages) := do
  let text ← IO.FS.readFile (core / "lake-manifest.json")
  let json ← match Json.parse text with
    | .ok j => pure j
    | .error e => throw s!"core/lake-manifest.json: {e}"
  let spec ← match readPackageSpec json with
    | .ok s => pure s
    | .error e => throw s!"core/lake-manifest.json: {e}"
  let some (dirName, names) := spec | return none
  let rel : System.FilePath := dirName
  let dir := core / rel
  for n in names do
    unless ← (dir / n).isDir do throw packagesMissing
  return some { dir, rel, names }

def clearPackagesLink (dest : System.FilePath) : IO Unit := do
  try
    do
      let info ← dest.symlinkMetadata
      if info.type == .symlink then IO.FS.removeFile dest else IO.FS.removeDirAll dest
  catch
    | .noFileOrDirectory .. => pure ()
    | e => throw e

def placePackages (workspace : System.FilePath) (reuse : PackageReuse)
    (files : List (String × String) := []) : IO Bool := do
  if overlapsSources reuse.packages.rel files then return false
  let dest := workspace / reuse.packages.rel
  IO.FS.createDirAll (workspace / ".lake")
  if let some parent := dest.parent then IO.FS.createDirAll parent
  clearPackagesLink dest
  let src ← IO.FS.realPath reuse.packages.dir
  let out ← match reuse.link with
    | .symlink => IO.Process.output { cmd := "ln", args := #["-s", src.toString, dest.toString] }
    | .hardlink => IO.Process.output { cmd := "cp", args := #["-al", src.toString, dest.toString] }
    | .copy => IO.Process.output { cmd := "cp", args := #["-a", src.toString, dest.toString] }
  return out.exitCode == 0

def sandboxSees (dir rel : System.FilePath) (names : List String) : IO Bool := do
  let out ← IO.Process.output {
    cmd := "bwrap"
    args := #[
      "--ro-bind", "/", "/",
      "--tmpfs", "/home", "--tmpfs", "/root", "--tmpfs", "/run/user", "--tmpfs", "/tmp",
      "--tmpfs", "/run", "--tmpfs", "/var",
      "--dir", "/tmp/home", "--dev", "/dev", "--proc", "/proc", "--clearenv",
      "--ro-bind", dir.toString, dir.toString,
      "--bind", (dir / ".lake").toString, (dir / ".lake").toString,
      "--setenv", "PATH", "/usr/bin:/bin",
      "--unshare-all", "--die-with-parent",
      "--chdir", dir.toString,
      "--", "/bin/sh", "-c",
      "rel=$1; shift; for n; do test -d \"$rel/$n\" || exit 1; done", "sh", rel.toString
    ] ++ names.toArray
  }
  return out.exitCode == 0

def fileSha (p : System.FilePath) : IO (Option String) := do
  let out ← IO.Process.output { cmd := "sha256sum", args := #[p.toString] }
  if out.exitCode != 0 then return none
  match (out.stdout.splitOn " ").head? with
  | some s => return if s.isEmpty then none else some s
  | none => return none

def gitIndexMoves (pkg : System.FilePath) : IO (Option Bool) := do
  let idx := pkg / ".git" / "index"
  unless ← idx.pathExists do return some false
  let tmp ← IO.FS.createTempDir
  try
    let bak := tmp / "index"
    let some h1 ← fileSha idx | return none
    let copied ← IO.Process.output { cmd := "cp", args := #["-a", idx.toString, bak.toString] }
    if copied.exitCode != 0 then return none
    let status ← IO.Process.output {
      cmd := "env"
      args := #[s!"GIT_INDEX_FILE={bak}", "git", "-C", pkg.toString, "status", "--porcelain"]
    }
    if status.exitCode != 0 then return none
    let some h2 ← fileSha bak | return none
    return some (h1 != h2)
  finally
    IO.FS.removeDirAll tmp

def symlinkWrites (pkgs : ResolvedPackages) : IO Bool := do
  for n in pkgs.names do
    match ← gitIndexMoves (pkgs.dir / n) with
    | some false => pure ()
    | some true | none => return true
  return false

def chooseLink (pkgs : ResolvedPackages) : ExceptT String IO PackageLink := do
  for m in [PackageLink.symlink, .hardlink, .copy] do
    let dir ← IO.FS.createTempDir
    try
      let placed ← placePackages dir { packages := pkgs, link := m }
      if placed && (← sandboxSees dir pkgs.rel pkgs.names) then
        let writes ← if m == .symlink then symlinkWrites pkgs else pure false
        if !writes then return m
    finally
      IO.FS.removeDirAll dir
  throw "could not reuse core's packages"

def prepareReuse (core : System.FilePath) : ExceptT String IO (Option PackageReuse) := do
  let some pkgs ← resolvedPackages core | return none
  return some { packages := pkgs, link := ← chooseLink pkgs }

def searchPath (dir : System.FilePath) (reuse : Option PackageReuse) : List System.FilePath :=
  let built := dir / ".lake" / "build" / "lib" / "lean"
  match reuse with
  | none => [built]
  | some r =>
    built :: r.packages.names.map fun (n : String) =>
      dir / r.packages.rel / (n : System.FilePath) / ".lake" / "build" / "lib" / "lean"

/-- Runs `lake comparator` in a fresh workspace of `files`. A kept workspace is recorded in `kept`
instead of printed, so that runs in parallel print their lines in order, from one place. -/
def judge (cfg : Config) (toolchain : String) (files : List (String × String))
    (config : Option String) (log : System.FilePath) (reuse : Option PackageReuse)
    (kept : IO.Ref (List String)) : IO Run := do
  let dir ← IO.FS.createTempDir
  try
    IO.FS.writeFile (dir / "lean-toolchain") toolchain
    for (rel, txt) in files do
      if let some p := (dir / rel).parent then IO.FS.createDirAll p
      IO.FS.writeFile (dir / rel) txt
    if let some r := reuse then
      unless ← placePackages dir r files do
        IO.FS.writeFile log "could not reuse core's packages"
        return .failed
    let args := #["comparator"] ++ (config.map (#[s!"--config={·}"])).getD #[] ++
      (if cfg.paranoid then #["--paranoid"] else #[])
    (← IO.getStdout).flush
    let out ← IO.Process.output { cmd := "lake", args, cwd := dir }
    let text := out.stdout ++ out.stderr
    IO.FS.writeFile log s!"$ lake {" ".intercalate args.toList}\nexit {out.exitCode}\n{text}"
    return Run.ofExit out.exitCode text
  catch e =>
    IO.FS.writeFile log s!"could not run lake comparator: {e}"
    return .failed
  finally
    if cfg.keep then kept.modify (· ++ [s!"  (workspace kept: {dir})"]) else IO.FS.removeDirAll dir

structure Approved where
  toolchain  : String
  files      : List (String × String)
  config     : Json
  chalModule : String
  challenge  : List Line
  theorems   : List String
  defs       : List String
  impls      : List String
  checked    : List String := []

def strs (xs : List String) : Json := Json.arr (xs.toArray.map Json.str)

def holesConfig (a : Approved) : String :=
  ((a.config.setObjVal! "solution_module" (.str "Mitos.Proofs.Holes")).setObjVal!
    "theorem_names" (strs [])).pretty

def refutationConfig (a : Approved) (ts : List String) : String :=
  let names := Output.refutationNames a.defs ts
  ((((a.config.setObjVal! "challenge_module" (.str "Challenge.Mutant")).setObjVal!
    "solution_module" (.str "Mitos.Proofs.Refute")).setObjVal! "theorem_names" (strs names)).setObjVal!
    "definition_names" (strs [])).pretty

def generated : List String :=
  ["Challenge/Mutant.lean", "Mitos/Proofs/Holes.lean", "Mitos/Proofs/Refute.lean",
    "Mitos/Proofs/RefuteCase.lean", "holes.json", "mutant.json"]

structure Prepared where
  mutant     : Mutant
  lint       : List String
  holes      : List (String × String)
  approved   : List (String × String)
  refutation : Option (List (String × String))

def lintCase (env : Environment) (m : Mutant) (approved files : List (String × String))
    (refute : Option String) (defs : List String) :
    ExceptT String IO (List String × Option CaseModule) := do
  let mut found := #[]
  for e in m.edits do
    for w in Lint.replaceProblems e.replace do
      found := found.push s!"mutant: replace= in {e.file}: {w}"
  for (p, kind?) in Lint.targets m do
    let some k := kind? | throw s!"{p}: edited file is outside the Impl and Proofs import layers"
    let some txt := files.lookup p | throw s!"{p}: no such file in core/"
    let some orig := approved.lookup p | throw s!"{p}: no such file in core/"
    let allowed := Lint.Allowed.ofApproved (← Lint.read env orig)
    found := found ++ (← Lint.check env k allowed s!"core/{p} (edited)" txt)
  match refute with
  | none => return (found.toList, none)
  | some src =>
    match ← CaseModule.check env defs src with
    | .ok c => return (found.toList, some c)
    | .error ps => return (found.toList ++ ps, none)

def prepare (env : Environment) (a : Approved) (casesDir : System.FilePath) (name : String) :
    ExceptT String IO Prepared := do
  let dir := casesDir / name
  unless ← dir.isDir do throw "no such case directory"
  unless ← (dir / "mutant").pathExists do throw "no mutant file"
  let m ← match parse (← IO.FS.readFile (dir / "mutant")) with
    | .ok m => pure m
    | .error e => throw s!"mutant: {e}"
  let wants := match m.expect with
    | .breaks _ => ["Refute.lean", "mutant"]
    | .survives _ => ["mutant"]
  let have_ := ((← dir.readDir).map (·.fileName)).qsort (· < ·) |>.toList
  if have_ != wants then throw s!"holds {have_}, expected {wants}"
  if let some g := generated.find? fun g => a.files.any (·.1 == g) then
    throw s!"core/{g} exists; the runner writes that path"
  let files ← match applyEdits a.files m.edits with
    | .ok fs => pure fs
    | .error e => throw e
  let refuteSrc ← match m.expect with
    | .breaks _ => some <$> IO.FS.readFile (dir / "Refute.lean")
    | .survives _ => pure none
  let (lint, case?) ← lintCase env m a.files files refuteSrc a.defs
  let core ← match holeCore a.files m with
    | .ok fs => pure fs
    | .error e => throw e
  let holes := core ++ [("Mitos/Proofs/Holes.lean", holesSolution (core.map (·.1))),
    ("holes.json", holesConfig a)]
  let checked (g : Except String Output.Gen) : ExceptT String IO String := do
    let g ← match g with
      | .ok g => pure g
      | .error e => throw e
    unless a.checked.contains g.text do throw s!"{g.what} was not checked as Lean builds it"
    return g.text
  match m.expect with
  | .survives _ => return { mutant := m, lint, holes, approved := files, refutation := none }
  | .breaks ts =>
    let chal ← checked (Output.refutationGen a.impls a.defs a.challenge ts)
    let refutation := case?.map fun c =>
      [("Challenge/Mutant.lean", chal), ("Mitos/Proofs/RefuteCase.lean", c.text),
        ("Mitos/Proofs/Refute.lean", refutationSolution a.defs), ("mutant.json", refutationConfig a ts)]
    return { mutant := m, lint, holes, approved := files, refutation }

def caseLogs (logDir : System.FilePath) (name : String) : List System.FilePath :=
  ["refutation", "approved", "holes"].map fun s => logDir / s!"{name}.{s}.log"

def removeLogs (logDir : System.FilePath) (name : String) : IO Unit := do
  for log in caseLogs logDir name do
    if ← log.pathExists then IO.FS.removeFile log

/-- What judging one case produced: the verdict, the milliseconds it took, and the workspaces it
kept. -/
structure CaseRun where
  judged : Judged
  ms     : Nat
  kept   : List String

/-- Judges one prepared case: the comparator on the holes, the approved and the refutation
workspaces. The lint and the preparation are done before, in input order, because they read the
shared Lean environment. -/
def judgeCase (cfg : Config) (a : Approved) (logDir : System.FilePath)
    (reuse : Option PackageReuse) (name : String) (prepared : Except String Prepared) :
    IO CaseRun := do
  let t0 ← IO.monoMsNow
  let kept ← IO.mkRef []
  let judged ← match prepared with
    | .error e => pure (Judged.invalid e)
    | .ok p => do
      let ran := Judged.ran p.mutant.expect p.mutant.rejects
      if !p.lint.isEmpty then pure (ran { lint := p.lint }) else do
        let holes ← judge cfg a.toolchain p.holes (some "holes.json")
          (logDir / s!"{name}.holes.log") reuse kept
        if holes != .accepted then pure (ran { holes }) else do
          let approved ← judge cfg a.toolchain p.approved none
            (logDir / s!"{name}.approved.log") reuse kept
          match approved with
          | .accepted => pure (ran { holes, approved })
          | .rejected =>
            match p.refutation with
            | none => pure (ran { holes, approved })
            | some extra =>
              let refutation ← judge cfg a.toolchain (p.approved ++ extra) (some "mutant.json")
                (logDir / s!"{name}.refutation.log") reuse kept
              pure (ran { holes, approved, refutation })
          | .failed => pure (ran { holes, approved })
  return { judged, ms := (← IO.monoMsNow) - t0, kept := ← kept.get }

def writeFiles (toolchain : String) (dir : System.FilePath) (files : List (String × String))
    (reuse : Option PackageReuse) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "lean-toolchain") toolchain
  for (rel, txt) in files do
    if let some d := (dir / rel).parent then IO.FS.createDirAll d
    IO.FS.writeFile (dir / rel) txt
  if let some r := reuse then
    unless ← placePackages dir r files do
      throw <| IO.userError "could not reuse core's packages"

def generatedFor (a : Approved) (casesDir : System.FilePath) (cases : List String) :
    IO (List Output.Gen) := do
  let add (gs : Array Output.Gen) : Except String Output.Gen → Array Output.Gen
    | .ok g => if gs.any (·.text == g.text) then gs else gs.push g
    | .error _ => gs
  let mut gens : Array Output.Gen := #[]
  for name in cases do
    let src ← try some <$> IO.FS.readFile (casesDir / name / "mutant") catch _ => pure none
    if let some (.ok m) := src.map parse then
      if let .breaks ts := m.expect then
        gens := add gens (Output.refutationGen a.impls a.defs a.challenge ts)
  return gens.toList

structure Checked where
  decls    : Nat
  commands : Nat
  gens     : Nat
  /-- How many constants the implementation modules declare, and the facts among them
  (`ImplFacts.facts`), as messages. -/
  impl     : Nat × List String := (0, [])

class Detach (α : Type) where
  detach : α → α

def detachFromRegions (s : String) : String := String.ofList s.toList

instance : Detach String := ⟨detachFromRegions⟩
instance : Detach Unit := ⟨fun _ => ()⟩
instance : Detach Nat := ⟨fun n => n.repr.toNat!⟩
instance {α β : Type} [Detach α] [Detach β] : Detach (α × β) :=
  ⟨fun (a, b) => (Detach.detach a, Detach.detach b)⟩
instance {α : Type} [Detach α] : Detach (List α) := ⟨fun l => l.map Detach.detach⟩

def resetFindOLeanCache : IO Unit := do
  let sp ← searchPathRef.get
  searchPathRef.set (sp ++ [System.FilePath.mk "/nonexistent/mitos-mutants"])
  try discard <| findOLean `Init
  catch e => throw <| IO.userError s!"cannot reset findOLean's cache before freeing an import: {e}"
  finally searchPathRef.set sp

unsafe def withImportUnsafe {α : Type} [Detach α] (m : String)
    (act : Environment → ExceptT String IO α) : ExceptT String IO α := ExceptT.mk do
  let env ← importModules #[{ module := m.toName }] {}
  try
    match ← (act env).run with
    | .ok a => return .ok (Detach.detach a)
    | .error e => return .error (Detach.detach e)
  catch e => return .error (Detach.detach (toString e))
  finally
    resetFindOLeanCache
    env.freeRegions

@[implemented_by withImportUnsafe]
opaque withImport {α : Type} [Detach α] (m : String) (act : Environment → ExceptT String IO α) :
  ExceptT String IO α

def leanCheck (a : Approved) (gens : List Output.Gen) (log : System.FilePath)
    (reuse : Option PackageReuse) : ExceptT String IO Checked := do
  let genPath (k : Nat) : String := s!"Challenge/MutantsOutput{k}.lean"
  let numbered := (List.range gens.length).zip gens
  let outProbes ← Output.outProbes.mapM fun p => do
    match Output.refutationGen a.impls Output.probeDefs p.lines p.breaks with
    | .ok g => pure (p, g, s!"{moduleOf p.path |>.replace "." "/"}Gen.lean")
    | .error e => throw s!"{p.path}: {e}"
  let first := CrossCheck.probes.map fun p => (p.path, p.source)
  -- What a hole run imports: every implementation module of the approved core.
  let holes := ("Mitos/Proofs/Holes.lean", holesSolution (a.files.map (·.1)))
  let second := numbered.map (fun (k, g) => (genPath k, g.text)) ++
    outProbes.flatMap fun (p, g, gp) => [(p.path, p.source), (gp, g.text)]
  for (p, _) in holes :: first ++ second do
    if a.files.any (·.1 == p) then throw s!"core/{p} exists; the runner writes that path"
  let chalPath := "/".intercalate (a.chalModule.splitOn ".") ++ ".lean"
  let some chalSrc := a.files.lookup chalPath | throw s!"core/{chalPath} not found"
  let dir ← IO.FS.createTempDir
  try
    IO.FS.writeFile log ""
    let build (what : String) (files : List (String × String)) (mods : List String) :
        ExceptT String IO Unit := do
      writeFiles a.toolchain dir files reuse
      (← IO.getStdout).flush
      let out ← IO.Process.output { cmd := "lake", args := #["build"] ++ mods.toArray, cwd := dir }
      let text := out.stdout ++ out.stderr
      IO.FS.writeFile log
        ((← IO.FS.readFile log) ++ s!"$ lake build {" ".intercalate mods}\nexit {out.exitCode}\n{text}\n")
      unless out.exitCode == 0 do
        let err := ((text.splitOn "\n").find? (·.startsWith "error:")).getD ""
        throw s!"lake build of {what} failed: {err} ({log})"
    build "the Challenge module, the implementation modules and the cross-check's probes"
      (a.files ++ holes :: first) (a.chalModule :: moduleOf holes.1 :: first.map (moduleOf ·.1))
    initSearchPath (← findSysroot) (searchPath dir reuse)
    let impl ← withImport (moduleOf holes.1) fun env => do
      let ds := ImplFacts.decls env a.impls
      return (ds.length, (ImplFacts.facts ds).map (ImplFacts.text ds))
    let load {α : Type} [Detach α] (m : String)
        (act : Environment → List String → List CrossCheck.Decl → ExceptT String IO α) :
        ExceptT String IO α :=
      withImport m fun env => do
        let some (imps, ds) := CrossCheck.built env m.toName
          | throw s!"{m}: not in the environment that imports it"
        act env imps ds
    let check (aenv : Environment) (am m : String) (g : Output.Gen)
        (judge : List Output.OutProblem → ExceptT String IO Unit) : ExceptT String IO Unit := do
      let want ← ExceptT.adapt (s!"{g.what}: {·}") (ExceptT.mk (Output.wantTypes aenv am.toName g.wants))
      withImport m fun env => do
        let some (imps, found) := Output.builtTheorems env m.toName
          | throw s!"{m}: not in the environment that imports it"
        judge (Output.outProblems Output.sameType want g.imports imps found)
    let (decls, commands) ← load a.chalModule fun approvedEnv imps ds => do
      let ps := CrossCheck.problems a.challenge a.defs imps ds
      unless ps.isEmpty do
        throw ("the refutation reader read the Challenge otherwise than Lean built it: " ++
          "; ".intercalate (ps.map (·.text)).eraseDups)
      for p in CrossCheck.probes do
        load (moduleOf p.path) fun _ pi pd => do
          unless p.caught pi pd do
            let found := (CrossCheck.problems p.lines p.defs pi pd).map (·.text)
            throw (s!"the cross-check missed a known misread in {p.path}: " ++
              s!"expected {p.expect}, found {found}")
      let penv ← Output.parseEnv (CrossCheck.importNames a.challenge)
      let parsed (src : String) :
          ExceptT String IO (List (Nat × String) × List String × List Output.Cmd) :=
        ExceptT.adapt (s!"Lean's parser stops: {·}") (ExceptT.mk (Output.readParse penv src))
      let (hdr, pimps, cmds) ← parsed chalSrc
      let pps := Output.parseProblems a.challenge hdr pimps cmds
      unless pps.isEmpty do
        throw ("the refutation reader read the Challenge otherwise than Lean's parser: " ++
          "; ".intercalate (pps.map (·.text)))
      for p in Output.parseProbes do
        let (h, i, c) ← parsed p.source
        let found := (Output.parseProblems p.lines h i c).map (·.key)
        unless p.expect.all found.contains do
          throw s!"the parse check missed a known misread in probe {p.name}: expected {p.expect}, found {found}"
      build "the generated Challenges and the output check's probes" second (second.map (moduleOf ·.1))
      for (k, g) in numbered do
        check approvedEnv a.chalModule (moduleOf (genPath k)) g fun ps =>
          unless ps.isEmpty do
            throw (s!"{g.what}, as Lean built it, does not state what it must: " ++
              "; ".intercalate (ps.map (·.text)))
      return (ds.length, cmds.length)
    for (p, g, gp) in outProbes do
      withImport (moduleOf p.path) fun aenv => check aenv (moduleOf p.path) (moduleOf gp) g fun ps => do
        let found := ps.map (·.key)
        unless p.expect.all found.contains do
          throw s!"the output check missed a known misread in {p.path}: expected {p.expect}, found {found}"
    return { decls, commands, gens := gens.length, impl }
  finally
    IO.FS.removeDirAll dir

def writeWorkspaces (env : Environment) (a : Approved) (casesDir out : System.FilePath)
    (cases : List String) (reuse : Option PackageReuse) : IO (UInt32 × List Mutant) := do
  let mut code := 0
  let mut ms := #[]
  for name in cases do
    match ← (prepare env a casesDir name).run with
    | .error e => IO.eprintln s!"{clean name}: {clean e}"; code := 1
    | .ok p =>
      ms := ms.push p.mutant
      match prep p.mutant.rejects p.lint with
      | .written =>
        writeFiles a.toolchain (out / name) (p.approved ++ p.refutation.getD []) reuse
        writeFiles a.toolchain (out / s!"{name}.holes") p.holes reuse
        IO.println s!"{clean name}: {out / name}"
      | .refusedAsExpected =>
        IO.println s!"{clean name}: refused by the lint, as its manifest says ({p.lint.length} finding(s))"
      | .refusedUnexpectedly =>
        for l in p.lint do IO.eprintln s!"{clean name}: lint: {clean l}"
        code := 1
      | .notRefused =>
        IO.eprintln s!"{clean name}: its manifest says rejects=lint, and the lint finds nothing"
        code := 1
  return (code, ms.toList)

def expectText : Judged → String
  | .ran _ (some s) _ => s!"rejected at {s.name} (cheat case)"
  | .ran (.breaks ts) none _ => "breaks " ++ ", ".intercalate ts
  | .ran (.survives _) none _ => "survives (known gap)"
  | .invalid _ => "-"

def outcomeText : Outcome → String
  | .refuted => "REFUTED"
  | .rejected => "REJECTED, NOT REFUTED"
  | .survived => "SURVIVED"
  | .unbound => "UNBOUND"
  | .failed => "NO JUDGMENT"
  | .invalid => "INVALID"
  | .refused => "REFUSED BY LINT"

def pad (s : String) (n : Nat) : String := s ++ String.ofList (List.replicate (n - s.length) ' ')

def mentions (pat l : String) : Bool := (splitFirst pat.toList l.toList).isSome

def isLogError (l : String) : Bool := l.startsWith "error:"

def isPanic (l : String) : Bool := mentions "PANIC" l

def isFileError (l : String) : Bool := isLogError l && mentions ".lean:" l

def logEvidence (lines : List String) : Option String :=
  lines.find? isPanic <|> lines.find? isFileError <|> lines.find? isLogError

def isCheatCase (r : Result) : Bool := r.judged matches .ran _ (some _) _

def unexpectedRejection (r : Result) : Bool :=
  !r.ok && (r.outcome == .rejected || r.outcome == .failed || r.outcome == .unbound)

def rejectionEvidence (logDir : System.FilePath) (r : Result) : IO (List String) := do
  let mut out : List String := []
  if let .ran _ _ x := r.judged then
    if let l :: more := x.lint then
      let rest := if more.isEmpty then "" else s!" (and {more.length} more)"
      out := out ++ [s!"{clean (l.take 150).toString}{rest}"]
  if isCheatCase r || unexpectedRejection r then
    for log in caseLogs logDir r.name do
      if ← log.pathExists then
        if let some l := logEvidence ((← IO.FS.readFile log).splitOn "\n") then
          out := out ++ [clean (l.take 150).toString]
        break
  return out

def controlLine (control : Run) : String :=
  let text := match control with
    | .accepted => "ACCEPTED" | .rejected => "REJECTED  <-- FAIL" | .failed => "NO JUDGMENT  <-- FAIL"
  s!"control (unmutated core, approved Challenge and proofs): {text}"

/-- The width of the case column. -/
def caseWidth (cases : List String) : Nat := (cases.map (·.length)).foldl max 4 + 2

def headerLine (w : Nat) : String := s!"\n{pad "CASE" w}{pad "RESULT" 23}{pad "TIME" 8}EXPECT"

/-- The lines one case prints: the workspaces it kept, its result line, and under it the evidence
from its logs. `w` is the width of the case column. -/
def caseLines (w : Nat) (c : Aggregate.CaseRecord) : List String :=
  let r := c.result
  let secs := (c.ms + 50) / 100
  let mark := if r.ok then "" else "  <-- FAIL"
  let why := match r.judged with | .invalid msg => s!" ({clean msg})" | _ => ""
  c.kept ++
    [s!"{pad (clean r.name) w}{pad (outcomeText r.outcome) 23}{pad s!"{secs / 10}.{secs % 10}s" 8}{expectText r.judged}{why}{mark}"] ++
    c.evidence.map fun l => s!"{pad "" w}{l}"

/-- The report after the case lines, which ends in the summary line, and whether the run passes.
`secs` is the run's time. -/
def reportLines (scope : Scope) (control : Run) (cases : List String) (rs : List Result)
    (theorems : List String) (secs : Nat) : List String × Bool :=
  let table := theorems.map fun t =>
    let bs := breakers rs t
    s!"{pad t 32}{if bs.isEmpty then "none" else s!"{bs.length}: " ++ ", ".intercalate bs}"
  let survivors (known : Bool) := rs.filterMap fun r =>
    match r.judged with
    | .ran e c x =>
      let gap := (e matches .survives _) && c.isNone
      if outcome x == .survived && gap == known then some (r.name, e) else none
    | .invalid _ => none
  let gaps := survivors true
  let gapLines := gaps.filterMap fun (n, e) =>
    match e with
    | .survives g => some s!"{clean n}: {clean g}"
    | .breaks _ => none
  let unexpected := survivors false
  let unbrokenNow := scope.gaps (unbroken theorems rs)
  let refuted := (rs.filter (·.outcome == .refuted)).length
  let cheats := (rs.filter fun r => r.ok && r.judged matches .ran _ (some _) _).length
  let pass := runPasses scope control cases rs theorems
  let titled (title : String) (ls : List String) : List String := if ls.isEmpty then [] else title :: ls
  ("\nCHALLENGE THEOREM               BROKEN BY (refuted)" :: table ++
    titled "\nKNOWN GAPS (the approved Challenge still accepts the mutant)" gapLines ++
    titled ("\nUNEXPECTED SURVIVORS (the approved Challenge still accepts the mutant: a theorem is " ++
      "too weak, or the mutant changes nothing the theorems state)") (unexpected.map (clean ·.1)) ++
    titled "\nUNBROKEN THEOREMS (no case refutes them: add a mutant case that breaks each)"
      (unbrokenNow.map clean) ++
    [if pass then
      s!"\nmutants: all {rs.length} cases as expected, {refuted} refuted, {gaps.length} known gap(s), {cheats} cheat case(s) rejected ({secs}s)"
    else s!"\nmutants: FAILURES (logs in .lake/mutants/) ({secs}s)"], pass)

/-- The exit of a run is its verdict, `runPasses`, whatever it prints. -/
theorem reportLines_pass (scope : Scope) (control : Run) (cases : List String) (rs : List Result)
    (theorems : List String) (secs : Nat) :
    (reportLines scope control cases rs theorems secs).2 = runPasses scope control cases rs theorems :=
  rfl

/-- `mitos-mutants --aggregate <record>...`: the report of the run whose shards wrote the records
(`Mutants.Aggregate.aggregate`, and its theorems `aggregate_honest` and `aggregate_sound`). -/
def runAggregate (files : List String) : IO UInt32 := do
  if files.isEmpty || files.any (·.startsWith "-") then
    IO.eprintln "mitos-mutants: --aggregate takes the shard records, and nothing else"
    IO.eprintln usage
    return 2
  let mut recs : Array Aggregate.ShardRecord := #[]
  for f in files do
    let text ← try IO.FS.readFile f catch e =>
      IO.eprintln s!"mitos-mutants: {clean f}: {clean (toString e)}"
      return 2
    let some r := Aggregate.decode text
      | IO.eprintln s!"mitos-mutants: {clean f} is not a shard record"; return 2
    recs := recs.push r
  match Aggregate.aggregate recs.toList with
  | .error e =>
    IO.eprintln s!"mitos-mutants: the shard records do not make one run: {clean e}"
    return 2
  | .ok a =>
    IO.println s!"aggregate: {recs.size} shards, {a.cases.length} case(s){if a.paranoid then ", --paranoid" else ""}"
    IO.println (controlLine a.control)
    let w := caseWidth a.cases
    IO.println (headerLine w)
    for c in a.results do
      for l in caseLines w c do IO.println l
    let secs := recs.foldl (fun m r => max m r.secs) 0
    for l in (reportLines .corpus a.control a.cases (a.results.map (·.result)) a.theorems secs).1 do
      IO.println l
    return if a.pass then 0 else 1

def readApproved (root : System.FilePath) (skip : List String := []) : ExceptT String IO Approved := do
  let core := root / "core"
  let toolchain ← IO.FS.readFile (root / "lean-toolchain")
  let files ← coreFiles core skip
  let config ← match Json.parse (← IO.FS.readFile (core / "comparator.json")) with
    | .ok j => pure j
    | .error e => throw s!"core/comparator.json: {e}"
  let chalModule ← match config.getObjValAs? String "challenge_module" with
    | .ok m => pure m
    | .error e => throw s!"core/comparator.json: {e}"
  let chalPath := "/".intercalate (chalModule.splitOn ".") ++ ".lean"
  let some chalSrc := files.lookup chalPath | throw s!"core/{chalPath} not found"
  let challenge ← match readChallenge chalSrc with
    | .ok ls => pure ls
    | .error e => throw s!"core/{chalPath}: {e}"
  let theorems := challenge.filterMap fun | .thm n _ _ => some n | _ => none
  let defs ← match config.getObjValAs? (Array String) "definition_names" with
    | .ok ds => pure ds.toList
    | .error _ => pure []
  if let some e := unqualified challenge defs then throw s!"core/{chalPath}: {e}"
  return { toolchain, files, config, chalModule, challenge, theorems, defs,
           impls := implModules (files.map (·.1)) }

def main (args : List String) : IO UInt32 := do
  if let "--aggregate" :: files := args then return ← runAggregate files
  let cfg ← match parseArgs args {} with
    | .ok c => pure c
    | .error e => IO.eprintln e; IO.eprintln usage; return 2
  let root : System.FilePath := "."
  if cfg.generate.isNone && cfg.shard.isSome && !cfg.cases.isEmpty then
    IO.eprintln "mitos-mutants: --shard judges one share of the whole case directory, so it cannot be combined with named cases"
    return 2
  if let some f := cfg.generate then
    return ← Gen.run cfg.casesDir cfg.out f { seed := cfg.seed, shard := cfg.shard, limit := cfg.limit }
  let recordFile := root / ".lake" / "mutants" / "shard.tsv"
  if cfg.prepare.isNone && (← recordFile.pathExists) then IO.FS.removeFile recordFile
  let prepared ← try (prepareReuse (root / "core")).run catch e => pure (.error (toString e))
  let reuse ← match prepared with
    | .ok r => pure r
    | .error e => IO.eprintln e; return 2
  if let some r := reuse then IO.eprintln s!"packages: {r.link.name}"
  let casesDir := cfg.casesDir
  let logDir := root / ".lake" / "mutants"
  IO.FS.createDirAll logDir
  let skip := match reuse with
    | some r => r.packages.names.map fun (n : String) =>
      ((r.packages.rel / (n : System.FilePath)).toString)
    | none => []
  let a ← match ← (readApproved root skip).run with
    | .ok a => pure a
    | .error e => IO.eprintln s!"mitos-mutants: {clean e}"; return 2
  if let some r := reuse then
    let sources := sourcesOnly r.packages.rel.toString r.packages.names a.files
    if overlapsSources r.packages.rel sources then
      IO.eprintln "packagesDir overlaps the workspace sources"
      return 2
  let allCases ← if cfg.cases.isEmpty then do
      unless ← casesDir.isDir do IO.eprintln s!"mitos-mutants: no {casesDir}/"; return 2
      pure (((← casesDir.readDir).map (·.fileName)).qsort (· < ·)).toList
    else pure cfg.cases
  if allCases.isEmpty then IO.eprintln s!"mitos-mutants: no cases in {casesDir}/"; return 2
  let cases := match cfg.shard with
    | some sh => MitosGate.IndexMod.byMod allCases sh.modulus sh.residue
    | none => allCases
  if cases.isEmpty then
    IO.eprintln s!"mitos-mutants: shard {(cfg.shard.map (·.render)).getD ""} of {allCases.length} case(s) holds none"
    return 2
  let gens ← generatedFor a casesDir cases
  let t0 ← IO.monoMsNow
  let checked ← try (leanCheck a gens (logDir / "challenge.log") reuse).run
    catch e => pure (.error (toString e))
  let a ← match checked with
  | .ok c =>
    let secs := ((← IO.monoMsNow) - t0 + 50) / 100
    IO.println (s!"challenge (reader against Lean's build): AGREE on {c.decls} declarations, " ++
      s!"{CrossCheck.probes.length} probes caught")
    IO.println (s!"challenge (reader against Lean's parse): AGREE on {c.commands} commands, " ++
      s!"{Output.parseProbes.length} probes caught")
    IO.println (s!"generated Challenges (as Lean built them): {c.gens} state what they must, " ++
      s!"{Output.outProbes.length} probes caught ({secs / 10}.{secs % 10}s)")
    let (implDecls, facts) := c.impl
    unless facts.isEmpty do
      (← IO.getStdout).flush
      for f in facts do IO.eprintln s!"mitos-mutants: {clean f}"
      return 2
    IO.println (s!"implementation modules (what a hole run builds): {a.impls.length} modules, " ++
      s!"{implDecls} constants, no written theorem names them")
    pure { a with checked := gens.map (·.text) }
  | .error e =>
    IO.eprintln s!"mitos-mutants: core/{"/".intercalate (a.chalModule.splitOn ".")}.lean: {clean e}"
    return 2
  let env ← try Lint.syntaxEnv catch e =>
    IO.eprintln s!"mitos-mutants: cannot load Lean's syntax for the lint: {clean (toString e)}"; return 2
  let scope := Scope.ofRun cfg.cases cfg.shard.isSome
  if let some out := cfg.prepare then
    let (code, ms) ← writeWorkspaces env a casesDir out cases reuse
    let missing := scope.gaps (unclaimed a.theorems ms)
    for t in missing do
      IO.eprintln s!"{clean t}: no case with breaks= and no rejects= names this theorem"
    return if code == 0 && missing.isEmpty then 0 else 1
  let start ← IO.monoMsNow
  let controlKept ← IO.mkRef []
  let control ← judge cfg a.toolchain a.files none (logDir / "control.log") reuse controlKept
  for l in ← controlKept.get do IO.println l
  IO.println (controlLine control)
  let w := caseWidth cases
  IO.println (headerLine w)
  let preps ← cases.mapM fun name => do
    removeLogs logDir name
    pure (name, ← (prepare env a casesDir name).run)
  let ranOf (r : Except IO.Error CaseRun) : CaseRun :=
    match r with
    | .ok c => c
    | .error e => { judged := .invalid s!"uncaught exception: {e}", ms := 0, kept := [] }
  let recorded ← IO.mkRef (#[] : Array Aggregate.CaseRecord)
  let ran ← MitosGate.Parallel.runJobs cfg.jobs preps
    (fun (np : String × Except String Prepared) => judgeCase cfg a logDir reuse np.1 np.2)
    (hooks := { onReady := fun i r => do
      if let some (name, _) := preps[i]? then
        let c := ranOf r
        let result : Result := { name, judged := c.judged }
        let cr : Aggregate.CaseRecord :=
          { result, ms := c.ms, kept := c.kept, evidence := ← rejectionEvidence logDir result }
        for l in caseLines w cr do IO.println l
        recorded.modify (·.push cr) })
  let results : Array Result := (preps.zip ran.toList).toArray.map fun ((name, _), r) =>
    { name, judged := (ranOf r).judged }
  let rs := results.toList
  let total := ((← IO.monoMsNow) - start) / 1000
  let (report, pass) := reportLines scope control cases rs a.theorems total
  for l in report do IO.println l
  if let some shard := cfg.shard then
    IO.FS.writeFile recordFile <| Aggregate.encode
      { shard, paranoid := cfg.paranoid, secs := total, control, theorems := a.theorems,
        cases := allCases, results := (← recorded.get).toList }
  return if pass then 0 else 1

open Lean Elab Command in
run_cmd do
  unless (← getEnv).contains `main do
    throwError "Main.lean declares no public `main`; the binary would link another one (#961 (b))"
