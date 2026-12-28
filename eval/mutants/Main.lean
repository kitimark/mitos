module

public import Lean.Data.Json
public import MitosGate.CoreContract
meta import MitosGate.CoreContract
public import MitosGate.Parallel
public import Mutants

@[expose] public section

open Mutants Lean
open MitosGate (Contract)
open MitosGate.CoreContract (configPath sourcePath)

def usage : String := "usage: mitos-mutants [--paranoid] [--keep] [--jobs N] [--shard I/N] [<case>...]
       mitos-mutants --prepare <dir> [<case>...]
       mitos-mutants --generate <file> [--seed N] [--shard I/N] [--limit K] [--out <dir>]
       mitos-mutants --aggregate <record>...
       mitos-mutants --cases-dir <dir> [...]
       mitos-mutants --contract <name> [...]
  Run from the repository root. Lints each case's Lean text, then judges every case in
  eval/mutants/cases/, or the named ones, with the sandboxed lake comparator. --paranoid also runs
  the external kernels. --keep keeps the workspaces. Logs go to .lake/mutants/. Exit 0: every case
  as expected and, when no case is named and no --shard is given, every obligation broken by a
  refuted case; 1: not;
  2: could not run.
  --jobs N runs up to N lake comparator builds at once (default 1): the control's and up to three for
  each case. With N above 1 a case's later builds can start before its earlier ones end, and one that
  turns out not to matter is dropped with its log. The lint and the case lines stay in input order
  whatever N is; an exception inside one case's judging marks that case INVALID and the rest still
  run.
  --shard I/N judges the cases at the positions I mod N of the sorted case list: the N shards
  together judge every case once. A shard has no say on whether every obligation is broken,
  so it skips that check, and it writes what it judged to the shard record .lake/mutants/shard.tsv.
  It cannot be combined with named cases, and it refuses an empty share. Every judging run first
  deletes the shard record that an earlier run left.
  --aggregate <record>... reads the shard records of the N shards of one run, in any order. When
  they are one record per shard, each judged its share of the same case list with the same
  obligations and flags, it prints the case lines, in case-list order, and the report of the
  unsharded run, the check that every obligation is broken included, and exits as that run
  does, 0 or 1. Its time is the slowest shard's. Exit 2 when the records are not such a set.
  --generate writes candidate cases for one implementation file, Mitos/Impl/*.lean, to <dir>
  (default .lake/mutants-gen/), never to eval/mutants/cases/. Each is a folder with a mutant file
  that expects survives=unjudged, so nothing it writes is a verdict. The same file and flags give
  the same folders. --seed N and --limit K keep the first K by a hash of the seed and the id,
  --shard I/N keeps the ids at the positions I mod N of that order (before --limit). It reports which current cases a candidate
  reproduces. Judge the candidates with --cases-dir <dir> <id>...: an ill-typed one reads UNBOUND.
  --cases-dir <dir> reads the cases from <dir> in place of eval/mutants/cases/. Name the cases when
  you do: a whole-folder run also wants every obligation broken by a refuted case, so a folder
  of generated candidates exits 1. A candidate the comparator still accepts prints as a known gap.
  --contract <name> judges the cases against that contract of MitosGate.CoreContract.named in place of
  rules. Give the folder of its cases with it: --contract json --cases-dir eval/mutants/cases-json
  judges the JSON codec, response with eval/mutants/cases-response the codec of query responses,
  snapshot with eval/mutants/cases-snapshot the reader and writer of snapshots, query with
  eval/mutants/cases-query the function that answers a request, and modules with
  eval/mutants/cases-modules the programs behind mitos impact and mitos path.
  Its logs and shard record go to .lake/mutants/<name>/.
  --prepare writes the workspaces of every case, or of the named ones, to <dir>/<case>/
  (approved run, and refutation run for breaks=) and <dir>/<case>.holes/ (hole run), and judges
  nothing; it writes none for a case the lint refuses. No package is in these workspaces, nor in
  those that --keep keeps: to run Lake in one, mount core's read-only first, as a judging run does
  (lakeCommand in Main.lean), and give lake comparator the configuration, holes.json, mutant.json or,
  for the approved run, the .json in .lake/challenge/. Exit 1 when a case does not prepare, when the lint refuses a case
  whose manifest has no rejects=lint or does not refuse one whose manifest has it, or, when no case
  is named and no --shard is given, when no case with breaks= and no rejects= names an
  obligation.
  REFUSED BY LINT: the case's Lean text holds code that runs or declares syntax while Lean
  elaborates it, imports a module outside the approved core and the implementation, declares,
  enters or opens a name outside the namespaces it may use, changes an edited file's header, or
  adds, moves or removes a `module`, `prelude`, `public`, `meta` or `all`.
  UNBOUND: the mutant's implementation alone does not build the approved definition holes.
  An obligation is a constructor of the type that the approved Challenge's one theorem ranges over,
  and breaks= names constructors. The contract states the Challenge, its theorem and its
  definition holes. Before anything else, it builds the Challenge and reads the obligations
  from the theorem as Lean built it. Then it builds every Challenge it will generate for the cases and compares
  what Lean declares in each with what it must state; any difference stops it (exit 2)."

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
  /-- The contract's name, a key of `MitosGate.CoreContract.named`. -/
  contractName : String := "rules"
  contract : Contract := MitosGate.CoreContract.rules

def parseArgs : List String → Config → Except String Config
  | [], c => .ok c
  | "--paranoid" :: rest, c => parseArgs rest { c with paranoid := true }
  | "--keep" :: rest, c => parseArgs rest { c with keep := true }
  | "--prepare" :: d :: rest, c => parseArgs rest { c with prepare := some d }
  | "--generate" :: f :: rest, c => parseArgs rest { c with generate := some f }
  | "--cases-dir" :: d :: rest, c => parseArgs rest { c with casesDir := d }
  | "--contract" :: n :: rest, c =>
    match MitosGate.CoreContract.named.lookup n with
    | some k => parseArgs rest { c with contractName := n, contract := k.contract }
    | none => .error s!"--contract takes one of {MitosGate.CoreContract.named.map (·.1)}, not {n}"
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

#guard match parseArgs ["--contract", "json"] {} with
  | .ok c => c.contractName == "json" && c.contract.challenge == "Challenge.JsonText"
  | .error _ => false
#guard (parseArgs ["--contract", "other"] {}).toOption.isNone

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

theorem inPackage_iff (dirName : String) (names : List String) (path : String) :
    inPackage dirName names path = true ↔
      ∃ n, n ∈ names ∧
        (path = ((dirName : System.FilePath) / n).toString ∨
          (((dirName : System.FilePath) / n).toString ++
              System.FilePath.pathSeparator.toString).isPrefixOf path = true) := by
  simp only [inPackage, List.any_eq_true, Bool.or_eq_true_iff, beq_iff_eq]

/-- Core's files with their text, by their paths under `core`: none below a `.lake` folder, and none
for which `skip` holds of the path or of a folder above it. -/
def coreFiles (core : System.FilePath) (skip : String → Bool := fun _ => false) : IO (List (String × String)) := do
  let paths ← core.walkDir fun p => do
    if p.fileName == some ".lake" then return false
    let rel := if p.toString.length ≤ core.toString.length then ""
      else (p.toString.drop (core.toString.length + 1)).toString
    return !skip rel
  let mut out := #[]
  for p in paths do
    if ← p.isDir then continue
    let rel := (p.toString.drop (core.toString.length + 1)).toString
    out := out.push (rel, ← IO.FS.readFile p)
  return (out.qsort (·.1 < ·.1)).toList

/-- The parts of a relative path that stays inside its folder, without its `.` parts, so that two
spellings of one path compare equal. `none` for any other path. -/
def insideParts (path : System.FilePath) : Option (List String) :=
  let parts := path.components.filter fun c => c != "." && !c.isEmpty
  if path.isAbsolute || parts.isEmpty || parts.contains ".." then none else some parts

theorem insideParts_plain {path : System.FilePath} {parts : List String}
    (h : insideParts path = some parts) :
    parts ≠ [] ∧ ∀ c ∈ parts, c ≠ "" ∧ c ≠ "." ∧ c ≠ ".." := by
  simp only [insideParts, Option.ite_none_left_eq_some, Option.some.injEq] at h
  obtain ⟨hc, rfl⟩ := h
  simp only [Bool.or_eq_true, not_or, List.isEmpty_iff, List.contains_iff_mem] at hc
  refine ⟨hc.1.2, fun c hm => ⟨?_, ?_, fun he => hc.2 (he ▸ hm)⟩⟩ <;>
    · have := (List.mem_filter.mp hm).2
      rintro rfl
      simp at this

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
  let some parts := insideParts dirName
    | throw "packagesDir must be a relative path inside the workspace"
  let mut names : Array String := #[]
  for p in arr do
    let .ok n := p.getObjValAs? String "name" | throw "a package has no string name"
    if p.getObjValAs? String "type" matches .ok "path" then
      throw s!"{n} is a path package, and the runner gives a workspace only the packages in packagesDir"
    names := names.push n
  return some ("/".intercalate parts, names.toList)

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
#guard specSome "{\"packagesDir\":\"./deps//x/\",\"packages\":[{\"type\":\"git\",\"name\":\"a\"}]}" "deps/x" ["a"]
#guard specBad "{\"packages\":[{\"name\":\"a\"},{\"type\":\"path\",\"name\":\"b\",\"dir\":\"vendor/b\"}]}"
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
#guard overlapsSources "deps" [("Mitos/Impl/Rules/Resolve.lean", "")] == false
#guard overlapsSources "Mitos" [] == false
#guard overlapsSources "Mitos" [("Mitos/Core.lean", "")]
#guard overlapsSources "Mitos/Proofs" [("Mitos/Core.lean", "")]
#guard overlapsSources "lakefile.toml" [("lakefile.toml", "")]
#guard inPackage "deps" ["batteries"] "deps/batteries/Foo.lean"
#guard inPackage "deps" ["batteries"] "deps/Extra.lean" == false
#guard inPackage "deps" ["batteries"] "deps/batteries-extra/Foo.lean" == false
#guard inPackage "deps" ["batteries"] "deps/batteries"
#guard overlapsSources "deps" [("deps/Extra.lean", "")]

def packagesMissing : String :=
  "core's packages are not resolved: run cd core && lake build first"

/-- Core's built packages: the absolute path of their folder, where a workspace's manifest puts it,
and their names. Every workspace shares this one folder. -/
structure ResolvedPackages where
  dir   : System.FilePath
  rel   : System.FilePath
  names : List String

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
  return some { dir := ← IO.FS.realPath dir, rel, names }

/-- Glue: the program and arguments that run `lake` with `args` in the workspace `dir`. With packages,
`bwrap` runs it with no network and with core's packages mounted read-only at `dir/rel`, where the
workspace's manifest puts them, and at their own path. Lake's own sandbox binds `dir/.lake/` writable
with this mount in it, so the packages stay read-only there. `lake build` runs outside that sandbox
and sees the whole file system, so they are also read-only at their own path
(`MitosGate.Accept.lakeArgv` does the same for the gate). The generated Challenges are read-only too:
one imports the case's implementation, whose code must not rewrite it before Lean reads it. -/
def lakeCommand (packages : Option ResolvedPackages) (dir : System.FilePath) (args : Array String) :
    String × Array String :=
  match packages with
  | none => ("lake", args)
  | some p => ("bwrap", #["--dev-bind", "/", "/",
      "--ro-bind", p.dir.toString, (dir / p.rel).toString,
      "--ro-bind", p.dir.toString, p.dir.toString,
      "--ro-bind", challenge, challenge, "--unshare-net", "--", "lake"] ++ args)
where
  challenge := (dir / MitosGate.CoreContract.generatedDir).toString

#guard lakeCommand none "/w" #["build", "M"] == ("lake", #["build", "M"])
#guard lakeCommand (some ⟨"/c/.lake/packages", ".lake/packages", ["a"]⟩) "/w" #["build", "M"] ==
  ("bwrap", #["--dev-bind", "/", "/", "--ro-bind", "/c/.lake/packages", "/w/.lake/packages",
    "--ro-bind", "/c/.lake/packages", "/c/.lake/packages",
    "--ro-bind", "/w/.lake/challenge", "/w/.lake/challenge", "--unshare-net", "--",
    "lake", "build", "M"])

def runLake (packages : Option ResolvedPackages) (dir : System.FilePath) (args : Array String) :
    IO IO.Process.Output := do
  let (cmd, args) := lakeCommand packages dir args
  IO.Process.output { cmd, args, cwd := dir }

/-- Where the runner itself finds the modules that a build in `dir` wrote or read. The mount exists
only in the build's namespace, so the packages come from their own folder. -/
def searchPath (dir : System.FilePath) (packages : Option ResolvedPackages) : List System.FilePath :=
  let built (d : System.FilePath) := d / ".lake" / "build" / "lib" / "lean"
  built dir :: match packages with
    | none => []
    | some p => p.names.map fun (n : String) => built (p.dir / (n : System.FilePath))

def writeFiles (toolchain : String) (dir : System.FilePath) (files : List (String × String))
    (packages : Option ResolvedPackages) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "lean-toolchain") toolchain
  for (rel, txt) in files do
    if let some d := (dir / rel).parent then IO.FS.createDirAll d
    IO.FS.writeFile (dir / rel) txt
  if let some p := packages then IO.FS.createDirAll (dir / p.rel)

/-- What `lake build` wrote in the workspace that `leanCheck` builds from the approved files alone:
the approved Challenge and every module that no case may edit (`Lint.sharedModules`). Lake writes
one tree under each of these folders. -/
def specBuild : List System.FilePath :=
  [".lake/build/lib/lean/Mitos", ".lake/build/ir/Mitos"]

/-- Glue: copy the built spec of `src` into `dst`. No case may edit a spec file (`Lint.targets`), so
the bytes fit every workspace, and Lake compares each module's trace with the workspace's sources
before it uses one. They are copies, because a case's code may write in its own workspace. -/
def copySpecBuild (src dst : System.FilePath) : IO Unit := do
  for rel in specBuild do
    if ← (src / rel).isDir then
      if let some d := (dst / rel).parent then IO.FS.createDirAll d
      let out ← IO.Process.output
        { cmd := "cp", args := #["-R", "--reflink=auto", (src / rel).toString, (dst / rel).toString] }
      unless out.exitCode == 0 do throw <| IO.userError s!"copying the built spec: {out.stderr}"

/-- Glue: copy into `dst` the outputs that core's own build in the checkout wrote for each file of
`sources`, the files that no case may edit (`Lint.sharedSources`), so that `lake build` in `dst`
replays those modules instead of elaborating them again. Lake compares each module's trace with
the sources in `dst`, which are core's own files, before it replays one, and builds any module whose
trace differs or that core has not built. Only these files' outputs are copied, so every file a case
can edit is still elaborated in the case's own workspace. They are copies, as in `copySpecBuild`. -/
def seedShared (core dst : System.FilePath) (sources : List String) : IO Unit := do
  for rel in sources do
    let stem : System.FilePath := Lint.stemOf rel
    let some name := stem.fileName | continue
    for top in [".lake/build/lib/lean", ".lake/build/ir"] do
      let some src := (core / top / stem).parent | continue
      let some dir := (dst / top / stem).parent | continue
      unless ← src.isDir do continue
      for e in ← src.readDir do
        if e.fileName.startsWith (name ++ ".") && !(← e.path.isDir) then
          IO.FS.createDirAll dir
          IO.FS.writeBinFile (dir / e.fileName) (← IO.FS.readBinFile e.path)

/-- Runs `lake comparator` in a fresh workspace of `files`. A kept workspace is recorded in `kept`
instead of printed, so that runs in parallel print their lines in order, from one place. -/
def judge (cfg : Config) (toolchain : String) (files : List (String × String))
    (config : Option String) (log : System.FilePath) (packages : Option ResolvedPackages)
    (seed : System.FilePath) (kept : IO.Ref (List String)) : IO Run := do
  let dir ← IO.FS.createTempDir
  try
    writeFiles toolchain dir files packages
    copySpecBuild seed dir
    let args := #["comparator"] ++ (config.map (#[s!"--config={·}"])).getD #[] ++
      (if cfg.paranoid then #["--paranoid"] else #[])
    (← IO.getStdout).flush
    let out ← runLake packages dir args
    let text := out.stdout ++ out.stderr
    IO.FS.writeFile log s!"$ lake {" ".intercalate args.toList}\nexit {out.exitCode}\n{text}"
    return Run.ofSandboxed out.exitCode out.stdout out.stderr
  catch e =>
    IO.FS.writeFile log s!"could not run lake comparator: {e}"
    return .failed
  finally
    if cfg.keep then kept.modify (· ++ [s!"  (workspace kept: {dir})"]) else IO.FS.removeDirAll dir

structure Approved where
  toolchain  : String
  /-- Core's own files. -/
  core       : List (String × String)
  contract   : Contract
  /-- The approved theorem, `∀ o, o` holds. -/
  thm        : String
  defs       : List String
  /-- What a generated Challenge imports: the implementation, and what the approved Challenge does. -/
  imports    : List String
  /-- What the approved Challenge imports. -/
  spec       : List String := []
  obligations : List Obligation := []
  checked    : List String := []

def Approved.chalModule (a : Approved) : String := a.contract.challenge

/-- What a workspace of the unmutated core holds: core's files and the approved Challenge. -/
def Approved.files (a : Approved) : List (String × String) :=
  a.core ++ MitosGate.CoreContract.files a.contract

def Approved.names (a : Approved) : List String := a.obligations.map (·.name)

def holesConfig (a : Approved) : String :=
  Contract.configFor a.chalModule "Mitos.Proofs.Holes" { theorems := [], definitions := a.defs }

def refutationConfig (rs : List Refuted) : String :=
  Contract.configFor "Challenge.Mutant" "Mitos.Proofs.Refute"
    { theorems := rs.map (·.name), definitions := [] }

def generated : List String :=
  [sourcePath "Challenge.Mutant", "Mitos/Proofs/Holes.lean", "Mitos/Proofs/Refute.lean",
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
    let chal ← checked (Output.refutationGen a.imports a.defs a.obligations ts)
    let rs ← match refutation a.defs a.obligations ts with
      | .ok rs => pure rs
      | .error e => throw e
    let refutation := case?.map fun c =>
      [(sourcePath "Challenge.Mutant", chal), ("Mitos/Proofs/RefuteCase.lean", c.text),
        ("Mitos/Proofs/Refute.lean", refutationSolution a.spec rs), ("mutant.json", refutationConfig rs)]
    return { mutant := m, lint, holes, approved := files, refutation }

def Mutants.Build.log (logDir : System.FilePath) (name : String) (b : Build) : System.FilePath :=
  let stem := match b with
    | .holes => "holes" | .approved => "approved" | .refutation => "refutation"
  logDir / s!"{name}.{stem}.log"

def caseLogs (logDir : System.FilePath) (name : String) : List System.FilePath :=
  Build.all.reverse.map (·.log logDir name)

def removeLogs (logs : List System.FilePath) : IO Unit := do
  for log in logs do
    if ← log.pathExists then IO.FS.removeFile log

/-- What judging one case produced: the verdict, the milliseconds its builds took together, and the
workspaces they kept. -/
structure CaseRun where
  judged : Judged
  ms     : Nat
  kept   : List String

/-- One `lake comparator` build that the runner schedules. -/
inductive Job where
  | control
  | case (i : Nat) (build : Build)

def jobsOf (cases : Nat) : List Job :=
  .control :: (List.range cases).flatMap fun i => Build.all.map (.case i)

/-- What a build produced. `run` is `none` when the case has no such build or did not want it. -/
structure BuildRun where
  run  : Option Run := none
  ms   : Nat := 0
  kept : List String := []

/-- The workspace of a case's build and the comparator's configuration in it. A case that did not
prepare, or that the lint refuses, has none. -/
def workspace? (config : String) (prepared : Except String Prepared) (b : Build) :
    Option (List (String × String) × Option String) :=
  match prepared with
  | .error _ => none
  | .ok p =>
    if !p.lint.isEmpty then none else
    match b with
    | .holes => some (p.holes, some "holes.json")
    | .approved => some (p.approved, some config)
    | .refutation => p.refutation.map fun extra => (p.approved ++ extra, some "mutant.json")

/-- The verdict of a case from what its three builds returned, in the order of `Build.all`. -/
def settleCase (prepared : Except String Prepared) (builds : List (Except IO.Error BuildRun)) :
    CaseRun :=
  let done := builds.filterMap fun | .ok b => some b | .error _ => none
  let judged := match prepared, builds with
    | .error e, _ => .invalid e
    | .ok p, [.ok h, .ok a, .ok r] =>
      let runs := if p.lint.isEmpty then Runs.settle h.run a.run r.run else { lint := p.lint }
      .ran p.mutant.expect p.mutant.rejects runs
    | .ok _, _ =>
      match builds.findSome? fun | .error e => some e | .ok _ => none with
      | some e => .invalid s!"uncaught exception: {e}"
      | none => .invalid "a build of this case has no result"
  { judged, ms := (done.map (·.ms)).sum, kept := done.flatMap (·.kept) }

/-- Runs one scheduled build. The lint and the preparation are done before, in input order, because
they read the shared Lean environment. `seen` holds the results of the cases' ended builds. -/
def runBuild (cfg : Config) (a : Approved) (logDir : System.FilePath)
    (packages : Option ResolvedPackages) (seed : System.FilePath)
    (preps : Array (String × Except String Prepared)) (seen : IO.Ref (List ((Nat × Build) × Run)))
    (job : Job) : IO BuildRun := do
  let build (files : List (String × String)) (config : Option String) (log : System.FilePath) := do
    let t0 ← IO.monoMsNow
    let kept ← IO.mkRef []
    let run ← judge cfg a.toolchain files config log packages seed kept
    return { run := some run, ms := (← IO.monoMsNow) - t0, kept := ← kept.get : BuildRun }
  match job with
  | .control => build a.files (some (configPath a.contract)) (logDir / "control.log")
  | .case i b =>
    let some (name, prepared) := preps[i]? | return {}
    let some (files, config) := workspace? (configPath a.contract) prepared b | return {}
    let known ← seen.get
    unless b.wanted (known.lookup (i, .holes)) (known.lookup (i, .approved)) do return {}
    let out ← build files config (b.log logDir name)
    if let some run := out.run then seen.modify (((i, b), run) :: ·)
    return out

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
        gens := add gens (Output.refutationGen a.imports a.defs a.obligations ts)
  return gens.toList

class Detach (α : Type) where
  detach : α → α

def detachFromRegions (s : String) : String := String.ofList s.toList

instance : Detach String := ⟨detachFromRegions⟩
instance : Detach Unit := ⟨fun _ => ()⟩
instance : Detach Nat := ⟨fun n => n.repr.toNat!⟩
instance {α β : Type} [Detach α] [Detach β] : Detach (α × β) :=
  ⟨fun (a, b) => (Detach.detach a, Detach.detach b)⟩
instance {α : Type} [Detach α] : Detach (List α) := ⟨List.map Detach.detach⟩
instance : Detach Obligation := ⟨fun o => ⟨Detach.detach o.name, Detach.detach o.stmt⟩⟩

unsafe def withImportUnsafe {α : Type} [Detach α] (m : String)
    (act : Environment → ExceptT String IO α) : ExceptT String IO α := ExceptT.mk do
  let env ← importModules #[{ module := m.toName }] {}
  try
    match ← (act env).run with
    | .ok a => return .ok (Detach.detach a)
    | .error e => return .error (Detach.detach e)
  catch e => return .error (Detach.detach (toString e))
  finally
    env.freeRegions

@[implemented_by withImportUnsafe]
opaque withImport {α : Type} [Detach α] (m : String) (act : Environment → ExceptT String IO α) :
  ExceptT String IO α

/-- Builds the approved Challenge, reads its obligations from what Lean built, and checks each
Challenge generated for `cases` the same way. Returns `a` with the obligations and the checked texts. -/
def leanCheck (a : Approved) (casesDir : System.FilePath) (cases : List String) (log : System.FilePath)
    (packages : Option ResolvedPackages) (seed : System.FilePath) : ExceptT String IO Approved := do
  let free (paths : List String) : ExceptT String IO Unit :=
    for p in paths do
      if a.files.any (·.1 == p) then throw s!"core/{p} exists; the runner writes that path"
  let dir ← IO.FS.createTempDir
  try
    IO.FS.writeFile log ""
    let build (what : String) (files : List (String × String)) (mods : List String) :
        ExceptT String IO Unit := do
      writeFiles a.toolchain dir files packages
      (← IO.getStdout).flush
      let out ← runLake packages dir (#["build"] ++ mods.toArray)
      let text := out.stdout ++ out.stderr
      IO.FS.writeFile log
        ((← IO.FS.readFile log) ++ s!"$ lake build {" ".intercalate mods}\nexit {out.exitCode}\n{text}\n")
      unless out.exitCode == 0 do
        let err := ((text.splitOn "\n").find? (·.startsWith "error:")).getD ""
        throw s!"lake build of {what} failed: {err} ({log})"
    -- The modules that no case may edit are built here once, and `copySpecBuild` seeds every
    -- workspace with them, so a workspace builds only the case's files and what imports them.
    -- Their outputs come from core's own build where it has them, so a run elaborates none of the
    -- spec that the checkout already built.
    writeFiles a.toolchain dir a.files packages
    seedShared ("core" : System.FilePath) dir (Lint.sharedSources a.core)
    build "the Challenge module" a.files (a.chalModule :: Lint.sharedModules a.core)
    copySpecBuild dir seed
    initSearchPath (← findSysroot) (searchPath dir packages)
    let own ← Output.readOwnData a.chalModule.toName
    let declared := own.constants.toList.map fun c => (c.name.toString, Output.kindOf c)
    if let p :: ps := Output.challengeProblems a.thm a.defs declared then
      throw ("; ".intercalate ((p :: ps).map (·.text)))
    let spec := (Output.theoremsOf own).1.filter (· != "Init")
    -- One environment at a time. Lean maps an `.olean` at the address it was written for, so an
    -- import while another environment holds the same files reads and relocates all of Mathlib.
    let obligations ← withImport a.chalModule fun env => do
      let os ← ExceptT.mk (Output.obligationsOf env a.thm.toName)
      ExceptT.mk (pure (Output.textsOf os))
    let a := { a with obligations, spec, imports := a.imports ++ spec }
    let gens ← generatedFor a casesDir cases
    let numbered := (List.range gens.length).zip gens
    let genModule (k : Nat) : String := s!"Challenge.MutantsOutput{k}"
    let probes ← match Output.refutationGen a.imports a.defs obligations a.names,
        refutation a.defs obligations a.names with
      | .ok g, .ok rs => pure (Output.outProbes g rs)
      | .error e, _ | _, .error e => throw e
    let gen := numbered.map (fun (k, g) => (genModule k, g.text)) ++ probes.map fun p => (p.module, p.gen.text)
    let files := gen.map fun (m, text) => (sourcePath m, text)
    free (files.map (·.1))
    build "the generated Challenges and the output check's probes" files (gen.map (·.1))
    withImport a.chalModule fun env => do
      let approved ← ExceptT.mk (Output.obligationsOf env a.thm.toName)
      let check (module : String) (g : Output.Gen) : ExceptT String IO (List Output.OutProblem) := do
        let want ← ExceptT.adapt (s!"{g.what}: {·}") (ExceptT.mk (Output.wantTypes env approved g.wants))
        let (imps, found) := Output.theoremsOf (← Output.readOwnData module.toName)
        return Output.outProblems Output.sameType want g.imports imps found
      for (k, g) in numbered do
        let ps ← check (genModule k) g
        unless ps.isEmpty do
          throw (s!"{g.what}, as Lean built it, does not state what it must: " ++
            "; ".intercalate (ps.map (·.text)))
      for p in probes do
        let found := (← check p.module p.gen).map (·.key)
        unless p.expect.all found.contains do
          throw s!"the output check missed a known misstatement in {p.module}: expected {p.expect}, found {found}"
    IO.println (s!"generated Challenges (as Lean built them): {gens.length} state what they must, " ++
      s!"{probes.length} probes caught")
    return { a with checked := gens.map (·.text) }
  finally
    IO.FS.removeDirAll dir

def writeWorkspaces (env : Environment) (a : Approved) (casesDir out : System.FilePath)
    (cases : List String) (packages : Option ResolvedPackages) : IO (UInt32 × List Mutant) := do
  let mut code := 0
  let mut ms := #[]
  for name in cases do
    match ← (prepare env a casesDir name).run with
    | .error e => IO.eprintln s!"{clean name}: {clean e}"; code := 1
    | .ok p =>
      ms := ms.push p.mutant
      match prep p.mutant.rejects p.lint with
      | .written =>
        writeFiles a.toolchain (out / name) (p.approved ++ p.refutation.getD []) packages
        writeFiles a.toolchain (out / s!"{name}.holes") p.holes packages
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
  ("\nOBLIGATION                      BROKEN BY (refuted)" :: table ++
    titled "\nKNOWN GAPS (the approved Challenge still accepts the mutant)" gapLines ++
    titled ("\nUNEXPECTED SURVIVORS (the approved Challenge still accepts the mutant: an obligation is " ++
      "too weak, or the mutant changes nothing the obligations state)") (unexpected.map (clean ·.1)) ++
    titled "\nUNBROKEN OBLIGATIONS (no case refutes them: add a mutant case that breaks each)"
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

def readApproved (root : System.FilePath) (contract : Contract) (skip : String → Bool := fun _ => false) : ExceptT String IO Approved := do
  let core := root / "core"
  let toolchain ← IO.FS.readFile (root / "lean-toolchain")
  let files ← coreFiles core skip
  let [thm] := contract.targets.theorems
    | throw s!"the contract of {contract.challenge} must state one theorem, that every obligation holds"
  return { toolchain, core := files, contract, thm, defs := contract.targets.definitions,
           imports := implModules (files.map (·.1)) }

def runMain (args : List String) (seed : System.FilePath) : IO UInt32 := do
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
  let defaultDir := root / ".lake" / "mutants"
  -- A run under another contract keeps its logs and its shard record apart from the default's.
  let logDir := if cfg.contractName == ({} : Config).contractName then defaultDir
    else defaultDir / cfg.contractName
  let recordFile := logDir / "shard.tsv"
  if cfg.prepare.isNone && (← recordFile.pathExists) then IO.FS.removeFile recordFile
  let resolved ← try (resolvedPackages (root / "core")).run catch e => pure (.error (toString e))
  let packages ← match resolved with
    | .ok r => pure r
    | .error e => IO.eprintln e; return 2
  if packages.isSome then IO.eprintln "packages: read-only mount"
  let casesDir := cfg.casesDir
  IO.FS.createDirAll logDir
  let skip := match packages with
    | some r => inPackage r.rel.toString r.names
    | none => fun _ => false
  let a ← match ← (readApproved root cfg.contract skip).run with
    | .ok a => pure a
    | .error e => IO.eprintln s!"mitos-mutants: {clean e}"; return 2
  if let some r := packages then
    if overlapsSources r.rel a.core then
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
  let t0 ← IO.monoMsNow
  -- The test driver prepares beside a judging run in the same checkout, so each has its own log.
  let logName := if cfg.prepare.isSome then "prepare.log" else "challenge.log"
  let checked ← try (leanCheck a casesDir cases (logDir / logName) packages seed).run
    catch e => pure (.error (toString e))
  let a ← match checked with
  | .ok a =>
    let secs := ((← IO.monoMsNow) - t0 + 50) / 100
    IO.println s!"challenge: {a.thm} states {a.obligations.length} obligations ({secs / 10}.{secs % 10}s)"
    pure a
  | .error e =>
    IO.eprintln s!"mitos-mutants: {a.chalModule}: {clean e}"
    return 2
  let env ← try Lint.syntaxEnv catch e =>
    IO.eprintln s!"mitos-mutants: cannot load Lean's syntax for the lint: {clean (toString e)}"; return 2
  let scope := Scope.ofRun cfg.cases cfg.shard.isSome
  if let some out := cfg.prepare then
    let (code, ms) ← writeWorkspaces env a casesDir out cases packages
    let missing := scope.gaps (unclaimed a.names ms)
    for t in missing do
      IO.eprintln s!"{clean t}: no case with breaks= and no rejects= names this obligation"
    return if code == 0 && missing.isEmpty then 0 else 1
  let start ← IO.monoMsNow
  let w := caseWidth cases
  let preps ← cases.toArray.mapM fun name => do
    removeLogs (caseLogs logDir name)
    pure (name, ← (prepare env a casesDir name).run)
  let seen ← IO.mkRef []
  let control ← IO.mkRef Run.failed
  let builds ← IO.mkRef (#[] : Array (Except IO.Error BuildRun))
  let recorded ← IO.mkRef (#[] : Array Aggregate.CaseRecord)
  let jobs := jobsOf preps.size
  let jobsById := jobs.toArray
  -- `onReady` gets the builds in the order of `jobs`, so a case is settled when its last one comes.
  discard <| MitosGate.Parallel.runJobs cfg.jobs jobs (runBuild cfg a logDir packages seed preps seen)
    (hooks := { onReady := fun k r => do
      match jobsById[k]? with
      | none => pure ()
      | some .control =>
        let c ← IO.ofExcept r
        control.set (c.run.getD .failed)
        for l in c.kept do IO.println l
        IO.println (controlLine (← control.get))
        IO.println (headerLine w)
      | some (.case i b) =>
        builds.modify (·.push r)
        if b == .refutation then
          let some (name, prepared) := preps[i]? | return
          let c := settleCase prepared (← builds.get).toList
          builds.set #[]
          if let .ran _ _ x := c.judged then
            removeLogs ((Build.all.filter (!x.has ·)).map (·.log logDir name))
          let result : Result := { name, judged := c.judged }
          let cr : Aggregate.CaseRecord :=
            { result, ms := c.ms, kept := c.kept, evidence := ← rejectionEvidence logDir result }
          for l in caseLines w cr do IO.println l
          recorded.modify (·.push cr) })
  let control ← control.get
  let results : Array Result := (← recorded.get).map (·.result)
  let rs := results.toList
  let total := ((← IO.monoMsNow) - start) / 1000
  let (report, pass) := reportLines scope control cases rs a.names total
  for l in report do IO.println l
  if let some shard := cfg.shard then
    IO.FS.writeFile recordFile <| Aggregate.encode
      { shard, paranoid := cfg.paranoid, secs := total, control, theorems := a.names,
        cases := allCases, results := (← recorded.get).toList }
  return if pass then 0 else 1

def main (args : List String) : IO UInt32 := do
  let seed ← IO.FS.createTempDir
  try runMain args seed finally IO.FS.removeDirAll seed

open Lean Elab Command in
run_cmd do
  unless (← getEnv).contains `main do
    throwError "Main.lean declares no public `main`; the binary would link another one (#961 (b))"
