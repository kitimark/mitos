module

public import MitosGate.CheatsRun
public import MitosGate.ContentId
public import MitosGate.DecideList
public import MitosGate.IndexMod
public import MitosGate.ShardAggregate
public import MitosGate.SuitesAudit
public import MitosGate.SuitesRecord
public import MitosGate.SuitesVerify
public import MitosGate.Util
public import Mathlib.Data.List.Sort
import all MitosGate.Base.Text
import all Init.Data.Repr

public section

namespace MitosGate.SuitesCli

open MitosGate.DecideList
open MitosGate.IndexMod
open MitosGate.ShardAggregate
open MitosGate.SuitesRecord
open MitosGate.SuitesVerify

structure VerifyFlags where
  dirPrefix : Option String := none
  native : Bool := false
  rootDir : Option String := none
  jobs : List JobStatus := []
  shards : Option Nat := none
  dirs : List String := []
  deriving DecidableEq, Repr

@[expose] def parseJobSpec (spec : String) : Option JobStatus :=
  match spec.toList.span (· != '=') with
  | (nameChars, '=' :: restChars) =>
    if nameChars.isEmpty then none
    else some ⟨String.ofList nameChars, Conclusion.parse (String.ofList restChars)⟩
  | _ => none

@[expose] def isFlag (s : String) : Bool :=
  match s.toList with
  | '-' :: _ => true
  | _ => false

@[expose] def parseVerifyGo (rest : List String) (a : VerifyFlags) : Except String VerifyFlags :=
  match rest with
  | [] => .ok a
  | "--native" :: more =>
    if a.native then .error "--native is given twice"
    else parseVerifyGo more { a with native := true }
  | "--prefix" :: v :: more =>
    if a.dirPrefix.isSome then .error "--prefix is given twice"
    else if v.isEmpty then .error "--prefix must be non-empty"
    else parseVerifyGo more { a with dirPrefix := some v }
  | "--root" :: v :: more =>
    if a.rootDir.isSome then .error "--root is given twice"
    else if v.isEmpty then .error "--root must be non-empty"
    else parseVerifyGo more { a with rootDir := some v }
  | "--job" :: v :: more =>
    match parseJobSpec v with
    | none => .error s!"--job {v} must be NAME=STATUS with non-empty NAME"
    | some js => parseVerifyGo more { a with jobs := a.jobs ++ [js] }
  | "--shards" :: v :: more =>
    if a.shards.isSome then .error "--shards is given twice"
    else
      match IndexMod.parseCanonNat v with
      | some n =>
        if n == 0 then .error "--shards must be a positive integer"
        else parseVerifyGo more { a with shards := some n }
      | none => .error s!"--shards {v} must be a positive integer"
  | flag :: more =>
    if isFlag flag then .error ("unknown or incomplete option " ++ flag)
    else
      match more.find? isFlag with
      | some bad => .error ("unknown or incomplete option " ++ bad)
      | none => .ok { a with dirs := a.dirs ++ (flag :: more) }

@[expose] def parseVerifyArgs (args : List String) : Except String VerifyFlags :=
  parseVerifyGo args {}

def decExcept [DecidableEq ε] [DecidableEq α] : (a b : Except ε α) → Decidable (a = b)
  | .ok a, .ok b =>
    if h : a = b then isTrue (congrArg Except.ok h) else isFalse (fun he => h (Except.ok.inj he))
  | .error a, .error b =>
    if h : a = b then isTrue (congrArg Except.error h) else isFalse (fun he => h (Except.error.inj he))
  | .ok _, .error _ => isFalse (by intro h; cases h)
  | .error _, .ok _ => isFalse (by intro h; cases h)

local instance [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := decExcept

theorem parseVerifyRejectsOptionAfterDir :
    parseVerifyArgs ["--job", "gate-tests=success", "--shards", "3", "d0", "--prefix", "x"] =
      .error "unknown or incomplete option --prefix" := by
  decide

theorem parseVerifyAcceptsEmptyJobStatus :
    parseVerifyArgs ["--job", "checks-eval=", "--job", "gate-tests=success", "--shards", "3", "d0"] =
      .ok {
        jobs := [⟨"checks-eval", .other "unset"⟩, ⟨"gate-tests", .success⟩]
        shards := some 3
        dirs := ["d0"]
      } := by
  decide

theorem parseVerifyNative :
    parseVerifyArgs ["--native", "--shards", "1", "gate-tests-0"] =
      .ok { native := true, shards := some 1, dirs := ["gate-tests-0"] } := by
  decide

theorem parseVerifyRejectsDuplicateNative :
    parseVerifyArgs ["--native", "--native"] = .error "--native is given twice" := by
  decide

theorem parseVerifyRejectsZeroShards :
    parseVerifyArgs ["--job", "gate-tests=success", "--shards", "0", "d0"] =
      .error "--shards must be a positive integer" := by
  decide

private def gitBytes (root : System.FilePath) (args : Array String) : IO ByteArray := do
  flushParentStdoutBeforeChild
  let child ← IO.Process.spawn {
    cmd := "git"
    args := #["-C", root.toString] ++ args
    stdin := .null
    stdout := .piped
    stderr := .piped
  }
  let out ← IO.asTask child.stdout.readBinToEnd .dedicated
  let err ← child.stderr.readToEnd
  let code ← child.wait
  let out ← IO.ofExcept out.get
  if code != 0 then
    throw <| IO.userError s!"git {args.toList.headD ""} failed (exit {code}): {trim err}"
  return out

private def splitBytes (sep : UInt8) (b : ByteArray) : List ByteArray := Id.run do
  let mut out : Array ByteArray := #[]
  let mut start := 0
  for i in [:b.size] do
    if b[i]! == sep then
      out := out.push (b.extract start i)
      start := i + 1
  out := out.push (b.extract start b.size)
  return out.toList

private def splitFirstByte (sep : UInt8) (b : ByteArray) : Option (ByteArray × ByteArray) := Id.run do
  for i in [:b.size] do
    if b[i]! == sep then
      return some (b.extract 0 i, b.extract (i + 1) b.size)
  return none

private def readIdentity (root : System.FilePath) : IO CheckoutIdentity := do
  let runStr := (← IO.getEnv "GITHUB_RUN_ID").getD ""
  if hrun : isPosDecimal runStr = true then
    let commitBytes ← gitBytes root #["rev-parse", "HEAD"]
    let treeBytes ← gitBytes root #["rev-parse", "HEAD^{tree}"]
    let some commitRaw := String.fromUTF8? commitBytes
      | throw <| IO.userError "the checkout has no supported commit/tree identity"
    let some treeRaw := String.fromUTF8? treeBytes
      | throw <| IO.userError "the checkout has no supported commit/tree identity"
    let commitStr := trim commitRaw
    let treeStr := trim treeRaw
    if hcommit : isLowerHex 40 commitStr = true then
      if htree : isLowerHex 40 treeStr = true then
        return ⟨⟨runStr, hrun⟩, ⟨commitStr, hcommit⟩, ⟨treeStr, htree⟩⟩
      else
        throw <| IO.userError "the checkout has no supported commit/tree identity"
    else
      throw <| IO.userError "the checkout has no supported commit/tree identity"
  else
    throw <| IO.userError "GITHUB_RUN_ID is not a positive decimal run id"

private def isExecutable (p : System.FilePath) : IO Bool := do
  let out ← runOutput "test" #["-x", p.toString]
  return out.exitCode == 0

/-- A suite's file name in the inventory's directory: not hidden, and ending in the suffix. -/
private def isSuiteName (spec : InventorySpec) (name : String) : Bool :=
  !name.startsWith "." && name.endsWith spec.suffix

/-- The suites of `spec` in the checkout at `root`, sorted by name, each with the SHA-256 of its
bytes. It refuses unless the directory's suites are those of Git `HEAD`, byte for byte. A script
must be executable in both; a Lean suite must be a plain file, and its directory may hold nothing
but Lean suites, in the checkout and in `HEAD`. -/
def discoverInventory (root : System.FilePath) (spec : InventorySpec)
    (onlyName : Option String := none) :
    IO (List SuiteEntry) := do
  -- The two interpreted children live alongside other Python sources.
  let matchesName := fun name => onlyName.elim (isSuiteName spec name) (· == name)
  let suiteDir := root / spec.dir
  if onlyName.isSome then
    let mut parent := root
    for part in spec.dir.splitOn "/" do
      parent := parent / part
      unless ← CheatsRun.isSymlinkFree parent .dir do
        throw <| IO.userError s!"linked or missing suite parent: {parent}"
  match ← suiteDir.symlinkMetadata.toBaseIO with
  | .ok md =>
    unless md.type == .dir do
      throw <| IO.userError s!"{spec.dir} directory is not a regular directory"
  | .error _ =>
    throw <| IO.userError s!"{spec.dir} directory is not a regular directory"
  let entries ← suiteDir.readDir
  let mut rawNames : List String := []
  for e in entries do
    if matchesName e.fileName then
      rawNames := rawNames ++ [e.fileName]
    else if !spec.script && onlyName.isNone then
      throw <| IO.userError s!"not a Lean suite file: {spec.dir}/{e.fileName}"
  let names := rawNames.insertionSort (· ≤ ·)
  let mut suites : List SuiteEntry := []
  for name in names do
    let filePath := suiteDir / name
    let relPath := spec.dir ++ "/" ++ name
    match ← filePath.symlinkMetadata.toBaseIO with
    | .ok md =>
      if md.type != .file || (spec.script && !(← isExecutable filePath)) then
        throw <| IO.userError <|
          if spec.script then s!"not an executable regular suite: {name}"
          else s!"not a regular suite file: {relPath}"
    | .error _ =>
      throw <| IO.userError <|
        if spec.script then s!"not an executable regular suite: {name}"
        else s!"not a regular suite file: {relPath}"
    if onlyName.isSome && !spec.script && (← isExecutable filePath) then
      throw <| IO.userError s!"unexpected executable mode for {relPath}"
    let rawBytes ← IO.FS.readBinFile filePath
    let digestStr ← ContentId.sha256Hex rawBytes
    if hsafe : isSafeField relPath = true then
      if hdig : isLowerHex 64 digestStr = true then
        suites := suites ++ [⟨relPath, ⟨digestStr, hdig⟩, hsafe⟩]
      else
        throw <| IO.userError s!"invalid sha256 digest for {relPath}"
    else
      throw <| IO.userError s!"unsafe suite path: {relPath}"
  let lsTreeBytes ← gitBytes root #["ls-tree", "-z", s!"HEAD:{spec.dir}"]
  let records := (splitBytes 0 lsTreeBytes).filter (!·.isEmpty)
  let mut tracked : List String := []
  for rec in records do
    let some (metaBytes, nameBytes) := splitFirstByte 9 rec
      | throw <| IO.userError "malformed git ls-tree record"
    let some metaStr := String.fromUTF8? metaBytes
      | throw <| IO.userError "non-UTF-8 git ls-tree metadata"
    let some name := String.fromUTF8? nameBytes
      | throw <| IO.userError "non-UTF-8 suite filename in git HEAD"
    let relPath := spec.dir ++ "/" ++ name
    if matchesName name then
      let wantMode := if spec.script then "100755" else "100644"
      match metaStr.splitOn " " with
      | mode :: objType :: _ =>
        if mode != wantMode || objType != "blob" then
          throw <| IO.userError <|
            if spec.script then s!"suite is not executable in the checkout: {relPath}"
            else s!"suite is not a regular file in the checkout: {relPath}"
      | _ =>
        throw <| IO.userError s!"malformed git ls-tree metadata for {relPath}"
      tracked := tracked ++ [relPath]
    else if !spec.script && onlyName.isNone then
      throw <| IO.userError s!"not a Lean suite file in the checkout: {relPath}"
  unless DecideList.sameNames (suites.map (·.path)) tracked do
    throw <| IO.userError "suite inventory differs from Git HEAD"
  for suite in suites do
    let headBytes ← gitBytes root #["show", s!"HEAD:{suite.path}"]
    let headDigest ← ContentId.sha256Hex headBytes
    unless headDigest == suite.digest.val do
      throw <| IO.userError s!"suite differs from the checkout: {suite.path}"
  return suites

/-- The receiver rebuilds the list from the checkout, independently of the
driver's argv table and the paths in any record. Keep checking for stray
shell children after the last such suite moved to the Lean inventory. -/
def nativeInventory (root : System.FilePath) : IO (List SuiteEntry) := do
  let land ← discoverInventory root ⟨".github/scripts/land-command", ".py", false⟩ (some "test_land.py")
  let scripts ← discoverInventory root gateScripts
  let workflow ← discoverInventory root ⟨"gate", ".py", false⟩ (some "workflow-tree-check.py")
  unless land.length == 1 && workflow.length == 1 && scripts.isEmpty do
    throw <| IO.userError "native child inventory differs from the required tests"
  return land ++ workflow

def readSlot (dir : System.FilePath) : IO ShardSlot := do
  match ← dir.symlinkMetadata.toBaseIO with
  | .error _ => return .absent
  | .ok md =>
    if md.type != .dir then
      return .notRegularDir
    let entries ← dir.readDir
    let mut regularFiles : List String := []
    for e in entries do
      match ← e.path.symlinkMetadata.toBaseIO with
      | .ok emd =>
        if emd.type != .file then
          return .hasNonRegularEntry
        regularFiles := regularFiles ++ [e.fileName]
      | .error _ =>
        return .hasNonRegularEntry
    unless regularFiles.contains "record.tsv" do
      return .missingRecord
    let rawBytes ← IO.FS.readBinFile (dir / "record.tsv")
    match String.fromUTF8? rawBytes with
    | none => return .badRecord .missingHeader
    | some raw =>
      match SuitesRecord.parseRecord raw with
      | .error err => return .badRecord err
      | .ok rec =>
        let dirName := dir.fileName.getD ""
        return .present dirName rec regularFiles

private def hasDotComponent (p : System.FilePath) : Bool :=
  p.components.any fun c => c == "." || c == ".."

private def readParentAndSlots (rawDirs : List String) : IO (List String × List ShardSlot) := do
  let cwd ← IO.currentDir
  let mut absDirs : List System.FilePath := []
  for d in rawDirs do
    let stripped := CheatsRun.withoutTrailingSep (System.FilePath.mk d)
    if hasDotComponent stripped then
      throw <| IO.userError s!"shard directory path must not contain '.' or '..': {d}"
    let abs := CheatsRun.withoutTrailingSep (if stripped.isAbsolute then stripped else cwd / stripped)
    if hasDotComponent abs then
      throw <| IO.userError s!"shard directory path must not contain '.' or '..': {d}"
    absDirs := absDirs ++ [abs]
  unless DecideList.nodupList (absDirs.map (·.toString)) do
    throw <| IO.userError "expected unique shard directories"
  let some firstDir := absDirs.head?
    | throw <| IO.userError "expected at least one shard directory"
  let some rawParent := firstDir.parent
    | throw <| IO.userError "shard directories must share one regular parent"
  let parent := CheatsRun.withoutTrailingSep rawParent
  for d in absDirs do
    match d.parent with
    | none => throw <| IO.userError "shard directories must share one regular parent"
    | some p =>
      unless CheatsRun.withoutTrailingSep p == parent do
        throw <| IO.userError "shard directories must share one regular parent"
  match ← parent.symlinkMetadata.toBaseIO with
  | .ok md =>
    unless md.type == .dir do
      throw <| IO.userError "shard directories must share one regular parent"
  | .error _ =>
    throw <| IO.userError "shard directories must share one regular parent"
  let parentEntries := (← parent.readDir).toList.map (·.fileName)
  let mut slots : List ShardSlot := []
  for d in absDirs do
    slots := slots ++ [← readSlot d]
  return (parentEntries, slots)

/-- Check an engineering suite's raw log independently of the exit status. Read its
trailing newline, summary and checks backwards, then compare the path with the
verified row. No console timings enter the evidence. -/
@[expose] def toolLog (path : String) (lines : List String) : Bool :=
  match lines with
  | header :: rest =>
    match rest.reverse with
    | "" :: summary :: checks =>
      header == ciLine s!"== {path}" && !checks.isEmpty && checks.all (·.startsWith "ok   ") &&
        summary == s!"{checks.length} passed, 0 failed"
    | _ => false
  | [] => false

theorem toolLog_passes {path : String} {header summary : String} {checks : List String} :
    toolLog path (header :: ("" :: summary :: checks).reverse) = true ↔
      header = ciLine s!"== {path}" ∧ checks ≠ [] ∧
      (∀ check ∈ checks, check.startsWith "ok   " = true) ∧
      summary = s!"{checks.length} passed, 0 failed" := by
  simp [toolLog, List.all_eq_true, and_assoc]

/-- The retired native vendor child was mandatory. Deleting its replacement
from Git and omitting the row must still fail even if discovery agrees.
Only open logs after `verdict` verified paths, digests, exits and coverage. -/
private def checkLeanLogs (dirs : List String) (slots : List ShardSlot) : IO Unit := do
  let vendor := "gate-test/MitosGateTest/Suite/Vendor.lean"
  let mut seen := false
  for d in dirs, slot in slots do
    let .present _ record _ := slot | throw <| IO.userError "missing shard"
    for row in record.rows do
      if row.path == vendor then seen := true
      if row.path == vendor || row.path.startsWith "tools/" then
        let text ← IO.FS.readFile (System.FilePath.mk d / row.logFile)
        unless toolLog row.path (text.splitOn "\n") do
          throw <| IO.userError s!"invalid suite log for {row.path}"
  unless seen do throw <| IO.userError s!"missing required suite {vendor}"

def verifyCli (args : List String) (usage : String) : IO UInt32 := do
  match parseVerifyArgs args with
  | .error e =>
    IO.eprintln (ciLine e)
    IO.eprintln usage
    return 2
  | .ok flags =>
    let some count := flags.shards
      | IO.eprintln (ciLine "suites verify needs --shards <n>"); return 2
    if flags.jobs.isEmpty then
      IO.eprintln (ciLine "suites verify needs at least one --job NAME=STATUS")
      return 2
    if flags.dirs.isEmpty then
      IO.eprintln (ciLine "suites verify needs one directory per shard")
      return 2
    let dirPrefix := flags.dirPrefix.getD "gate-tests"
    if flags.native && dirPrefix != "gate-tests" then
      IO.eprintln "--native requires the gate-tests prefix"
      return 2
    let some specs := inventoryFor dirPrefix
      | IO.eprintln (ciLine s!"suites verify has no inventory for --prefix {dirPrefix}: it knows gate-tests, lean-tests and run-tests")
        return 2
    let cwd ← IO.currentDir
    let root := match flags.rootDir with
      | none => cwd
      | some r =>
        let p := System.FilePath.mk r
        if p.isAbsolute then p else cwd / p
    try
      let expectedId ← readIdentity root
      -- Verify each directory against HEAD separately, then partition the combined
      -- inventory once. Restarting the shard numbering at a root would lose coverage.
      let groups ← if flags.native then do
          pure [← nativeInventory root]
        else specs.mapM (discoverInventory root)
      if groups.any List.isEmpty then throw <| IO.userError "empty suite directory"
      let inventory := groups.flatten
      let (parentEntries, shards) ← readParentAndSlots flags.dirs
      let input : VerifyInput := {
        dirPrefix, jobs := flags.jobs, expectedId, count, parentEntries, inventory, shards
      }
      match SuitesVerify.verdict input with
      | .accept n c =>
        if dirPrefix == "lean-tests" then checkLeanLogs flags.dirs shards
        IO.println (ciLine (VerifyVerdict.render dirPrefix (.accept n c)))
        return 0
      | why =>
        IO.eprintln (ciLine (VerifyVerdict.render dirPrefix why))
        return 1
    catch e =>
      IO.eprintln (ciLine s!"{dirPrefix}: {e}")
      return 1

def cli (args : List String) (usage : String) : IO UInt32 := do
  match args with
  | "verify" :: rest => verifyCli rest usage
  | _ =>
    IO.eprintln usage
    return 2

end MitosGate.SuitesCli
