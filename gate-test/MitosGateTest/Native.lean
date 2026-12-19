module

public import MitosGate.SuitesCli
public import MitosGateTest.Driver

@[expose] public section

namespace MitosGateTest.Native

open MitosGate MitosGate.IndexMod MitosGate.SuitesRecord MitosGate.SuitesVerify
open System (FilePath)

/-- This is the launch table. The verifier has no access to the table. -/
def required : List String :=
  [".github/scripts/land-command/test_land.py", "gate/vendor-test.sh", "gate/workflow-tree-check.py"]

/-- Each obligation belongs to exactly one driver. An absent family has no
shards. An active family must have enough obligations for every residue. -/
def capacity (paths : List String) (count : Option Nat) : Bool :=
  match count with
  | none => paths.isEmpty
  | some n => decide (0 < n ∧ n ≤ paths.length)

def covers (inventory old new : List String) (before after : Option Nat) : Bool :=
  DecideList.sameNames inventory (old ++ new) && capacity old before && capacity new after

def partitions (paths : List String) : Option Nat → List (List String)
  | none => []
  | some n => if 0 < n then (List.range n).map (byMod paths n) else []

theorem capacity_spec {paths : List String} {n : Option Nat} (h : capacity paths n) :
    (partitions paths n).flatten.Perm paths ∧ ∀ shard ∈ partitions paths n, shard ≠ [] := by
  cases n with
  | none => simp [capacity] at h; simp [partitions, h]
  | some n =>
    simp [capacity] at h
    simp only [partitions, h.1, ↓reduceIte, ← List.flatMap_def]
    exact ⟨byMod_join_perm paths h.1, fun shard hs => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs
      exact byMod_ne_nil_of_length h.1 (List.mem_range.mp hk) h.2⟩

theorem coverage {inventory old new : List String} {before after : Option Nat}
    (h : covers inventory old new before after) :
    let shards := partitions old before ++ partitions new after
    shards.flatten.Perm inventory ∧ shards.flatten.Nodup ∧
      (∀ shard ∈ shards, shard ≠ []) ∧ (before = none → new.Perm inventory) := by
  simp only [covers, Bool.and_eq_true, DecideList.sameNames_iff] at h
  obtain ⟨⟨⟨nd, unique, same⟩, left⟩, right⟩ := h
  have both := ((List.perm_ext_iff_of_nodup nd unique).mpr same).symm
  have hp := ((capacity_spec left).1.append (capacity_spec right).1).trans both
  simp only [List.flatten_append]
  refine ⟨hp, hp.nodup_iff.mpr nd, ?_, ?_⟩
  · intro s hs
    exact (List.mem_append.mp hs).elim ((capacity_spec left).2 s) ((capacity_spec right).2 s)
  · intro off
    simp [off, capacity] at left
    simpa [left] using both

/-- The same selection API and order as the ordinary driver and the receiver. -/
def select (xs : List SuiteEntry) (s : Shard) : List SuiteEntry :=
  Plan.selectSuites xs (fun _ => true) s

theorem select_eq (xs : List SuiteEntry) (s : Shard) :
    select xs s = byMod xs s.modulus s.residue := by
  simp [select, Plan.selectSuites]

/-- Keep the two Python invocations and their flags. Lake has already built
mitos-gate, a dependency of mitos-test. Native children inherit cwd and env. -/
def command (root : FilePath) (path : String) : Array String :=
  if path == ".github/scripts/land-command/test_land.py" then #["/usr/bin/python3", "-IB", path, "-v"]
  else if path == "gate/workflow-tree-check.py" then
    #["/usr/bin/python3", path, (Workspace.gateBin root).toString]
  else #[(root / path).toString]

def timed (line : String) (ms : Nat) : String :=
  if ["ok ", "FAIL ", "not ok "].any (line.startsWith ·) then
    (line.dropEndWhile (fun c => c == '\n' || c == '\r')).toString ++ s!"  [{ms} ms]\n"
  else line

/-- Redirect both streams into one pipe, passing every path as data. Save
the original bytes, including non-UTF8 and a final line without a newline. -/
def launch (root : FilePath) (entry : SuiteEntry) (log : IO.FS.Handle) : IO Nat := do
  IO.println (ciLine s!"== {entry.path}")
  flushParentStdoutBeforeChild
  let started ← IO.monoMsNow
  -- exec in sh may interpret an executable text file with no shebang
  -- after ENOEXEC. Never let that turn a launch failure into success.
  if entry.path.endsWith ".sh" then
    let first ← IO.FS.withFile (root / entry.path) .read fun h => h.getLine
    unless first.startsWith "#!" && !(first.drop 2).trimAscii.isEmpty do
      log.putStr "could not start: missing interpreter\n"
      return 127
  let child ← IO.Process.spawn
    { cmd := "/bin/sh", cwd := some root, stdout := .piped,
      args := #["-c", "exec 2>&1; exec \"$@\"", "native"] ++ command root entry.path }
  let mut last := started
  let mut line := ByteArray.empty
  repeat
    let chunk ← child.stdout.read 8192
    if chunk.isEmpty then break
    log.write chunk
    for byte in chunk do
      line := line.push byte
      if byte == 10 then
        let now ← IO.monoMsNow
        let text := (String.fromUTF8? line).getD "[binary output]\n"
        let printed := timed text (now - last)
        if printed != text then last := now
        IO.print printed
        line := ByteArray.empty
  if !line.isEmpty then IO.print (timed ((String.fromUTF8? line).getD "[binary output]\n") ((← IO.monoMsNow) - last))
  let code ← child.wait
  IO.println s!"native: {entry.path} took {(← IO.monoMsNow) - started} ms (informational)"
  return code.toNat

/-- Require an existing real parent. Never follow a link in place of the new
directory or allow traversal through a missing path. -/
def fresh (raw : String) (dir : FilePath) : IO FilePath := do
  let temp ← IO.FS.realPath raw
  let some name := dir.fileName | throw <| IO.userError "missing output name"
  let parent ← IO.FS.realPath (dir.parent.getD ".")
  unless !raw.isEmpty && name != "." && name != ".." &&
      (parent == temp || parent.toString.startsWith (temp.toString ++ "/")) do
    throw <| IO.userError "output must be a fresh directory under RUNNER_TEMP"
  let out := parent / name
  IO.FS.createDir out
  return out

def checkOutput (dir : FilePath) : IO Unit := do
  unless (← IO.FS.realPath dir) == dir && (← CheatsRun.isSymlinkFree dir .dir) do
    throw <| IO.userError "native output moved during execution"

/-- Check every path and byte before each launch. With the same commit
and tree, the original blobs cannot change. Compare bytes directly to the
initial digest-checked copy, then redo full discovery before publication.
One shell invocation reports access bits for all paths, in argument order. -/
def snapshot (root : FilePath) (inventory : List SuiteEntry) : IO (List String × List ByteArray) := do
  let scripts := (← (root / "gate").readDir).toList.filterMap fun e =>
    if !e.fileName.startsWith "." && e.fileName.endsWith "-test.sh" then some e.fileName else none
  let paths := inventory.map fun entry => root / entry.path
  let modes ← Workspace.runProc "/bin/sh"
    (#["-c", "for f do if test -x \"$f\"; then echo x; else echo -; fi; done", "native"] ++
      (paths.map (·.toString)).toArray)
  let expected := String.join (inventory.map fun entry => if entry.path.endsWith ".sh" then "x\n" else "-\n")
  unless modes.exitCode == 0 && modes.stdout == expected do
    throw <| IO.userError "native executable mode changed during execution"
  let contents ← paths.mapM fun path => do
    unless (← IO.FS.realPath path) == path && (← CheatsRun.isSymlinkFree path .file) do
      throw <| IO.userError s!"linked or nonregular native child: {path}"
    IO.FS.readBinFile path
  return (DecideList.sortStrings scripts, contents)

def execute (root : FilePath) (discover : IO (List SuiteEntry)) (obligations : List String) (shard : Shard)
    (temp : String) (out : FilePath) (runId : Option String) : IO UInt32 := do
  let id ← Driver.identity root runId
  let inventory ← discover
  if inventory.isEmpty then throw <| IO.userError "the suite inventory is empty"
  let paths := inventory.map (·.path)
  unless covers obligations [] paths none (some shard.modulus) do
    throw <| IO.userError "a shard would be empty or an obligation duplicated"
  let original ← snapshot root inventory
  for entry in inventory, bytes in original.2 do
    unless (← ContentId.sha256Hex bytes) == entry.digest.val do
      throw <| IO.userError s!"changed native child: {entry.path}"
  let dir ← fresh temp out
  let recheck := do
    checkOutput dir
    unless (← Driver.identity root runId) == id && (← snapshot root inventory) == original do
      throw <| IO.userError "checkout or inventory changed during execution"
  let mut rows := #[]
  for entry in select inventory shard do
    recheck
    let name := logFileName rows.size
    let status ← IO.FS.withFile (dir / name) .writeNew fun log => launch root entry log
    if safe : isSafeField name then
      rows := rows.push (⟨entry.path, entry.digest, status, name, entry.safe, safe⟩ : RecordedRow)
    else throw <| IO.userError "unsafe log name"
  recheck
  unless (← discover) == inventory do throw <| IO.userError "native inventory changed"
  let record : ShardRecord := ⟨recordVersion, id, shard, rows.toList⟩
  IO.FS.withFile (dir / "record.tmp") .writeNew fun h => h.putStr (renderRecord record)
  IO.FS.rename (dir / "record.tmp") (dir / "record.tsv")
  for r in rows do
    if r.exitCode != 0 then IO.eprintln (ciLine s!"native: {r.path} exited {r.exitCode}")
  return if rows.all (·.exitCode == 0) then 0 else 1

/-- Land creates real scratch Git commits. Their timestamps vary, so compare
the messages with just those object IDs and unittest seconds elided. The actual
checkout SHA is checked separately in each record. Keep both raw files intact. -/
def fixtureMessage (line : String) : String :=
  let sha (s : String) := if isLowerHex 40 s then "<commit>" else s
  match line.splitOn " " with
  | "Merge" :: "request" :: attempt :: "for" :: "PR" :: "29" :: "at" :: hash :: "HTTP" :: status =>
    if hash.endsWith ":" then
      s!"Merge request {attempt} for PR 29 at {sha (hash.dropEnd 1).toString}: HTTP " ++ " ".intercalate status
    else line
  | ["Merge", "request", id, "is", "pending", "for", "PR", "29", "at", hash] =>
    s!"Merge request {id} is pending for PR 29 at {sha hash}"
  | ["GitHub", "confirms", "PR", "29", "merged", "at", hash] =>
    s!"GitHub confirms PR 29 merged at {sha hash}"
  | ["Published", "PR", "29", "from", old, "to", new, "on", "base", base] =>
    s!"Published PR 29 from {sha old} to {sha new} on base {sha base}"
  | "Land" :: "publish" :: "stopped:" :: "the" :: "PR" :: "branch" :: "moved" :: "to" :: hash ::
      "before" :: "Land's" :: "push," :: rest =>
    s!"Land publish stopped: the PR branch moved to {sha hash} before Land's push, " ++ " ".intercalate rest
  | ["Ran", n, "tests", "in", secs] =>
    if secs.endsWith "s" && (secs.dropEnd 1).toString.all (fun c => c.isDigit || c == '.') then
      s!"Ran {n} tests" else line
  | _ => line

def comparable (text : String) : String :=
  "\n".intercalate ((text.splitOn "\n").map fun line =>
    match line.splitOn " ... " with
    | [name, message] => name ++ " ... " ++ fixtureMessage message
    | _ => fixtureMessage line)

/-- Shadow execution only. Compare the two independently checked records,
including the one-to-one mapping from wrappers to actual children. -/
def compareRun (root before after : FilePath) (sh : Shard) (runId : Option String) : IO Unit := do
  let id ← Driver.identity root runId
  let read (dir : FilePath) (inventory : List SuiteEntry) := do
    let .present _ record files ← SuitesCli.readSlot dir | throw <| IO.userError "missing native evidence"
    let slot := ShardSlot.present (expectedDirName "gate-tests" sh.residue) record files
    let .ok paths := checkSlot "gate-tests" id (byMod inventory sh.modulus sh.residue) sh.residue sh.modulus slot
      | throw <| IO.userError "invalid native evidence"
    pure paths
  let old ← read before (← SuitesCli.discoverInventory root gateScripts)
  let new ← read after (← SuitesCli.nativeInventory root)
  let mapped := old.map fun path =>
    if path == "gate/land-command-test.sh" then ".github/scripts/land-command/test_land.py"
    else if path == "gate/workflow-tree-test.sh" then "gate/workflow-tree-check.py"
    else path
  unless mapped == new do throw <| IO.userError "native assignment mismatch"
  for (path, pos) in new.zipIdx do
    let a ← IO.FS.readBinFile (before / logFileName pos)
    let b ← IO.FS.readBinFile (after / logFileName pos)
    if a != b then
      unless path == ".github/scripts/land-command/test_land.py" &&
          comparable (← IO.FS.readFile (before / logFileName pos)) ==
          comparable (← IO.FS.readFile (after / logFileName pos)) do
        throw <| IO.userError s!"different raw logs for {path}"
    IO.println s!"native parity: {path} (assignment, records and logs)"

def run (root : FilePath) (args : List String) : IO UInt32 := do
  let (compareDir, rest) := match args with
    | "--compare" :: d :: rest => (some d, rest)
    | _ => (none, args)
  let .ok opts := Plan.parseArgs rest | IO.eprintln Plan.usage; return 2
  unless opts.suites.isEmpty && opts.jobs.isNone do IO.eprintln Plan.usage; return 2
  let sh := opts.shard.getD Plan.allShard
  try
    let discover := SuitesCli.nativeInventory root
    if opts.list then
      let inventory ← discover
      unless covers required [] (inventory.map (·.path)) none (some sh.modulus) do
        throw <| IO.userError "invalid native inventory or empty shard"
      for entry in select inventory sh do IO.println entry.path
      return 0
    let some dir := opts.recordDir
      | IO.eprintln "mitos-test --native needs --record-dir"; return 2
    let runId ← IO.getEnv "GITHUB_RUN_ID"
    let some temp ← IO.getEnv "RUNNER_TEMP" | throw <| IO.userError "missing RUNNER_TEMP"
    let code ← execute root discover required sh temp dir runId
    if code == 0 then
      if let some old := compareDir then compareRun root old dir sh runId
    return code
  catch e =>
    IO.eprintln (ciLine s!"native: {e}")
    return 1

end MitosGateTest.Native
