module

public import MitosRun.Execution
public import Std.Data.HashMap

@[expose] public section

/-!
A private, local snapshot per plugin. A worker sees only file bytes. Cache its
successful marks by those bytes, never the caller's repository, path, revision or fact IDs.
Selection still runs through the gate on every scan. Only misses reach extract run.
-/

namespace MitosRun.ResultCache

open Mitos
open Lean (Json)
open System (FilePath)

abbrev Row := FileRow × Option (Source × List Run.Mark)
abbrev Index := Std.HashMap String (List Run.Mark)

/-- Fill the holes with fresh answers in order. Reject too few or too many answers. -/
def fill {α : Type} (slots : List (Option α)) (fresh : List α) (acc : List α := []) :
    Option (List α) :=
  match slots, fresh with
  | [], [] => some acc.reverse
  | [], _ | none :: _, [] => none
  | some x :: xs, ys => fill xs ys (x :: acc)
  | none :: xs, y :: ys => fill xs ys (y :: acc)

/-- For any mix of hits and misses, retaining the hits and computing only the misses
gives exactly the original traversal, including repeated inputs. -/
theorem fill_partition {α β : Type} (hit : α → Bool) (f : α → β) (xs : List α) (acc : List β) :
    fill (xs.map fun x => if hit x then some (f x) else none)
      ((xs.filter fun x => !hit x).map f) acc = some (acc.reverse ++ xs.map f) := by
  induction xs generalizing acc with
  | nil => simp [fill]
  | cons x xs ih =>
    cases hx : hit x <;> simp [hx, fill, ih]

/-- Check the complete NUL-delimited coreutils output including the echoed path. -/
def digestOf (path line : String) : Option String :=
  let d := (line.take 64).toString
  if validDigest d && line == d ++ "  " ++ path then some d else none

theorem digestOf_ok {path line d : String} (h : digestOf path line = some d) :
    validDigest d ∧ line = d ++ "  " ++ path := by
  simp only [digestOf] at h
  split at h
  · rename_i he
    cases h
    simpa using he
  · contradiction

/-- Hash the runner's numbered work files in bounded argument lists. -/
def hashes (paths : List String) : IO (List String) := do
  let mut result := #[]
  for group in chunks 65536 listCost paths do
    let (code, out, err) ← callProcess "sha256sum" (#["--zero", "--"] ++ group.toArray)
    let lines := out.splitOn "\x00"
    unless code == 0 && lines.length == group.length + 1 && lines.getLast? == some "" do
      throw (IO.userError s!"sha256sum failed: {err}")
    for path in group, line in lines do
      let some d := digestOf path line | throw (IO.userError "unexpected sha256sum output")
      result := result.push d
  return result.toList

def digest (path : FilePath) : IO String := do
  let [d] ← hashes [path.toString] | throw (IO.userError "expected one digest")
  return d

/-- Adapter to the standard SHA-256 implementation for a stream of buffers.
Each decimal byte length is followed by LF and exactly that many bytes. No source
text goes in argv or in the response. The interpreter ignores user imports. -/
def hashStream := r#"import hashlib, sys
f = sys.stdin.buffer
while line := f.readline():
    size = int(line)
    data = f.read(size)
    if len(data) != size:
        sys.exit(1)
    print(hashlib.sha256(data).hexdigest())
"#

/-- Check every digest and the response count before associating any with an input. -/
def readDigests (count : Nat) (out : String) : Option (List String) :=
  let ds := (out.splitOn "\n").dropLast
  if ds.length == count && ds.all validDigest && out.endsWith "\n" then some ds else none

theorem readDigests_ok {n : Nat} {out : String} {ds : List String}
    (h : readDigests n out = some ds) :
    ds.length = n ∧ ∀ d ∈ ds, validDigest d := by
  simp only [readDigests] at h
  split at h
  · rename_i ok
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
    exact ok.1
  · contradiction

/-- IO glue. Feed and drain concurrently so output larger than a pipe cannot
block a writer. On hosts without this adapter the caller hashes staged files. -/
def streamHashes (sources : List Source) : IO (List String) := do
  if sources.isEmpty then return []
  let child ← IO.Process.spawn
    { cmd := "python3", args := #["-I", "-S", "-c", hashStream],
      stdin := .piped, stdout := .piped, stderr := .piped }
  let (stdin, child) ← child.takeStdin
  let feed ← IO.asTask (do
    for src in sources do
      stdin.putStr (toString src.text.utf8ByteSize ++ "\n")
      stdin.write src.text.toUTF8
    stdin.flush) .dedicated
  let err ← IO.asTask child.stderr.readToEnd .dedicated
  let out ← child.stdout.readToEnd
  let code ← child.wait
  let fed ← IO.wait feed
  let _ ← IO.wait err
  let some ds := readDigests sources.length out | throw (IO.userError "invalid digest stream")
  unless code == 0 && fed.isOk do throw (IO.userError "SHA-256 stream failed")
  return ds

/-- `inputs` is the gate's digest of the plugin, the models, the toolchain, the manifests and core
(`extract digest`), computed for this scan. The gate binary also
covers the worker harness. Change the version when the snapshot semantics change. -/
def header (plugin inputs gate : String) : String :=
  s!"mitos-results-v2 {plugin} {inputs} {gate}"

def decode (types : List ObsType) (expected text : String) : Except String Index := do
  let first :: lines := text.splitOn "\n" | throw "empty snapshot"
  unless first == expected do throw "different inputs"
  let mut index : Index := {}
  for line in lines do
    let key := (line.take 64).toString
    unless validDigest key do throw "bad content digest"
    let json ← Json.parse (line.drop 64).toString
    let ms ← (← json.getArr?).toList.mapM parseMark
    if (marksProblem types ms).isSome then throw "invalid marks"
    index := index.insert key ms
  return index

/-- Only store successful responses with readable spans, including empty successes. -/
def reusable (types : List ObsType) (src : Source) (ms : List Run.Mark) : Bool :=
  (marksProblem types ms).isNone &&
    ms.all fun m => m.fields.all fun f => (spanText f.2 src.text).isSome

theorem reusable_iff (types : List ObsType) (src : Source) (ms : List Run.Mark) :
    reusable types src ms ↔ marksProblem types ms = none ∧
      ∀ m ∈ ms, ∀ f ∈ m.fields, (spanText f.2 src.text).isSome := by
  simp [reusable, List.all_eq_true]

def encode (types : List ObsType) (context : String) (keys : List String) (rows : List Row) :
    String := Id.run do
  let mut parts := #[context]
  for key in keys, row in rows do
    if let some (src, ms) := row.2 then
      if reusable types src ms then
        parts := parts.push ("\n" ++ key ++ (Json.arr (ms.toArray.map markJson)).compress)
  return String.join parts.toList

/-- Check a private copy so a concurrent publication cannot change bytes between hashing
and parsing. The checksum detects damage. The directory must be trusted by the caller. -/
def load (dir work : FilePath) (accepted : Plugin) (context : String) : IO Index := do
  let plugin := accepted.name
  let file := dir / (plugin ++ ".marks")
  try
    let copy := work / (plugin ++ ".snapshot")
    let bytes ← IO.FS.readBinFile file
    IO.FS.writeBinFile copy bytes
    unless (← digest copy) == (← IO.FS.readFile (dir / (plugin ++ ".sha256"))) do
      throw (IO.userError "checksum mismatch")
    let some text := String.fromUTF8? bytes | throw (IO.userError "bad encoding")
    return (decode accepted.types context text).toOption.getD {}
  catch e =>
    if ← file.pathExists then IO.eprintln s!"mitos-run: ignoring {plugin} snapshot: {e}"
    return {}

def save (dir : FilePath) (plugin text : String) : IO Unit := do
  IO.FS.createDirAll dir
  let tmp := dir / s!".{plugin}-{← IO.Process.getPID}-{← IO.monoNanosNow}"
  IO.FS.createDir tmp
  try
    IO.FS.writeFile (tmp / "marks") text
    IO.FS.writeFile (tmp / "digest") (← digest (tmp / "marks"))
    IO.FS.rename (tmp / "marks") (dir / (plugin ++ ".marks"))
    IO.FS.rename (tmp / "digest") (dir / (plugin ++ ".sha256"))
  finally
    IO.FS.removeDirAll tmp

def lookup (plugin : Plugin) (index : Index) (src : Source) (key : String) : Option Row := do
  let ms ← index[key]?
  guard (reusable plugin.types src ms)
  return judgeOne plugin src ⟨src.work, "ok", ms⟩

/-- IO glue. Keep selection and admission on both paths. Cache failures never catch an
extraction error. Publish only when there were misses. -/
def run (dir work : FilePath) (called : Plugin) (gate : String) (srcs : List Source)
    (extract : List Source → RunM (List Row))
    (keysFor : List Source → IO (List String) := fun xs => hashes (xs.map (·.work))) :
    RunM (List Row) := do
  if srcs.isEmpty then return []
  let plugin := called.name
  let context := header plugin called.digest gate
  let keys ← keysFor srcs
  unless keys.length == srcs.length do throw s!"{plugin}: inconsistent digest count"
  let index ← load dir work called context
  let slots := List.zipWith (lookup called index) srcs keys
  let missing := (srcs.zip slots).filterMap fun (src, slot) =>
    if slot.isNone then some src else none
  IO.eprintln s!"mitos-run: {plugin}: {srcs.length - missing.length} reused, {missing.length} fresh"
  let fresh ← extract missing
  let some rows := fill slots fresh | throw s!"{plugin}: inconsistent result count"
  unless missing.isEmpty do
    try save dir plugin (encode called.types context keys rows)
    catch e => IO.eprintln s!"mitos-run: could not save {plugin} results: {e}"
  return rows

end MitosRun.ResultCache
