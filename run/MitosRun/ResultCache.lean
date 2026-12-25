module

public import MitosRun.Execution
public import Std.Data.HashMap

@[expose] public section

/-!
A private, local entry per plugin. A worker sees only file bytes. Cache its
successful marks by those bytes, never the caller's repository, path, revision or fact IDs.
Selection still runs through the gate on every scan. Only misses reach extract run.
-/

namespace MitosRun.ResultCache

open Mitos
open Lean (Json)
open System (FilePath)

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
covers the worker harness. Change the version when the meaning of an entry changes. -/
def header (plugin inputs gate : String) : String :=
  s!"mitos-results-v2 {plugin} {inputs} {gate}"

/-- The marks of one saved result, as text. -/
def marksText (ms : List Run.Mark) : String := (Json.arr (ms.toArray.map markJson)).compress

def readMarks (text : String) : Except String (List Run.Mark) := do
  (← (← Json.parse text).getArr?).toList.mapM parseMark

/-- One line of an entry: the digest of the file's bytes, then its marks. -/
def readLine (types : List ObsType) (line : String) : Except String (String × List Run.Mark) := do
  let key := (line.take 64).toString
  unless validDigest key do throw "bad content digest"
  let ms ← readMarks (line.drop 64).toString
  if (marksProblem types ms).isSome then throw "invalid marks"
  return (key, ms)

def decode (types : List ObsType) (expected text : String) : Except String Index := do
  let first :: lines := (text.split '\n').toList.map (·.copy) | throw "empty entry"
  unless first == expected do throw "different inputs"
  return .ofList (← lines.mapM (readLine types))

/-- Only store successful responses with readable spans, including empty successes. -/
def reusable (types : List ObsType) (src : Source) (ms : List Run.Mark) : Bool :=
  (problem types src.text ms).isNone

theorem reusable_iff (types : List ObsType) (src : Source) (ms : List Run.Mark) :
    reusable types src ms ↔ marksProblem types ms = none ∧ ∀ m ∈ ms, reads src.text m := by
  simp [reusable, problem_eq_none_iff]

/-- What an entry holds: the content key and the marks of each reusable row. -/
def saved (types : List ObsType) (keys : List String) (rows : List Row) :
    List (String × List Run.Mark) :=
  (keys.zip rows).filterMap fun (key, row) =>
    match row.ends with
    | .read ms => if reusable types row.src ms then some (key, ms) else none
    | _ => none

def encode (types : List ObsType) (context : String) (keys : List String) (rows : List Row) :
    String :=
  "\n".intercalate (context :: (saved types keys rows).map fun (key, ms) => key ++ marksText ms)

theorem mem_saved {types : List ObsType} {keys : List String} {rows : List Row} {key : String}
    {ms : List Run.Mark} : (key, ms) ∈ saved types keys rows ↔
      ∃ row, (key, row) ∈ keys.zip rows ∧ row.ends = .read ms ∧ reusable types row.src ms := by
  simp only [saved, List.mem_filterMap, Prod.exists]
  grind

/-- What the round trip needs of Lean's JSON printer and parser, which are `partial`, so no theorem can
unfold them: the text of the marks is one line and reads back as the same marks. `RunTest` checks it
for every character and for large numbers. -/
def JsonExact (ms : List Run.Mark) : Prop :=
  '\n' ∉ (marksText ms).toList ∧ readMarks (marksText ms) = .ok ms

theorem readLine_saved {types : List ObsType} {key : String} {ms : List Run.Mark}
    (hk : validDigest key) (hp : marksProblem types ms = none) (json : JsonExact ms) :
    readLine types (key ++ marksText ms) = .ok (key, ms) := by
  have hl : key.toList.length = 64 := by simp_all [validDigest, String.length_toList]
  have ht : ((key ++ marksText ms).take 64).copy = key := by simp [← String.toList_inj, ← hl]
  have hd : ((key ++ marksText ms).drop 64).copy = marksText ms := by
    simp [← String.toList_inj, ← hl]
  simp [readLine, ht, hd, hk, hp, json.2, bind_ok, pure, Except.pure]

/-- **An entry reads back as exactly what was saved.** When two rows share a key, the later one wins.
`run` passes a context of names and digests, and keys that `validDigest` checked. -/
theorem decode_encode {types : List ObsType} {context : String} {keys : List String}
    {rows : List Row} (hc : '\n' ∉ context.toList) (hk : ∀ k ∈ keys, validDigest k)
    (json : ∀ x ∈ saved types keys rows, JsonExact x.2) :
    decode types context (encode types context keys rows) = .ok (.ofList (saved types keys rows)) := by
  have ok : ∀ x ∈ saved types keys rows, validDigest x.1 ∧ marksProblem types x.2 = none := fun x h => by
    obtain ⟨row, hm, -, hr⟩ := mem_saved.1 h
    exact ⟨hk _ (List.of_mem_zip hm).1, ((reusable_iff ..).1 hr).1⟩
  have split : ((encode types context keys rows).split '\n').toList.map (·.copy) =
      context :: (saved types keys rows).map fun (key, ms) => key ++ marksText ms := by
    refine (String.toList_split_intercalate ?_).trans (ite_eq_right (by simp))
    simp only [List.forall_mem_cons, List.forall_mem_map, String.toList_append, List.mem_append, not_or]
    refine ⟨hc, fun x hx => ⟨fun h => ?_, (json x hx).1⟩⟩
    have := (ok x hx).1
    simp only [validDigest, String.all_bool_eq, Bool.and_eq_true, List.all_eq_true] at this
    exact absurd (this.2 _ h) (by decide)
  have lines := mapM_cells fun x hx => readLine_saved (ok x hx).1 (ok x hx).2 (json x hx)
  simp [decode, split, lines, bind_ok, pure, Except.pure]

/-- Check a private copy so a concurrent publication cannot change bytes between hashing
and parsing. The checksum detects damage. The directory must be trusted by the caller. -/
def load (dir work : FilePath) (accepted : Plugin) (context : String) : IO Index := do
  let plugin := accepted.name
  let file := dir / (plugin ++ ".marks")
  try
    let copy := work / (plugin ++ ".entry")
    let bytes ← IO.FS.readBinFile file
    IO.FS.writeBinFile copy bytes
    unless (← digest copy) == (← IO.FS.readFile (dir / (plugin ++ ".sha256"))) do
      throw (IO.userError "checksum mismatch")
    let some text := String.fromUTF8? bytes | throw (IO.userError "bad encoding")
    return (decode accepted.types context text).toOption.getD {}
  catch e =>
    if ← file.pathExists then IO.eprintln s!"mitos-run: ignoring the cached {plugin} entry: {e}"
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

theorem mem_of_getElem?_ofList {α : Type} {l : List (String × α)} {key : String} {a : α}
    (h : (Std.HashMap.ofList l)[key]? = some a) : (key, a) ∈ l := by
  rw [Std.HashMap.ofList_eq_insertMany_empty, Std.HashMap.getElem?_insertMany_list] at h
  obtain ⟨x, hx, h⟩ := List.exists_of_findSome?_eq_some (by simpa using h)
  grind

/-- **A later scan of the same bytes gets the row that the worker's own answer would give it.** `same`
says that rows with one key hold one list of marks. -/
theorem lookup_saved {plugin : Plugin} {keys : List String} {rows : List Row} {key : String}
    {src now : Source} {r : Ran} {ms : List Run.Mark}
    (hm : (key, judgeOne plugin src r) ∈ keys.zip rows) (he : (judgeOne plugin src r).ends = .read ms)
    (same : ∀ ms', (key, ms') ∈ saved plugin.types keys rows → ms' = ms) (ht : now.text = src.text) :
    lookup plugin (.ofList (saved plugin.types keys rows)) now key = some (judgeOne plugin now r) := by
  obtain ⟨rfl, hs, hp⟩ := judgeOne_read_iff.1 he
  have mem := mem_saved.2 ⟨_, hm, he, Option.isNone_iff_eq_none.2 hp⟩
  obtain ⟨ms, hi⟩ := Std.HashMap.mem_iff_isSome_getElem?.1 (Std.HashMap.mem_ofList.2
    (List.contains_iff_mem.2 (List.mem_map_of_mem mem))) |> Option.isSome_iff_exists.1
  obtain rfl := same ms (mem_of_getElem?_ofList hi)
  simp [lookup, hi, reusable, judgeOne, ht, hs, hp]

/-- Every hit is a row that was saved under that key, moved to this source. -/
theorem saved_of_lookup {plugin : Plugin} {keys : List String} {rows : List Row} {key : String}
    {now : Source} {row : Row}
    (h : lookup plugin (.ofList (saved plugin.types keys rows)) now key = some row) :
    ∃ old, (key, old) ∈ keys.zip rows ∧ row = ⟨plugin.name, now, old.ends⟩ := by
  cases hi : (Std.HashMap.ofList (saved plugin.types keys rows))[key]? with
  | none => simp [lookup, hi] at h
  | some ms =>
    obtain ⟨old, hm, he, -⟩ := mem_saved.1 (mem_of_getElem?_ofList hi)
    by_cases hr : reusable plugin.types now ms
    · obtain rfl : judgeOne plugin now ⟨now.work, "ok", ms⟩ = row := by simpa [lookup, hi, hr] using h
      have : (judgeOne plugin now ⟨now.work, "ok", ms⟩).ends = .read ms :=
        judgeOne_read_iff.2 ⟨rfl, rfl, Option.isNone_iff_eq_none.1 hr⟩
      exact ⟨old, hm, by rw [he, ← this]; rfl⟩
    · simp [lookup, hi, hr] at h
      cases h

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
