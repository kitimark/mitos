module

public import MitosProtocol.PathClass
public import MitosProtocol.PathList
public import Lean.CoreM
public import Lean.Data.Json
public import Lean.Util.CollectAxioms
public import MitosGate.Accept
public import MitosGate.AcceptAll
public import MitosGate.AuditView
public import MitosGate.BuiltScan
public import MitosGate.CacheEntry
public import MitosGate.Sandbox
public import MitosGate.Util
public import MitosGate.Wire
meta import MitosProtocol.PathClass
meta import MitosProtocol.PathList

@[expose] public section

/-!
# The worker

A worker is one plugin built into a program that reads a file's bytes on standard input and prints
its observations as marks: a type and named byte spans, with no text (`MitosGate.Wire`). The gate writes the
program into a judging directory, builds it there with core's packages read-only, and runs it under
the `worker` policy of `MitosGate.Sandbox`, one process per file. Whatever the program prints is
untrusted: `Mark.parse` reads each line as a closed grammar, and the consumer reads each text
from bytes it holds (`readObservations`), so a file with a span that does not read gives none.

`mitos-gate extract run`, `extract select` and `extract types` run a plugin only when gates 0 and 1
pass on it and on its model `Models.<P>.model` (`checkInputs`). They do not run gates 2 to 7:
`mitos-gate accept` does, on every plugin of `Plugins/` in CI. With `--expect <digest>` they also
refuse inputs whose digest (`Accept.inputsDigest`, which `extract digest` prints) is another one.
With `--cache <dir>` they keep each built worker in `<dir>`, and a later call whose input check passed
runs the kept one when everything its build reads is the same (`cacheHit`). Gate 7 builds its own and
keeps none.
-/

namespace MitosGate.Worker

open Lean (Json)
open System (FilePath)
open CacheEntry
open MitosProtocol (PathClass)

/-! ## Reading texts from bytes the consumer holds -/

/-- Whether byte `i` of `bytes` starts a character: it is the end, or a byte that is not a UTF-8
continuation byte (`10xxxxxx`). In UTF-8 text that is exactly a character boundary. -/
def startsChar (bytes : ByteArray) (i : Nat) : Bool :=
  if h : i < bytes.size then bytes[i] &&& 0xC0 != 0x80 else i == bytes.size

/-- The text of `bytes` at `len` bytes from `start`, when that is within `bytes`, starts a
character and is itself UTF-8. A slice of UTF-8 text that is UTF-8 starts and ends on character
boundaries, so a span that cuts a character reads as nothing, as core's `Span.text` does; the check
at `start` is for an empty span, which is UTF-8 wherever it starts. The fixture of
`Suite.Extract` (`readSlice and core's Span.text`) compares the two. -/
def readSlice (bytes : ByteArray) (start len : Nat) : Option String :=
  if start + len ≤ bytes.size && startsChar bytes start then
    String.fromUTF8? (bytes.extract start (start + len))
  else none

theorem readSlice_eq_some_iff {bytes : ByteArray} {start len : Nat} {k : String} :
    readSlice bytes start len = some k ↔
      start + len ≤ bytes.size ∧ startsChar bytes start = true ∧
        String.fromUTF8? (bytes.extract start (start + len)) = some k := by
  by_cases h : start + len ≤ bytes.size <;> by_cases hs : startsChar bytes start = true <;>
    simp_all [readSlice]

#guard readSlice "é".toUTF8 1 0 == none && readSlice "é".toUTF8 0 0 == some "" &&
  readSlice "é".toUTF8 2 0 == some "" && readSlice "é".toUTF8 3 0 == none

/-- One field the consumer holds: a mark's name and span, and the text that the span reads. -/
structure Field where
  name : String
  start : Nat
  len : Nat
  text : String
  deriving BEq, Repr

structure Observed where
  type : String
  fields : List Field
  deriving BEq, Repr

def readField (bytes : ByteArray) (type : String) (f : FieldMark) : Except String Field :=
  match readSlice bytes f.start f.len with
  | some text => .ok { name := f.name, start := f.start, len := f.len, text }
  | none => .error
      s!"the span {f.start}+{f.len} of field {f.name} of a {type} mark does not read in the file"

/-- The observations of `marks` over the file `bytes`, each field with the text at its span. A file
that is not UTF-8, or one field whose span does not read, is an error: nothing is kept of a file
with a mark that is not anchored. -/
def readObservations (bytes : ByteArray) (marks : List Mark) : Except String (List Observed) := do
  unless (String.fromUTF8? bytes).isSome do throw "the file is not UTF-8"
  marks.mapM fun m => return { type := m.type, fields := ← m.fields.mapM (readField bytes m.type) }

/-! ## The worker program -/

def modelNamespace (model : String) : String := Accept.modelModule model

/-- The generated worker only writes two fixed shapes. Keep the general JSON library
in the gate. Field order and escaping match the `compress` of `Mark.toJson` and `TypeDecl.toJson`, including for
invalid text that the gate must see and reject. The Extract suite compares the
compiled source with the library printer. This text is part of the worker cache key. -/
def encoder : String := r#"
private def quotedField (s : String) : String :=
  let body := s.foldl (fun acc c =>
    match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | _ =>
      if c.toNat < 32 then
        (acc ++ "\\u00").push (Nat.digitChar (c.toNat / 16)) |>.push (Nat.digitChar (c.toNat % 16))
      else acc.push c) "\""
  body.push '"'

private def jsonList (xs : List String) : String := "[" ++ ",".intercalate xs ++ "]"

private def markLine (o : _root_.Mitos.Observation) : String :=
  "{\"fields\":" ++ jsonList (o.fields.map fun f =>
      "{\"len\":" ++ toString f.span.len ++ ",\"name\":" ++ quotedField f.name ++
        ",\"start\":" ++ toString f.span.start ++ "}") ++
    ",\"type\":" ++ quotedField o.type ++ "}"

private def partLine (p : _root_.Mitos.Part) : String :=
  match p with
  | .lit s => "{\"lit\":" ++ quotedField s ++ "}"
  | .field n => "{\"field\":" ++ quotedField n ++ "}"

private def shapeLine (s : _root_.Mitos.Shape) : String :=
  let key := match s.key with
    | none => ""
    | some k => ",\"key\":{\"kind\":" ++ quotedField k.kind ++ ",\"parts\":" ++
        jsonList (k.parts.map partLine) ++ "}"
  "{\"fields\":" ++ jsonList (s.fields.map quotedField) ++ key ++ "}"

private def typeLine (t : _root_.Mitos.ObsType) : String :=
  let scope := match t.scope with
    | .runtime => "runtime" | .dev => "dev" | .test => "test" | .build => "build"
  "{\"gap\":" ++ toString t.gap ++ ",\"name\":" ++ quotedField t.name ++ ",\"scope\":\"" ++ scope ++
    "\",\"shapes\":" ++ jsonList (t.shapes.map shapeLine) ++ ",\"site\":" ++ quotedField t.site ++ "}"
"#

/-- The worker's word for each class. -/
def classTags : String :=
  "def classTag (c : _root_.Mitos.FileClass) : String :=
  match c with
  | .read .source => \"source\" | .read .test => \"test\"
  | .read .example => \"example\" | .read .generated => \"generated\"
  | .read .vendored => \"vendored-source\" | .read .fixture => \"fixture\"
  | .excluded .vendored => \"vendored\" | .excluded .testdata => \"testdata\"
  | .excluded .ignored => \"ignored\" | .other => \"other\"
"

-- Each word is the one that `PathClass.ofTag?` reads back.
#guard PathClass.all.all fun c => (classTags.splitOn s!"=> \"{c.tag}\"").length == 2
-- No accepted plugin gives these two roles yet, so no run would show them swapped.
#guard [".read .vendored => \"vendored-source\"", ".read .fixture => \"fixture\""].all fun arm =>
  (classTags.splitOn arm).length == 2

/-- The text of `WorkerMain.lean`. Every name starts from `_root_`, as the Challenge's do. `run`
prints one line of JSON per observation of the extractor on standard input; `classify` prints one tag of
`MitosProtocol.PathClass` for each path of its input, which holds each path followed by a NUL byte,
as the model's `classify` says; `types` prints one line of JSON per type the model declares.
`run-batch` reads files one after another, each framed as `frame` writes it, until an empty line or
the end of its input, and prints for each the length in bytes of what `run` would print, a newline,
and those bytes. -/
def source (plugin model : String) : String :=
  s!"import Mitos.Core
import Plugins.{plugin}
import {Accept.modelModule model}

/-! Generated by mitos-gate. Do not edit. -/

{encoder}
{classTags}
partial def readExact (h : IO.FS.Stream) (n : Nat) (acc : ByteArray) : IO (Option ByteArray) := do
  if n ≤ acc.size then return some acc
  let chunk ← h.read (n - acc.size).toUSize
  if chunk.isEmpty then return none
  readExact h n (acc ++ chunk)

partial def batch (stdin stdout : IO.FS.Stream) : IO UInt32 := do
  let line ← stdin.getLine
  match line.toList.reverse with
  | [] => return 0
  | '\\n' :: ds =>
    let ds := ds.reverse
    if ds.isEmpty then return 0
    if !ds.all Char.isDigit then
      IO.eprintln \"a frame does not start with its length\"
      return 2
    let n := ds.foldl (fun a c => 10 * a + (c.toNat - 48)) 0
    let some bytes ← readExact stdin n ByteArray.empty
      | do IO.eprintln \"standard input ends inside a file\"; return 2
    let some s := String.fromUTF8? bytes
      | do IO.eprintln \"a file is not UTF-8\"; return 3
    let mut out := \"\"
    for o in (_root_.{plugin}.extractor).run s do
      out := out ++ markLine o ++ \"\\n\"
    stdout.putStrLn (toString out.utf8ByteSize)
    stdout.putStr out
    stdout.flush
    batch stdin stdout
  | _ =>
    IO.eprintln \"a frame does not end its length with a newline\"
    return 2

def main (args : List String) : IO UInt32 := do
  if args == [\"run-batch\"] then return ← batch (← IO.getStdin) (← IO.getStdout)
  let bytes ← (← IO.getStdin).readBinToEnd
  let some s := String.fromUTF8? bytes
    | do IO.eprintln \"standard input is not UTF-8\"; return 3
  match args with
  | [\"run\"] =>
    for o in (_root_.{plugin}.extractor).run s do
      IO.println (markLine o)
    return 0
  | [\"classify\"] =>
    for path in (s.splitOn \"\\x00\").dropLast do
      IO.println (classTag (_root_.{modelNamespace model}.classify path))
    return 0
  | [\"types\"] =>
    for t in (_root_.{model}).types do
      IO.println (typeLine t)
    return 0
  | _ => IO.eprintln \"usage: worker run | worker run-batch | worker classify | worker types\"; return 2
"

def lakefile (base : String) : String :=
  base ++ "\n[[lean_exe]]\nname = \"worker\"\nroot = \"WorkerMain\"\n"

/-- The longest a build of the worker may run. -/
def buildSeconds : Nat := 1800

/-- What Lake printed, less the lines of the modules that built and the trace of the command, and
at most 2000 characters. -/
def failureText (out : String) : String :=
  let keep := (out.splitOn "\n").filter fun l => !l.startsWith "✔" && !l.startsWith "trace:"
  String.ofList (("\n".intercalate keep).toList.take 2000)

/-- Builds the worker in the judging directory `dir`, whose workspace already resolved, with core's
packages and the shared build of core read-only, as the comparator's run does, and no network.
Returns the program's real path, or what Lake printed. -/
def build (dir : FilePath) (b : Builds) : IO (Except String FilePath) := do
  let argv := #["--kill-after=10", toString buildSeconds, "bwrap"] ++
    Accept.lakeArgv dir b Accept.lakeState #["build", "worker"] (← CoreBuild.lakeOptions)
  let r ← runOutput "timeout" argv dir
  if r.exitCode != 0 then return .error (failureText (r.stdout ++ r.stderr))
  return .ok (← IO.FS.realPath (dir / ".lake" / "build" / "bin" / "worker"))

/-! ## Running it -/

/-- How a launch ended. -/
inductive Status where
  | ok
  | timeout
  /-- Ended by SIGKILL before its time limit, such as by the kernel at the memory limit. -/
  | killed
  | exited (code : UInt32)
  | inputTooLarge
  | outputTooLarge
  | badOutput (why : String)
  /-- `Sandbox.refusals` found these reasons, and nothing started. -/
  | refused (rs : List Sandbox.Refusal)
  deriving BEq, Repr

def Status.tag : Status → String
  | .ok => "ok" | .timeout => "timeout" | .killed => "killed" | .exited n => s!"exit {n}"
  | .inputTooLarge => "input-too-large" | .outputTooLarge => "output-too-large"
  | .badOutput why => s!"bad-output: {why}"
  | .refused rs => s!"refused: {Sandbox.Refusal.describe rs}"

/-- How a launch that exited `code` after `elapsedMs` under a limit of `limitSeconds` ended.
`timeout(1)` exits 124 when its TERM stopped the command, and 137 when it had to kill it after
that; a command killed by SIGKILL for another reason, such as memory, also gives 137, but before
the limit. So 137 is a timeout only once the limit has passed. -/
def statusOfExit (code : UInt32) (elapsedMs limitSeconds : Nat) : Status :=
  match code with
  | 0 => .ok
  | 124 => .timeout
  | 137 => if limitSeconds * 1000 ≤ elapsedMs then .timeout else .killed
  | n => .exited n

/-- A launch is `ok` exactly when it exited 0. -/
theorem statusOfExit_ok_iff {code : UInt32} {elapsedMs limitSeconds : Nat} :
    statusOfExit code elapsedMs limitSeconds = .ok ↔ code = 0 := by
  unfold statusOfExit
  split <;> (try split) <;> simp_all

/-- A kill is a timeout only after the limit: 137 before it is `killed`. -/
theorem statusOfExit_killed {elapsedMs limitSeconds : Nat} (h : elapsedMs < limitSeconds * 1000) :
    statusOfExit 137 elapsedMs limitSeconds = .killed := by
  simp [statusOfExit, Nat.not_le.mpr h]

/-- The most a launch takes in, prints and says on standard error. -/
structure Caps where
  input : Nat := 64 * 1024 * 1024
  output : Nat := 64 * 1024 * 1024
  stderr : Nat := 2000

/-- The seconds one file may take, unless `--seconds` says less. -/
def defaultSeconds : Nat := 20

structure Ran where
  status : Status
  out : ByteArray
  err : String

/-- Runs `program args` under `policy` with `input` on standard input and a pipe on standard output
and standard error, started by `Sandbox.spawn` with a piped input. It refuses, starting nothing, for
every reason of `Sandbox.refusals`, a root caller among them. A launch that prints more than
`caps.output` bytes is killed, and so is one whose output cannot be read: the error is raised once
the child has ended. -/
def launch (policy : Sandbox.Policy) (program : String) (args : Array String) (input : ByteArray)
    (caps : Caps := {}) : IO Ran := do
  if input.size > caps.input then return ⟨.inputTooLarge, .empty, ""⟩
  flushParentStdoutBeforeChild
  let t0 ← IO.monoMsNow
  let child ← match ← Sandbox.spawn policy program args Sandbox.Input.piped with
    | .ok child => pure child
    | .error rs => return ⟨.refused rs, .empty, ""⟩
  let (stdin, child) ← child.takeStdin
  let stdin : IO.FS.Handle := stdin
  let feed ← IO.asTask (do try stdin.write input; stdin.flush catch _ => pure ()) .dedicated
  let err ← IO.asTask (BuiltScan.drainKeep child.stderr caps.stderr) .dedicated
  let out ← try BuiltScan.readCapped child.stdout caps.output catch e =>
    child.kill
    let _ ← child.wait
    throw e
  let stderr := fun () => do
    match ← IO.wait err with
    | .ok b => pure ((String.fromUTF8? b).getD "(stderr is not UTF-8)")
    | .error e => pure (toString e)
  if out.size > caps.output then
    child.kill
    let _ ← child.wait
    discard <| IO.wait feed
    return ⟨.outputTooLarge, .empty, ← stderr ()⟩
  let code ← child.wait
  let ms := (← IO.monoMsNow) - t0
  discard <| IO.wait feed
  return ⟨statusOfExit code ms policy.limits.seconds, out, ← stderr ()⟩

/-- The most digits of a number in a worker's output. A span's start and length are at most the
input cap, which has 8 digits; a longer number is refused before `Json.parse` reads it, which takes
time quadratic in its digits. -/
def maxDigits : Nat := 20

/-- Whether `line` holds a run of more than `maxDigits` ASCII digits outside its JSON strings, as
a number. A string is from an unescaped `"` to the next; a digit run inside one is text, which
`Json.parse` reads in linear time. -/
def longNumber (line : String) : Bool :=
  go line.toList false false 0
where
  /-- `inStr`: inside a string; `esc`: the last character was a `\` in a string; `run`: the digits
  just before, outside strings. -/
  go : List Char → Bool → Bool → Nat → Bool
    | [], _, _, _ => false
    | _ :: cs, true, true, _ => go cs true false 0
    | c :: cs, true, false, _ =>
      if c == '\\' then go cs true true 0 else go cs (c != '"') false 0
    | c :: cs, false, _, run =>
      if c.isDigit then (maxDigits ≤ run) || go cs false false (run + 1)
      else go cs (c == '"') false 0

/-- What `parse` reads in a worker's output: one line of JSON each, and no line but those. A line with
a number longer than `maxDigits` digits is refused before it is parsed. -/
def parseLines {α : Type} (parse : Json → Except String α) (out : ByteArray) :
    Except String (Array α) := do
  let some text := String.fromUTF8? out | throw "the output is not UTF-8"
  let lines := (text.splitOn "\n").filter (!·.isEmpty)
  if text.length > 0 && !text.endsWith "\n" then throw "the output ends inside a line"
  lines.toArray.mapM fun l => do
    if longNumber l then throw s!"a number has more than {maxDigits} digits"
    parse (← Json.parse l)

def parseMarks : ByteArray → Except String (Array Mark) := parseLines Mark.parse

def parseTypes : ByteArray → Except String (Array TypeDecl) := parseLines TypeDecl.parse

structure FileResult where
  status : Status
  marks : Array Mark

/-- One file through a worker started with `args`: its launch, then its marks when the launch ended
well. -/
def runFileWith (args : Array String) (policy : Sandbox.Policy) (program : String) (input : ByteArray)
    (caps : Caps := {}) : IO FileResult := do
  let r ← launch policy program args input caps
  if r.status != .ok then return ⟨r.status, #[]⟩
  match parseMarks r.out with
  | .ok marks => return ⟨.ok, marks⟩
  | .error why => return ⟨.badOutput why, #[]⟩

/-- One file through a worker: `run` in a process of its own. -/
def runFile (policy : Sandbox.Policy) (program : String) (input : ByteArray) (caps : Caps := {}) :
    IO FileResult :=
  runFileWith #["run"] policy program input caps

def FileResult.toJson (file : String) (r : FileResult) : Json :=
  Json.mkObj [("file", Lean.toJson file), ("status", Lean.toJson r.status.tag),
    ("marks", Json.arr (r.marks.map Mark.toJson))]

/-! ## Many files through one worker

`extract run` hands a worker its files in batches: one process reads one file after another, so the
Lean start-up of the worker, about 40 ms, is paid once per batch and not once per file. Each file
keeps its own time limit and output cap. A file whose batch cannot settle it on its own runs again
alone, in a process of its own, and the result is that run's. -/

/-- The bytes that hand one file to a batch: its length in decimal, a newline and the file. An empty
line ends the batch. -/
def frame (input : ByteArray) : ByteArray := (toString input.size ++ "\n").toUTF8 ++ input

#guard frame "ab".toUTF8 == "2\nab".toUTF8
#guard frame .empty == "0\n".toUTF8

/-- The number of a line of a batch that gives the length of a file's output: one to `maxDigits`
ASCII digits. -/
def lengthOf (ds : List Char) : Option Nat :=
  if ds.isEmpty || maxDigits < ds.length || !ds.all Char.isDigit then none
  else some (ds.foldl (fun a c => 10 * a + (c.toNat - 48)) 0)

/-- A length line that `lengthOf` reads has one to `maxDigits` digits and nothing else. -/
theorem lengthOf_eq_some {ds : List Char} {n : Nat} (h : lengthOf ds = some n) :
    ds ≠ [] ∧ ds.length ≤ maxDigits ∧ ∀ c ∈ ds, c.isDigit = true := by
  unfold lengthOf at h
  split at h
  · cases h
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or,
      List.isEmpty_iff, Bool.not_eq_false, List.all_eq_true] at hc
    obtain ⟨⟨hne, hlen⟩, hall⟩ := hc
    exact ⟨hne, Nat.le_of_not_lt hlen, hall⟩

#guard lengthOf "12".toList == some 12
#guard lengthOf "0".toList == some 0
#guard [0, 7, 1048576, 64 * 1024 * 1024].all fun n => lengthOf (toString n).toList == some n
#guard lengthOf [] == none
#guard lengthOf "1a".toList == none
#guard lengthOf "-1".toList == none
#guard lengthOf (List.replicate (maxDigits + 1) '1') == none

/-- The milliseconds a batch keeps free at the end of its own time limit, for the sandbox to start
and stop. -/
def batchMarginMs : Nat := 5000

/-- Whether a file may start `elapsedMs` into a batch whose own limit is `limitSeconds`, when one
file may take `seconds`: its whole time and the margin must fit before the batch's limit. -/
def fits (elapsedMs seconds limitSeconds : Nat) : Bool :=
  elapsedMs + seconds * 1000 + batchMarginMs ≤ limitSeconds * 1000

/-- The batch's own limit never ends a file that `fits` let start before the file's own limit. -/
theorem fits_lt {e s l : Nat} (h : fits e s l = true) : e + s * 1000 < l * 1000 := by
  unfold fits batchMarginMs at h
  have := of_decide_eq_true h
  omega

#guard fits 0 20 300 && fits 275000 20 300 && !fits 275001 20 300
#guard !fits 0 296 300

/-- How one file of a batch ended. -/
inductive Batched where
  /-- Its whole output came. -/
  | done (out : ByteArray)
  /-- Its output is longer than its cap. -/
  | over
  /-- The batch ended before its output, or printed something that is not a length line. -/
  | lost

/-- Reads the length line of one file's output, a byte at a time so that nothing after it is read:
at most `maxDigits` digits and a newline. -/
partial def readLength (h : IO.FS.Handle) (acc : List Char := []) : IO (Option Nat) := do
  if maxDigits < acc.length then return none
  let b ← h.read 1
  if b.isEmpty then return none
  let c := Char.ofNat b[0]!.toNat
  if c == '\n' then return lengthOf acc.reverse
  if c.isDigit then readLength h (c :: acc) else return none

/-- Reads `n` bytes of `h`, or fewer when it ends first. -/
partial def readExactly (h : IO.FS.Handle) (n : Nat) (acc : ByteArray := .empty) : IO ByteArray := do
  if n ≤ acc.size then return acc
  let chunk ← h.read (n - acc.size).toUSize
  if chunk.isEmpty then return acc
  readExactly h n (acc ++ chunk)

/-- Reads one file's output from a batch: its length line, then that many bytes, none of them read
when the length is past `cap`. -/
def readOutput (h : IO.FS.Handle) (cap : Nat) : IO Batched := do
  let some n ← readLength h | return .lost
  if cap < n then return .over
  let out ← readExactly h n
  return if out.size < n then .lost else .done out

/-- Kills `child` once the time in `deadline`, when not 0, has passed, and says so in `fired`. Ends
when `stop` is set. -/
partial def watch {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) (deadline : IO.Ref Nat)
    (stop fired : IO.Ref Bool) : IO Unit := do
  if ← stop.get then return
  let d ← deadline.get
  if d != 0 && d ≤ (← IO.monoMsNow) then
    fired.set true
    child.kill
    return
  IO.sleep 20
  watch child deadline stop fired

/-- Runs `files` from the first through one process of `program args` under `policy`, as long as each
next file `fits` in the policy's limit, each with `seconds` and the output cap of `caps`. The answer
holds one entry for each file the batch took, in order: its result, or `none` for one that must run
alone, whose output did not parse or that the batch lost. A file past its time is `timeout` and one
past its cap is `output-too-large`; either ends the batch. -/
def batch (policy : Sandbox.Policy) (program : String) (args : Array String) (seconds : Nat)
    (caps : Caps) (files : Array ByteArray) :
    IO (Except (List Sandbox.Refusal) (Array (Option FileResult))) := do
  flushParentStdoutBeforeChild
  let t0 ← IO.monoMsNow
  let child ← match ← Sandbox.spawn policy program args Sandbox.Input.piped with
    | .ok child => pure child
    | .error rs => return .error rs
  let (stdin, child) ← child.takeStdin
  let stdin : IO.FS.Handle := stdin
  let err ← IO.asTask (BuiltScan.drainKeep child.stderr caps.stderr) .dedicated
  let deadline ← IO.mkRef 0
  let stop ← IO.mkRef false
  let fired ← IO.mkRef false
  let dog ← IO.asTask (watch child deadline stop fired) .dedicated
  let finish := fun (alive : Bool) => do
    if alive then
      try stdin.write "\n".toUTF8; stdin.flush catch _ => pure ()
    else child.kill
    let _ ← child.wait
    stop.set true
    discard <| IO.wait dog
    discard <| IO.wait err
  let mut got : Array (Option FileResult) := #[]
  let mut alive := true
  try
    for input in files do
      if !fits ((← IO.monoMsNow) - t0) seconds policy.limits.seconds then break
      deadline.set ((← IO.monoMsNow) + seconds * 1000)
      try stdin.write (frame input); stdin.flush catch _ => pure ()
      let r ← readOutput child.stdout caps.output
      deadline.set 0
      let late ← fired.get
      match r with
      | .done out =>
        got := got.push (match parseMarks out with
          | .ok marks => some ⟨.ok, marks⟩
          | .error _ => none)
      | .over => got := got.push (some ⟨.outputTooLarge, #[]⟩)
      | .lost => got := got.push (if late then some ⟨.timeout, #[]⟩ else none)
      if late || !(r matches .done _) then
        alive := false
        break
  catch e =>
    finish false
    throw e
  finish alive
  return .ok got

/-- The files of `extract run` through `program`, `emit` called on each result in order. Inputs past
the input cap (`none`) are `input-too-large` and run nowhere. A file that is not UTF-8 runs alone
under `policy`, which ends it as one process per file would. The others go in batches under
`batchPolicy`, whose own limit must leave room for `seconds` and the margin, or they too run alone,
as does every file after a batch that settled none of its files. -/
def runFiles (policy batchPolicy : Sandbox.Policy) (program : String) (seconds : Nat)
    (inputs : Array (Option ByteArray)) (emit : FileResult → IO Unit) (caps : Caps := {})
    (alone : Array String := #["run"]) (batched : Array String := #["run-batch"]) : IO Unit := do
  let one := fun b => runFileWith alone policy program b caps
  let mut solo := !fits 0 seconds batchPolicy.limits.seconds
  let mut i := 0
  while i < inputs.size do
    match inputs[i]! with
    | none => emit ⟨.inputTooLarge, #[]⟩; i := i + 1
    | some b =>
      if solo || (String.fromUTF8? b).isNone then
        emit (← one b); i := i + 1
      else
        let run := (inputs.extract i inputs.size).toList.takeWhile fun
          | some b => (String.fromUTF8? b).isSome
          | none => false
        match ← batch batchPolicy program batched seconds caps (run.filterMap id).toArray with
        | .error rs => emit ⟨.refused rs, #[]⟩; i := i + 1
        | .ok got =>
          if got.isEmpty then
            emit (← one b); i := i + 1
          else
            if got.all Option.isNone then solo := true
            for k in [0:got.size] do
              match got[k]! with
              | some r => emit r
              | none => emit (← one ((inputs[i + k]!).getD .empty))
            i := i + got.size

/-- What a worker answered for `n` paths: one tag of the closed set for each, and nothing else. -/
def parseClasses (n : Nat) (text : String) : Except String (List PathClass) :=
  match (text.splitOn "\n").dropLast.mapM PathClass.ofTag? with
  | none => .error "the worker did not answer a file class for each path"
  | some cs =>
    if cs.length != n || String.join (cs.map (·.tag ++ "\n")) != text then
      .error "the worker did not answer a file class for each path"
    else .ok cs

/-- An accepted answer is exactly its classes' tags, one line for each path asked. -/
theorem parseClasses_eq_ok {n : Nat} {text : String} {cs : List PathClass}
    (h : parseClasses n text = .ok cs) :
    cs.length = n ∧ text = String.join (cs.map (·.tag ++ "\n")) := by
  unfold parseClasses at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hn
      cases h
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Classical.not_not] at hn
      exact ⟨hn.1, hn.2.symm⟩

#guard (parseClasses 2 "source\nother\n").toOption == some [.source, .other]
#guard (parseClasses 0 "").toOption == some []
#guard (parseClasses 2 "source\n").toOption.isNone
#guard (parseClasses 1 "source\nother\n").toOption.isNone
#guard (parseClasses 1 "y\n").toOption.isNone
#guard (parseClasses 1 "source").toOption.isNone
#guard (parseClasses 1 "source\nx").toOption.isNone

/-- The classes of `paths` by the model's `classify`: one launch for all of them. -/
def runClassify (policy : Sandbox.Policy) (program : String) (paths : Array String) (caps : Caps := {}) :
    IO (Except String (List PathClass)) := do
  let input := (MitosProtocol.PathList.encode paths.toList).toUTF8
  let r ← launch policy program #["classify"] input caps
  if r.status != .ok then return .error s!"the worker ended: {r.status.tag}: {oneLine r.err}"
  let some text := String.fromUTF8? r.out | return .error "the worker's answers are not UTF-8"
  return parseClasses paths.size text

/-- The types that the worker prints for its model. -/
def runTypes (policy : Sandbox.Policy) (program : String) :
    IO (Except String (Array TypeDecl)) := do
  let r ← launch policy program #["types"] .empty
  if r.status != .ok then return .error s!"the worker ended: {r.status.tag}: {oneLine r.err}"
  return parseTypes r.out

/-! ## The input check -/

/-- Why inputs whose digest is `got` are not the ones the caller expects, if it said which. -/
def digestError (expect : Option String) (got : String) : Option String :=
  match expect with
  | none => none
  | some want =>
    if want = got then none
    else some s!"its inputs have the digest {got}, not {want}: they changed since the digest was taken"

theorem digestError_eq_none_iff {expect : Option String} {got : String} :
    digestError expect got = none ↔ ∀ want ∈ expect, want = got := by
  cases expect with
  | none => simp [digestError]
  | some want => by_cases h : want = got <;> simp [digestError, h]

/-- Where the workspace holds the source of `c.plugin`. -/
def pluginFile (c : Accept.Config) : FilePath := c.workspace / "Plugins" / s!"{c.plugin}.lean"

/-- The inputs of `c.plugin` as gate 0 reads them, when they have the digest `expect`, or why not.
The gate's report is captured, so standard output holds only what the caller prints. -/
def readInputs (c : Accept.Config) (expect : Option String := none) :
    IO (Except String (Accept.Inputs × Accept.Config)) := do
  unless Accept.validIdent c.plugin do return .error s!"`{c.plugin}` is not a plain identifier"
  let c := { c with model := AcceptAll.modelOf c.plugin }
  let (log, r) ← IO.FS.withIsolatedStreams (Accept.provenance c (pluginFile c)).run
  match r with
  | .error _ => return .error s!"{c.plugin}: gate 0 refused it: {oneLine (trim log)}"
  | .ok i =>
    if expect.isSome then
      if let some why := digestError expect (← Accept.inputsDigest c.plugin i) then
        return .error s!"{c.plugin}: {why}"
    return .ok (i, c)

/-- `readInputs`, and gate 1 on what it read: what every call that builds or runs a worker takes.
Lint comes before any build, because the build runs whatever a `#eval` or an `initialize` in the
plugin says. -/
def checkInputs (c : Accept.Config) (expect : Option String := none) :
    IO (Except String Accept.Inputs) := do
  match ← readInputs c expect with
  | .error e => return .error e
  | .ok (i, c) =>
    let (log, r) ← IO.FS.withIsolatedStreams (Accept.lint c (pluginFile c) i).run
    if let .error _ := r then
      return .error s!"{c.plugin}: gate 1 refused it: {oneLine (trim log)}"
    return .ok i

/-! ## A cache of built workers -/

/-- The layout of a cache entry and of `cacheInputs`. A change to either changes it, so an entry of
an older gate is never read as one of this gate. -/
def cacheFormat : String := "mitos-worker-cache 2"

/-- What a worker's build reads that the gate writes or pins, in a fixed order: the cache's format,
the commit of the Lean that built the gate, the toolchain pin and core's Lake manifest, then core's
files, which the shared build of core holds (`CoreBuild`), then each file of the judging directory,
by its path. The shared build and `withWorker` write exactly these files, so two calls with equal
inputs build the same worker. -/
def cacheInputs (githash : String) (i : Accept.Inputs) (files : List (FilePath × String)) :
    List (String × String) :=
  [("format", cacheFormat), ("gate-lean-githash", githash), ("lean-toolchain", i.toolchain),
    ("core-lake-manifest", i.lake.core)] ++ i.core.toList ++ files.map fun (p, t) => (p.toString, t)

/-- The entry of `inputs` in `cache`: a directory named by the SHA-256 of its `inputs.json`. -/
def cacheEntry (cache : FilePath) (inputs : List (String × String)) : IO FilePath := do
  return cache / (← sha256 (entryText inputs))

/-- The worker of `inputs` in `cache`, when its entry is complete and `cacheHit` holds. Anything
else, an unreadable entry too, is a miss. -/
def cachedWorker (cache : FilePath) (inputs : List (String × String)) : IO (Option FilePath) := do
  let entry ← cacheEntry cache inputs
  try
    let program := entry / "worker"
    unless ← program.pathExists do return none
    if cacheHit (← IO.FS.readFile (entry / "inputs.json")) inputs then
      return some (← IO.FS.realPath program)
    return none
  catch _ => return none

/-- `bytes` written to the new file `file` and flushed, so a failed write raises. -/
def writeNewBin (file : FilePath) (bytes : ByteArray) : IO Unit :=
  IO.FS.withFile file .writeNew fun h => do h.write bytes; h.flush

/-- Stores the worker `program` built from `inputs` in `cache`. The entry is written under a new
name in `cache`, checked by reading the copy back, and renamed into place, so a reader sees a whole
entry or none. An entry already at the name is left as it is: when it holds other inputs, every
call builds its own worker. A failure to store is reported and does not stop the call. -/
def storeWorker (cache program : FilePath) (inputs : List (String × String)) : IO Unit := do
  try
    IO.FS.createDirAll cache
    let entry ← cacheEntry cache inputs
    if ← entry.pathExists then return
    let tmp := cache / s!".new-{← IO.Process.getPID}-{← IO.monoNanosNow}"
    IO.FS.createDir tmp
    try
      let bytes ← IO.FS.readBinFile program
      writeNewBin (tmp / "worker") bytes
      unless (← IO.FS.readBinFile (tmp / "worker")) == bytes do
        throw (IO.userError "the copy of the worker differs from the build")
      IO.setAccessRights (tmp / "worker")
        { user := { read := true, write := true, execution := true },
          group := { read := true, execution := true }, other := { read := true, execution := true } }
      writeNewBin (tmp / "inputs.json") (entryText inputs).toUTF8
      IO.FS.rename tmp entry
    finally
      if ← tmp.pathExists then IO.FS.removeDirAll tmp
  catch e => IO.eprintln (ciLine s!"extract: the worker was not cached: {e}")

/-! ## Making a worker for a plugin -/

/-- Runs `act` on the worker of `plugin`. With a `cache` that holds the worker of these inputs
(`cacheHit`), that worker; otherwise it writes the judging directory, resolves it, builds the worker,
stores it in `cache` when there is one, and removes the directory afterwards, unless `keep`. -/
def withWorker (c : Accept.Config) (i : Accept.Inputs) (keep : Bool) (cache : Option FilePath)
    (act : FilePath → IO α) : IO (Except String α) := do
  let base := i.lake.lakefile
  let own : List (FilePath × String) :=
    [("Plugins" / s!"{c.plugin}.lean", i.pluginSrc),
     ("WorkerMain.lean", source c.plugin i.models.model),
     ("lakefile.toml", lakefile base), ("lake-manifest.json", i.lake.manifest)]
  let files := Accept.asPaths (i.models.files ++ i.pluginModules) ++ own
  if let some r := Accept.pathClash (files.map (·.1.toString)) then
    return .error s!"two files of the judging directory would share the path {r}"
  let inputs := cacheInputs Lean.githash i files
  if let some cache := cache then
    if let some program ← cachedWorker cache inputs then
      IO.eprintln (ciLine s!"extract: {c.plugin}: the worker from the cache")
      return .ok (← act program)
  let (built?, tempRoot) ← Accept.builds c i
  let removeTemp : IO Unit := if let some t := tempRoot then IO.FS.removeDirAll t else pure ()
  let b ← match built? with
    | .ok b => pure b
    | .error why =>
      removeTemp
      return .error s!"the shared build of core failed: {oneLine (trim why)}"
  let dir ← IO.FS.realPath (← IO.FS.createTempDir)
  try
    Accept.writeJudging dir i files
    if let some out ← Accept.resolveJudgeLake dir b then
      return .error s!"the judging workspace does not resolve with core's pins: {oneLine (trim out)}"
    match ← build dir b with
    | .error out => return .error s!"the worker does not build: {oneLine (trim out)}"
    | .ok program =>
      IO.eprintln (ciLine s!"extract: {c.plugin}: the worker built")
      if let some cache := cache then storeWorker cache program inputs
      return .ok (← act program)
  finally
    if keep then IO.eprintln (ciLine s!"  (judging directory kept: {dir})")
    else IO.FS.removeDirAll dir
    removeTemp

/-! ## A list of paths in a file -/

/-- The most bytes `--paths-from` reads: the worker's input cap, which `extract select` gives the
worker the same paths under. -/
def maxListBytes : Nat := ({} : Caps).input

/-- The paths of a `--paths-from` list, preserving duplicates and order. -/
abbrev readList := MitosProtocol.PathList.parse

/-- A list `readList` accepts is its paths, each followed by a NUL, and none of them is empty. -/
theorem readList_eq_ok {text : String} {ps : List String} (h : readList text = .ok ps) :
    String.join (ps.map (· ++ "\x00")) = text ∧ ∀ p ∈ ps, p ≠ "" := by
  obtain ⟨valid, encoded⟩ := MitosProtocol.PathList.parse_eq_ok_iff.mp h
  exact ⟨encoded, fun p hp => (valid p hp).1⟩

#guard (readList "go.mod\x00a b/go.mod\x00").toOption == some ["go.mod", "a b/go.mod"]
#guard (readList "").toOption == some []
#guard (readList "go.mod").toOption.isNone
#guard (readList "go.mod\x00\x00").toOption.isNone
#guard (readList "\x00").toOption.isNone

/-! ## The command line -/

structure Args where
  workspace : Option String := none
  mitosRoot : String := "."
  plugins : List String := []
  seconds : Nat := defaultSeconds
  keep : Bool := false
  pathsFrom : Option String := none
  cache : Option String := none
  expect : Option String := none
  rest : List String := []

def parseArgs : List String → Args → Except String Args
  | "--" :: rest, a => .ok { a with rest }
  | "--workspace" :: v :: rest, a => parseArgs rest { a with workspace := some v }
  | "--mitos-root" :: v :: rest, a => parseArgs rest { a with mitosRoot := v }
  | "--plugin" :: v :: rest, a => parseArgs rest { a with plugins := a.plugins ++ [v] }
  | "--seconds" :: v :: rest, a => match v.toNat? with
    | some n => parseArgs rest { a with seconds := n }
    | none => .error s!"--seconds {v} is not a number"
  | "--keep" :: rest, a => parseArgs rest { a with keep := true }
  | "--paths-from" :: v :: rest, a => parseArgs rest { a with pathsFrom := some v }
  | "--cache" :: v :: rest, a => parseArgs rest { a with cache := some v }
  | "--expect" :: v :: rest, a => parseArgs rest { a with expect := some v }
  | f :: rest, a =>
    if f.startsWith "--" then .error s!"unknown or incomplete option {f}"
    else parseArgs rest { a with rest := a.rest ++ [f] }
  | [], a => .ok a

/-- The arguments of the `extract select` that asks `plugin` alone, with every other option of `a`. The
paths are the list file `list`, or without one the arguments themselves. -/
def childArgs (a : Args) (plugin : String) (list : Option String) : List String :=
  ["--mitos-root", a.mitosRoot, "--seconds", toString a.seconds, "--plugin", plugin] ++
    a.workspace.toList.flatMap (["--workspace", ·]) ++ a.cache.toList.flatMap (["--cache", ·]) ++
    a.expect.toList.flatMap (["--expect", ·]) ++ (if a.keep then ["--keep"] else []) ++
    match list with
    | some f => ["--paths-from", f]
    | none => "--" :: a.rest

/-- The child reads the options of the call that starts it, only `plugin`, and either the list file or
the same paths, whatever they are. -/
theorem parseArgs_childArgs (a : Args) (plugin : String) (list : Option String) :
    parseArgs (childArgs a plugin list) {} =
      .ok { a with plugins := [plugin], pathsFrom := list, rest := if list.isSome then [] else a.rest } := by
  obtain ⟨ws, root, ps, secs, keep, from_, cache, expect, rest⟩ := a
  cases ws <;> cases cache <;> cases expect <;> cases keep <;> cases list <;> simp [childArgs, parseArgs]

/-- The list file that a child gets holds the paths that the call read from its own list. -/
theorem readList_encode {text : String} {ps : List String} (h : readList text = .ok ps) :
    readList (MitosProtocol.PathList.encode ps) = .ok ps :=
  MitosProtocol.PathList.parse_eq_ok_iff.mpr ⟨(MitosProtocol.PathList.parse_eq_ok_iff.mp h).1, rfl⟩

def policyFor (program : FilePath) (seconds : Nat) : IO Sandbox.Policy := do
  let p ← Sandbox.workerPolicy program.toString (← Sandbox.systemLinks "/")
  IO.ofExcept (p.tighten seconds)

/-- The policy of a batch: the worker policy at its own time limit, which `fits` shares out among
the files of the batch. -/
def batchPolicyFor (program : FilePath) : IO Sandbox.Policy := do
  Sandbox.workerPolicy program.toString (← Sandbox.systemLinks "/")

/-- Why the worker policy refuses `--seconds`, before anything is built. -/
def secondsError (seconds : Nat) : Option String :=
  match Sandbox.AbsPath.parse "/worker" with
  | .error e => some e
  | .ok p => match (Sandbox.worker p).tighten seconds with
    | .error e => some e
    | .ok _ => none

def refuse (usage msg : String) : IO UInt32 := do
  IO.eprintln (ciLine s!"extract: {msg}")
  IO.eprintln usage
  return 2

/-- The paths of a call: its file arguments, or the paths of its `--paths-from` list, never both.
The list's size is checked before it is read. -/
def pathsOf (a : Args) : IO (Except String (List String)) := do
  let some f := a.pathsFrom | return .ok a.rest
  if !a.rest.isEmpty then
    return .error "give the paths as arguments or with --paths-from, not both"
  let size := (← (FilePath.mk f).metadata).byteSize.toNat
  if maxListBytes < size then
    return .error s!"--paths-from {f} holds {size} bytes, more than {maxListBytes}"
  let some paths := MitosProtocol.PathList.decode (← IO.FS.readBinFile f)
    | return .error s!"--paths-from {f} is not UTF-8"
  return paths.mapError (s!"--paths-from {f}: " ++ ·)

/-- The bytes of `file`, or `none` when it holds more than `cap`: at most `cap + 1` bytes are
read, whatever its size. -/
def readInput (file : FilePath) (cap : Nat) : IO (Option ByteArray) := do
  let bytes ← IO.FS.withFile file .read fun h => BuiltScan.readCapped h cap
  return if bytes.size > cap then none else some bytes

/-- `extract run`: one JSON line per file, in order. 0 when every file ended `ok`, 1 when one did
not, 2 when nothing ran. Every file is read before the worker is built, so one that cannot be read
stops the call before anything runs; a file past the input cap is `input-too-large` and is read no
further. -/
def runCommand (a : Args) (usage : String) : IO UInt32 := do
  let [plugin] := a.plugins | refuse usage "run takes one --plugin"
  if let some e := secondsError a.seconds then return ← refuse usage e
  let some ws := a.workspace | refuse usage "run needs --workspace"
  if a.rest.isEmpty then return ← refuse usage "run needs at least one file"
  let c : Accept.Config := { workspace := ws, mitosRoot := a.mitosRoot, plugin, model := "" }
  let mut inputs : Array (String × Option ByteArray) := #[]
  for f in a.rest do
    match ← (readInput f ({} : Caps).input).toBaseIO with
    | .ok b => inputs := inputs.push (f, b)
    | .error e => return ← refuse usage s!"cannot read {f}: {e}"
  match ← checkInputs c a.expect with
  | .error e => refuse usage e
  | .ok i =>
    let run := fun (program : FilePath) => do
      let policy ← policyFor program a.seconds
      let next ← IO.mkRef 0
      let bad ← IO.mkRef false
      runFiles policy (← batchPolicyFor program) program.toString a.seconds (inputs.map (·.2))
        fun r => do
          let k ← next.modifyGet fun k => (k, k + 1)
          IO.println (FileResult.toJson (inputs[k]!).1 r).compress
          if r.status != .ok then bad.set true
      bad.get
    match ← withWorker c i a.keep (a.cache.map FilePath.mk) run with
    | .error e => refuse usage s!"{plugin}: {e}"
    | .ok bad => return if bad then 1 else 0

/-- The plugins of a workspace, by name: `AcceptAll.discover` on its `Plugins/`. -/
def workspacePlugins (ws : FilePath) : IO (Except String (List String)) := do
  return AcceptAll.discover (← AcceptAll.folder (ws / "Plugins").toString)

/-- `extract digest`: `<digest><TAB><plugin>` for each plugin, once gate 0 passed on it. -/
def digestCommand (a : Args) (usage : String) : IO UInt32 := do
  let some ws := a.workspace | refuse usage "digest needs --workspace"
  if !a.rest.isEmpty then return ← refuse usage "digest takes no path"
  let plugins ← match ← if a.plugins.isEmpty then workspacePlugins ws else pure (.ok a.plugins) with
    | .ok ps => pure ps
    | .error e => return ← refuse usage e
  let mut lines : Array String := #[]
  for plugin in plugins do
    let c : Accept.Config := { workspace := ws, mitosRoot := a.mitosRoot, plugin, model := "" }
    match ← readInputs c a.expect with
    | .error e => return ← refuse usage e
    | .ok (i, _) => lines := lines.push s!"{← Accept.inputsDigest plugin i}\t{plugin}"
  for l in lines do IO.println l
  return 0

/-- `extract select` for one plugin. -/
def selectOne (a : Args) (ws : FilePath) (plugin usage : String) : IO UInt32 := do
  let c : Accept.Config := { workspace := ws, mitosRoot := a.mitosRoot, plugin, model := "" }
  match ← checkInputs c a.expect with
  | .error e => refuse usage e
  | .ok i =>
    let ask := fun (program : FilePath) => do
      runClassify (← policyFor program a.seconds) program.toString a.rest.toArray
    match ← withWorker c i a.keep (a.cache.map FilePath.mk) ask with
    | .error e | .ok (.error e) => refuse usage s!"{plugin}: {e}"
    | .ok (.ok answers) =>
      for (path, c) in a.rest.zip answers do
        if c != .other then IO.println s!"{path}\t{plugin}\t{c.tag}"
      return 0

/-- What this program prints as `extract select` for `plugin` alone, or `none` when it did not exit 0.
The child reports why on this process's standard error. -/
def selectChild (a : Args) (plugin : String) (list : Option String) : IO (Option String) := do
  let child ← IO.Process.spawn
    { cmd := (← IO.appPath).toString, args := (["extract", "select"] ++ childArgs a plugin list).toArray,
      stdin := .null, stdout := .piped }
  let out ← child.stdout.readToEnd
  let code ← child.wait
  if code == 0 then return some out
  -- 2 is a refusal, which the child explained.
  if code != 2 then IO.eprintln (ciLine s!"extract: {plugin}: its own process exited {code}")
  return none

/-- `extract select`: `<path><TAB><plugin><TAB><class>` for each path whose name a plugin's model
reads, the ones its policy leaves out included, so a caller can account for every one.

Each of several plugins is asked in a process of its own, as a call with that one `--plugin` asks it.
Gate 1 loads the libraries that a plugin imports, over 1 GB, and a process never gives that memory back
(`Lint.Context`), so one process for all of them would grow with each plugin. Apart from its files and
cache, a check also shares nothing with the check of another plugin. The paths go to each process as this
one got them, as arguments or in a list file, which it copies once so that every plugin is asked about
the same paths. Nothing is printed on standard output unless every plugin answered. -/
def selectCommand (a : Args) (usage : String) : IO UInt32 := do
  let some ws := a.workspace | refuse usage "select needs --workspace"
  if let some e := secondsError a.seconds then return ← refuse usage e
  if a.rest.isEmpty then return ← refuse usage "select needs at least one path"
  let plugins ← match ← if a.plugins.isEmpty then workspacePlugins ws else pure (.ok a.plugins) with
    | .ok ps => pure ps
    | .error e => return ← refuse usage e
  if let [plugin] := plugins then return ← selectOne a ws plugin usage
  IO.FS.withTempDir fun tmp => do
    let list := a.pathsFrom.map fun _ => (tmp / "paths").toString
    if let some f := list then IO.FS.writeFile f (MitosProtocol.PathList.encode a.rest)
    let mut answers := #[]
    for plugin in plugins do
      let some out ← selectChild a plugin list | return 2
      answers := answers.push out
    for out in answers do IO.print out
    return 0

/-- `extract types`: one line of JSON per type that a plugin's model declares (`TypeDecl`). The
runner admits no mark of another type or shape. -/
def typesCommand (a : Args) (usage : String) : IO UInt32 := do
  let [plugin] := a.plugins | refuse usage "types takes one --plugin"
  let some ws := a.workspace | refuse usage "types needs --workspace"
  if let some e := secondsError a.seconds then return ← refuse usage e
  unless a.rest.isEmpty do return ← refuse usage "types takes no paths"
  let c : Accept.Config := { workspace := ws, mitosRoot := a.mitosRoot, plugin, model := "" }
  match ← checkInputs c a.expect with
  | .error e => refuse usage e
  | .ok i =>
    let ask := fun (program : FilePath) => do
      runTypes (← policyFor program a.seconds) program.toString
    match ← withWorker c i a.keep (a.cache.map FilePath.mk) ask with
    | .error e | .ok (.error e) => refuse usage s!"{plugin}: {e}"
    | .ok (.ok types) =>
      for t in types do IO.println t.toJson.compress
      return 0

def cli (args : List String) (usage : String) : IO UInt32 := do
  try
    match args with
    | cmd :: rest =>
      match parseArgs rest {} with
      | .error e => refuse usage e
      | .ok a =>
        match ← pathsOf a with
        | .error e => refuse usage e
        | .ok paths =>
          let a := { a with rest := paths }
          match cmd with
          | "run" => runCommand a usage
          | "select" => selectCommand a usage
          | "types" => typesCommand a usage
          | "digest" => digestCommand a usage
          | _ => refuse usage s!"there is no command {cmd}: run, select, types or digest"
    | [] => refuse usage "expected run, select, types or digest"
  catch e =>
    IO.eprintln (ciLine s!"extract: {e}")
    return 2

#guard !longNumber "{\"start\":12345678901234567890,\"name\":\"123456789012345678901\"}"
#guard longNumber "{\"start\":123456789012345678901}"
#guard !longNumber "{\"k\":\"a\\\"123456789012345678901\"}" && longNumber "{\"k\":\"\\\\\"123456789012345678901}"
#guard statusOfExit 0 0 20 == .ok && statusOfExit 124 0 20 == .timeout &&
  statusOfExit 137 20000 20 == .timeout && statusOfExit 137 19999 20 == .killed &&
  statusOfExit 1 0 20 == .exited 1

open Lean in
/-- Audit the worker, cache and shared path-list and path-class theorems and require the decisions' proofs. -/
def audit (_ : AuditView.PrivateView) : CoreM Unit := do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let roots := [`MitosGate.Worker, `MitosGate.CacheEntry, `MitosProtocol.PathList,
    `MitosProtocol.PathClass]
  let theorems := (← getEnv).constants.fold (fun acc n c =>
    if c.isTheorem && roots.any (·.isPrefixOf (privateToUserName n)) then acc.push n else acc) #[]
  for required in [``Scope.ofTag?_tag, ``Mark.parseShape_toJson, ``Mark.parse_toJson,
      ``Mark.textOk_of_parse, ``TypeDecl.parse_toJson, ``TypeDecl.textOk_of_parse,
      ``readSlice_eq_some_iff, ``statusOfExit_ok_iff, ``statusOfExit_killed,
      ``digestError_eq_none_iff, ``cacheHit_eq_true_iff, ``readList_eq_ok, ``parseArgs_childArgs, ``readList_encode,
      ``MitosProtocol.PathList.parse_eq_ok_iff, ``MitosProtocol.PathList.decode_eq_some_ok_iff,
      ``MitosProtocol.PathClass.ofTag?_eq_some_iff, ``parseClasses_eq_ok] do
    unless theorems.contains required do throwError "missing worker theorem {required}"
  for n in theorems do
    for a in ← collectAxioms n do
      unless standard.contains a do throwError "{n} depends on the axiom {a}"

end MitosGate.Worker
