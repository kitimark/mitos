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
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic
meta import MitosProtocol.PathClass
meta import MitosProtocol.PathList

@[expose] public section

/-!
# The worker

A worker is one plugin built into a program that reads a file's bytes on standard input and prints
its facts as marks: fact kind, identity kind, byte span and scope, with no key. The gate writes the
program into a judging directory, builds it there with core's packages read-only, and runs it under
the `worker` policy of `MitosGate.Sandbox`, one process per file. Whatever the program prints is
untrusted: `Mark.parse` reads each line as a closed grammar, and the consumer reads each key from
bytes it holds (`readFacts`), so a mark whose span does not read gives no fact.

`mitos-gate extract run`, `extract select` and `extract emits` run a plugin only when gates 0 and 1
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

/-! ## Marks -/

inductive Kind where
  | provides
  | requires
  | binds (kind key : String)
  deriving BEq, Repr

inductive Scope where
  | runtime | dev | test | build
  deriving BEq, Repr

def Scope.tag : Scope → String
  | .runtime => "runtime" | .dev => "dev" | .test => "test" | .build => "build"

def Scope.all : List Scope := [.runtime, .dev, .test, .build]

def Scope.ofTag? (s : String) : Option Scope := Scope.all.find? (·.tag == s)

theorem Scope.ofTag?_tag (s : Scope) : Scope.ofTag? s.tag = some s := by
  cases s <;> rfl

/-- What a worker prints for a fact: all of it but the key. -/
structure Mark where
  kind : Kind
  identKind : String
  start : Nat
  len : Nat
  scope : Scope
  deriving BEq, Repr

def Kind.tag : Kind → String
  | .provides => "provides" | .requires => "requires" | .binds .. => "binds"

def Mark.toJson (m : Mark) : Json :=
  let target : List (String × Json) := match m.kind with
    | .binds k v => [("target", Json.mkObj [("kind", Lean.toJson k), ("key", Lean.toJson v)])]
    | _ => []
  Json.mkObj ([("kind", Lean.toJson m.kind.tag), ("identKind", Lean.toJson m.identKind),
    ("start", Lean.toJson m.start), ("len", Lean.toJson m.len), ("scope", Lean.toJson m.scope.tag)] ++
    target)

/-- A text field of a mark that the gate passes on: an identity kind, a `binds` target's kind or
key. It is not empty and holds no control character, so it cannot end a line or a column of the
lines the runner writes from it. What the text names is the plugin's: the gate cannot read an
identity kind or a target from the file's bytes (#1071, "The anchoring of a `binds` target"). -/
def fieldText (s : String) : Bool := !s.isEmpty && !s.any fun c => c.toNat < 32 || (127 ≤ c.toNat && c.toNat ≤ 159)

/-- Every text field of `m` is a `fieldText`. -/
def Mark.textOk (m : Mark) : Bool :=
  fieldText m.identKind && match m.kind with
    | .binds k v => fieldText k && fieldText v
    | _ => true

/-- The shape of one mark from one line's JSON. The keys are read by name and a key a worker adds is
ignored; the values are a closed grammar: the three kinds, the four scopes, natural numbers, and a
`target` on a `binds` and on no other kind. -/
def Mark.parseShape (j : Json) : Except String Mark := do
  let kind ← j.getObjValAs? String "kind"
  let identKind ← j.getObjValAs? String "identKind"
  let start ← j.getObjValAs? Nat "start"
  let len ← j.getObjValAs? Nat "len"
  let tag ← j.getObjValAs? String "scope"
  let some scope := Scope.ofTag? tag | throw s!"unknown scope {tag}"
  let target := j.getObjVal? "target"
  let kind ← match kind, target with
    | "provides", .error _ => pure Kind.provides
    | "requires", .error _ => pure Kind.requires
    | "binds", .ok t => pure (.binds (← t.getObjValAs? String "kind") (← t.getObjValAs? String "key"))
    | "binds", .error _ => throw "a binds mark has no target"
    | "provides", .ok _ | "requires", .ok _ => throw s!"a {kind} mark has a target"
    | k, _ => throw s!"unknown kind {k}"
  return { kind, identKind, start, len, scope }

/-- One mark from one line's JSON: its shape (`parseShape`) with text fields the gate passes on
(`Mark.textOk`). -/
def Mark.parse (j : Json) : Except String Mark := do
  let m ← Mark.parseShape j
  unless m.textOk do throw "an identity kind or a target is empty or holds a control character"
  return m

theorem bind_ok {α β : Type} (a : α) (f : α → Except String β) :
    (Except.ok a >>= f) = f a := rfl

/-- The grammar's shape reads back what `toJson` writes. -/
theorem Mark.parseShape_toJson (m : Mark) : Mark.parseShape m.toJson = .ok m := by
  obtain ⟨kind, ik, st, ln, sc⟩ := m
  have hsc : Scope.ofTag? sc.tag = some sc := Scope.ofTag?_tag sc
  cases kind with
  | provides =>
    have g1 : (Mark.toJson ⟨.provides, ik, st, ln, sc⟩).getObjValAs? String "kind" = .ok "provides" := rfl
    have g2 : (Mark.toJson ⟨.provides, ik, st, ln, sc⟩).getObjValAs? String "identKind" = .ok ik := rfl
    have g3 : (Mark.toJson ⟨.provides, ik, st, ln, sc⟩).getObjValAs? Nat "start" = .ok st := rfl
    have g4 : (Mark.toJson ⟨.provides, ik, st, ln, sc⟩).getObjValAs? Nat "len" = .ok ln := rfl
    have g5 : (Mark.toJson ⟨.provides, ik, st, ln, sc⟩).getObjValAs? String "scope" = .ok sc.tag := rfl
    have g6 : ∃ e, (Mark.toJson ⟨.provides, ik, st, ln, sc⟩).getObjVal? "target" = .error e := ⟨_, rfl⟩
    obtain ⟨e, g6⟩ := g6
    simp only [Mark.parseShape, g1, g2, g3, g4, g5, g6, hsc, bind_ok]
    rfl
  | requires =>
    have g1 : (Mark.toJson ⟨.requires, ik, st, ln, sc⟩).getObjValAs? String "kind" = .ok "requires" := rfl
    have g2 : (Mark.toJson ⟨.requires, ik, st, ln, sc⟩).getObjValAs? String "identKind" = .ok ik := rfl
    have g3 : (Mark.toJson ⟨.requires, ik, st, ln, sc⟩).getObjValAs? Nat "start" = .ok st := rfl
    have g4 : (Mark.toJson ⟨.requires, ik, st, ln, sc⟩).getObjValAs? Nat "len" = .ok ln := rfl
    have g5 : (Mark.toJson ⟨.requires, ik, st, ln, sc⟩).getObjValAs? String "scope" = .ok sc.tag := rfl
    have g6 : ∃ e, (Mark.toJson ⟨.requires, ik, st, ln, sc⟩).getObjVal? "target" = .error e := ⟨_, rfl⟩
    obtain ⟨e, g6⟩ := g6
    simp only [Mark.parseShape, g1, g2, g3, g4, g5, g6, hsc, bind_ok]
    rfl
  | binds k v =>
    have g1 : (Mark.toJson ⟨.binds k v, ik, st, ln, sc⟩).getObjValAs? String "kind" = .ok "binds" := rfl
    have g2 : (Mark.toJson ⟨.binds k v, ik, st, ln, sc⟩).getObjValAs? String "identKind" = .ok ik := rfl
    have g3 : (Mark.toJson ⟨.binds k v, ik, st, ln, sc⟩).getObjValAs? Nat "start" = .ok st := rfl
    have g4 : (Mark.toJson ⟨.binds k v, ik, st, ln, sc⟩).getObjValAs? Nat "len" = .ok ln := rfl
    have g5 : (Mark.toJson ⟨.binds k v, ik, st, ln, sc⟩).getObjValAs? String "scope" = .ok sc.tag := rfl
    have g6 : (Mark.toJson ⟨.binds k v, ik, st, ln, sc⟩).getObjVal? "target" =
        .ok (Json.mkObj [("kind", Lean.toJson k), ("key", Lean.toJson v)]) := rfl
    have g7 : (Json.mkObj [("kind", Lean.toJson k), ("key", Lean.toJson v)]).getObjValAs? String "kind" = .ok k := rfl
    have g8 : (Json.mkObj [("kind", Lean.toJson k), ("key", Lean.toJson v)]).getObjValAs? String "key" = .ok v := rfl
    simp only [Mark.parseShape, g1, g2, g3, g4, g5, g6, g7, g8, hsc, bind_ok]
    rfl

/-- The grammar reads back what `toJson` writes for every mark whose text fields it passes on. -/
theorem Mark.parse_toJson {m : Mark} (h : m.textOk = true) : Mark.parse m.toJson = .ok m := by
  simp [Mark.parse, Mark.parseShape_toJson, bind_ok, h]
  rfl

/-- A mark the grammar reads has text fields the gate passes on. -/
theorem Mark.textOk_of_parse {j : Json} {m : Mark} (h : Mark.parse j = .ok m) : m.textOk = true := by
  unfold Mark.parse at h
  cases hs : Mark.parseShape j with
  | error e => rw [hs] at h; cases h
  | ok m' =>
    rw [hs] at h
    by_cases ht : m'.textOk = true
    · simp [bind_ok, ht] at h
      cases h; exact ht
    · simp only [bind_ok, ht] at h
      cases h

/-! ## Reading keys from bytes the consumer holds -/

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

/-- One fact the consumer holds: a mark and the key its span reads. -/
structure Fact where
  kind : Kind
  identKind : String
  key : String
  scope : Scope
  start : Nat
  len : Nat
  deriving BEq, Repr

/-- The facts of `marks` over the file `bytes`, each keyed by the text at its span. A file that is
not UTF-8, or a mark whose span does not read, is an error: no fact is kept for a mark that is not
anchored. -/
def readFacts (bytes : ByteArray) (marks : Array Mark) : Except String (Array Fact) := do
  unless (String.fromUTF8? bytes).isSome do throw "the file is not UTF-8"
  marks.mapM fun m => do
    let some key := readSlice bytes m.start m.len
      | throw s!"the span {m.start}+{m.len} of a {m.kind.tag} mark does not read in the file"
    return { kind := m.kind, identKind := m.identKind, key, scope := m.scope, start := m.start,
             len := m.len }

/-! ## The worker program -/

def modelNamespace (model : String) : String := Accept.modelModule model

/-- The generated worker only writes one fixed shape. Keep the general JSON library
in the gate. Field order and escaping match `Mark.toJson.compress`, including for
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

private def markLine (f : _root_.Mitos.Fact) : String :=
  let (kind, target) : String × String := match f.kind with
    | .provides => ("provides", "")
    | .requires => ("requires", "")
    | .binds t => ("binds", ",\"target\":{\"key\":" ++ quotedField t.key ++
        ",\"kind\":" ++ quotedField t.kind ++ "}")
  let scope := match f.scope with
    | .runtime => "runtime" | .dev => "dev" | .test => "test" | .build => "build"
  "{\"identKind\":" ++ quotedField f.ident.kind ++ ",\"kind\":\"" ++ kind ++
    "\",\"len\":" ++ toString f.span.len ++ ",\"scope\":\"" ++ scope ++
    "\",\"start\":" ++ toString f.span.start ++ target ++ "}"
"#

/-- The text of `WorkerMain.lean`. Every name starts from `_root_`, as the Challenge's do. `run`
prints one line of JSON per fact of the extractor on standard input; `classify` prints one tag of
`MitosProtocol.PathClass` for each path of its input, which holds each path followed by a NUL byte,
as the model's `classify` says; `emits` prints each emission the model declares as a mark of the
empty span at 0. -/
def source (plugin model : String) : String :=
  s!"import Mitos.Core
import Plugins.{plugin}
import {Accept.modelModule model}

/-! Generated by mitos-gate. Do not edit. -/

{encoder}
def classTag (c : _root_.Mitos.FileClass) : String :=
  match c with
  | .read .source => \"source\" | .read .test => \"test\"
  | .read .example => \"example\" | .read .generated => \"generated\"
  | .excluded .vendored => \"vendored\" | .excluded .testdata => \"testdata\"
  | .excluded .ignored => \"ignored\" | .other => \"other\"

def main (args : List String) : IO UInt32 := do
  let bytes ← (← IO.getStdin).readBinToEnd
  let some s := String.fromUTF8? bytes
    | do IO.eprintln \"standard input is not UTF-8\"; return 3
  match args with
  | [\"run\"] =>
    for f in (_root_.{plugin}.extractor).run s do
      IO.println (markLine f)
    return 0
  | [\"classify\"] =>
    for path in (s.splitOn \"\\x00\").dropLast do
      IO.println (classTag (_root_.{modelNamespace model}.classify path))
    return 0
  | [\"emits\"] =>
    for e in (_root_.{model}).emits do
      IO.println (markLine ⟨e.kind, ⟨e.identKind, \"\"⟩, ⟨0, 0⟩, e.scope⟩)
    return 0
  | _ => IO.eprintln \"usage: worker run | worker classify | worker emits\"; return 2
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

/-- The marks of a worker's output: one line of JSON each, and no line but those. A line with a
number longer than `maxDigits` digits is refused before it is parsed. -/
def parseMarks (out : ByteArray) : Except String (Array Mark) := do
  let some text := String.fromUTF8? out | throw "the output is not UTF-8"
  let lines := (text.splitOn "\n").filter (!·.isEmpty)
  if text.length > 0 && !text.endsWith "\n" then throw "the output ends inside a line"
  lines.toArray.mapM fun l => do
    if longNumber l then throw s!"a number has more than {maxDigits} digits"
    Mark.parse (← Json.parse l)

structure FileResult where
  status : Status
  marks : Array Mark

/-- One file through a worker: its launch, then its marks when the launch ended well. -/
def runFile (policy : Sandbox.Policy) (program : String) (input : ByteArray) (caps : Caps := {}) :
    IO FileResult := do
  let r ← launch policy program #["run"] input caps
  if r.status != .ok then return ⟨r.status, #[]⟩
  match parseMarks r.out with
  | .ok marks => return ⟨.ok, marks⟩
  | .error why => return ⟨.badOutput why, #[]⟩

def FileResult.toJson (file : String) (r : FileResult) : Json :=
  Json.mkObj [("file", Lean.toJson file), ("status", Lean.toJson r.status.tag),
    ("marks", Json.arr (r.marks.map Mark.toJson))]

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

/-- The declaration the worker prints for its model's `emits`, read with the grammar of marks. -/
def runEmits (policy : Sandbox.Policy) (program : String) : IO (Except String (Array Mark)) := do
  let r ← launch policy program #["emits"] .empty
  if r.status != .ok then return .error s!"the worker ended: {r.status.tag}: {oneLine r.err}"
  return parseMarks r.out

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
def cacheFormat : String := "mitos-worker-cache 1"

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
  let files := Accept.asPaths i.models.files ++ own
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
    if keep then IO.println (ciLine s!"  (judging directory kept: {dir})")
    else IO.FS.removeDirAll dir
    removeTemp

/-! ## A list of paths in a file -/

/-- The most bytes `--paths-from` reads: the worker's input cap, which `extract select` gives the
worker the same paths under. -/
def maxListBytes : Nat := ({} : Caps).input

/-- Complete entries before NUL delimiters in the shared wire format. -/
abbrev listPieces := MitosProtocol.PathList.pieces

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

def policyFor (program : FilePath) (seconds : Nat) : IO Sandbox.Policy := do
  let p ← Sandbox.workerPolicy program.toString (← Sandbox.systemLinks "/")
  IO.ofExcept (p.tighten seconds)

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
      let mut bad := false
      for (f, bytes) in inputs do
        let r ← match bytes with
          | some b => runFile policy program.toString b
          | none => pure ⟨.inputTooLarge, #[]⟩
        IO.println (FileResult.toJson f r).compress
        if r.status != .ok then bad := true
      return bad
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

/-- `extract select`: `<path><TAB><plugin><TAB><class>` for each path whose name a plugin's model
reads, the ones its policy leaves out included, so a caller can account for every one. -/
def selectCommand (a : Args) (usage : String) : IO UInt32 := do
  let some ws := a.workspace | refuse usage "select needs --workspace"
  if let some e := secondsError a.seconds then return ← refuse usage e
  if a.rest.isEmpty then return ← refuse usage "select needs at least one path"
  let plugins ← match ← if a.plugins.isEmpty then workspacePlugins ws else pure (.ok a.plugins) with
    | .ok ps => pure ps
    | .error e => return ← refuse usage e
  let mut hits : Array (String × String × PathClass) := #[]
  for plugin in plugins do
    let c : Accept.Config := { workspace := ws, mitosRoot := a.mitosRoot, plugin, model := "" }
    match ← checkInputs c a.expect with
    | .error e => return ← refuse usage e
    | .ok i =>
      let ask := fun (program : FilePath) => do
        runClassify (← policyFor program a.seconds) program.toString a.rest.toArray
      match ← withWorker c i a.keep (a.cache.map FilePath.mk) ask with
      | .error e => return ← refuse usage s!"{plugin}: {e}"
      | .ok (.error e) => return ← refuse usage s!"{plugin}: {e}"
      | .ok (.ok answers) =>
        for (path, c) in a.rest.zip answers do
          if c != .other then hits := hits.push (path, plugin, c)
  for (path, plugin, c) in hits do IO.println s!"{path}\t{plugin}\t{c.tag}"
  return 0

/-- `extract emits`: one line of JSON per emission that a plugin's model declares, each a
mark of the empty span at 0. The runner checks the span and admits no other mark. -/
def emitsCommand (a : Args) (usage : String) : IO UInt32 := do
  let [plugin] := a.plugins | refuse usage "emits takes one --plugin"
  let some ws := a.workspace | refuse usage "emits needs --workspace"
  if let some e := secondsError a.seconds then return ← refuse usage e
  unless a.rest.isEmpty do return ← refuse usage "emits takes no paths"
  let c : Accept.Config := { workspace := ws, mitosRoot := a.mitosRoot, plugin, model := "" }
  match ← checkInputs c a.expect with
  | .error e => refuse usage e
  | .ok i =>
    let ask := fun (program : FilePath) => do
      runEmits (← policyFor program a.seconds) program.toString
    match ← withWorker c i a.keep (a.cache.map FilePath.mk) ask with
    | .error e | .ok (.error e) => refuse usage s!"{plugin}: {e}"
    | .ok (.ok marks) =>
      for m in marks do IO.println m.toJson.compress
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
          | "emits" => emitsCommand a usage
          | "digest" => digestCommand a usage
          | _ => refuse usage s!"there is no command {cmd}: run, select, emits or digest"
    | [] => refuse usage "expected run, select, emits or digest"
  catch e =>
    IO.eprintln (ciLine s!"extract: {e}")
    return 2

#guard !longNumber "{\"start\":12345678901234567890,\"identKind\":\"123456789012345678901\"}"
#guard longNumber "{\"start\":123456789012345678901}"
#guard !longNumber "{\"k\":\"a\\\"123456789012345678901\"}" && longNumber "{\"k\":\"\\\\\"123456789012345678901}"
#guard statusOfExit 0 0 20 == .ok && statusOfExit 124 0 20 == .timeout &&
  statusOfExit 137 20000 20 == .timeout && statusOfExit 137 19999 20 == .killed &&
  statusOfExit 1 0 20 == .exited 1

open Lean in
/-- Audit the worker, cache and shared path-list and path-class theorems and require the decisions' proofs. -/
def audit (_ : AuditView.PrivateView) : CoreM Unit := do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let theorems := (← getEnv).constants.fold (fun acc n c =>
    if c.isTheorem && ((`MitosGate.Worker).isPrefixOf n || (`MitosGate.CacheEntry).isPrefixOf n ||
        (`MitosProtocol.PathList).isPrefixOf n || (`MitosProtocol.PathClass).isPrefixOf n)
    then acc.push n else acc) #[]
  for required in [``Scope.ofTag?_tag, ``Mark.parseShape_toJson, ``Mark.parse_toJson,
      ``Mark.textOk_of_parse, ``readSlice_eq_some_iff, ``statusOfExit_ok_iff, ``statusOfExit_killed,
      ``digestError_eq_none_iff, ``cacheHit_eq_true_iff, ``readList_eq_ok,
      ``MitosProtocol.PathList.parse_eq_ok_iff, ``MitosProtocol.PathList.decode_eq_some_ok_iff,
      ``MitosProtocol.PathClass.ofTag?_eq_some_iff, ``parseClasses_eq_ok] do
    unless theorems.contains required do throwError "missing worker theorem {required}"
  for n in theorems do
    for a in ← collectAxioms n do
      unless standard.contains a do throwError "{n} depends on the axiom {a}"

end MitosGate.Worker
