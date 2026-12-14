module

public import Lean.Data.Json
public import MitosGate.Accept
public import MitosGate.BuiltScan
public import MitosGate.Sandbox
public import MitosGate.Util
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic

@[expose] public section

/-!
# The worker

A worker is one plugin built into a program that reads a file's bytes on standard input and prints
its facts as marks: fact kind, identity kind, byte span and scope, with no key. The gate writes the
program into a judging directory, builds it there with core's packages read-only, and runs it under
the `worker` policy of `MitosGate.Sandbox`, one process per file. Whatever the program prints is
untrusted: `Mark.parse` reads each line as a closed grammar, and the consumer reads each key from
bytes it holds (`readFacts`), so a mark whose span does not read gives no fact.

`mitos-gate extract run` and `extract select` run a plugin only when its record, recomputed from
gate 0's inputs, equals `accepted/<P>.json` byte for byte (`checkRecord`). With `--cache <dir>` they keep each built worker
in `<dir>`, and a later call whose record check passed runs the kept one when everything its build
reads is the same (`cacheHit`). Gate 7 builds its own and keeps none.
-/

namespace MitosGate.Worker

open Lean (Json)
open System (FilePath)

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

/-- One mark from one line's JSON. The keys are read by name and a key a worker adds is ignored; the
values are a closed grammar: the three kinds, the four scopes, natural numbers, and a `target` on a
`binds` and on no other kind. -/
def Mark.parse (j : Json) : Except String Mark := do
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

theorem bind_ok {α β : Type} (a : α) (f : α → Except String β) :
    (Except.ok a >>= f) = f a := rfl

/-- The grammar reads back what `toJson` writes. -/
theorem Mark.parse_toJson (m : Mark) : Mark.parse m.toJson = .ok m := by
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
    simp only [Mark.parse, g1, g2, g3, g4, g5, g6, hsc, bind_ok]
    rfl
  | requires =>
    have g1 : (Mark.toJson ⟨.requires, ik, st, ln, sc⟩).getObjValAs? String "kind" = .ok "requires" := rfl
    have g2 : (Mark.toJson ⟨.requires, ik, st, ln, sc⟩).getObjValAs? String "identKind" = .ok ik := rfl
    have g3 : (Mark.toJson ⟨.requires, ik, st, ln, sc⟩).getObjValAs? Nat "start" = .ok st := rfl
    have g4 : (Mark.toJson ⟨.requires, ik, st, ln, sc⟩).getObjValAs? Nat "len" = .ok ln := rfl
    have g5 : (Mark.toJson ⟨.requires, ik, st, ln, sc⟩).getObjValAs? String "scope" = .ok sc.tag := rfl
    have g6 : ∃ e, (Mark.toJson ⟨.requires, ik, st, ln, sc⟩).getObjVal? "target" = .error e := ⟨_, rfl⟩
    obtain ⟨e, g6⟩ := g6
    simp only [Mark.parse, g1, g2, g3, g4, g5, g6, hsc, bind_ok]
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
    simp only [Mark.parse, g1, g2, g3, g4, g5, g6, g7, g8, hsc, bind_ok]
    rfl

/-! ## Reading keys from bytes the consumer holds -/

/-- The text of `bytes` at `len` bytes from `start`, when that is within `bytes` and is itself
UTF-8. A slice of UTF-8 text that is UTF-8 starts and ends on character boundaries, so a span that
cuts a character reads as nothing, as core's `Span.text` does. -/
def readSlice (bytes : ByteArray) (start len : Nat) : Option String :=
  if start + len ≤ bytes.size then String.fromUTF8? (bytes.extract start (start + len)) else none

theorem readSlice_eq_some_iff {bytes : ByteArray} {start len : Nat} {k : String} :
    readSlice bytes start len = some k ↔
      start + len ≤ bytes.size ∧ String.fromUTF8? (bytes.extract start (start + len)) = some k := by
  by_cases h : start + len ≤ bytes.size <;> simp [readSlice, h]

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

/-- The text of `WorkerMain.lean`. Every name starts from `_root_`, as the Challenge's do. `run`
prints one line of JSON per fact of the extractor on standard input; `reads` prints `y` or `n`
for each path of its input, which holds each path followed by a NUL byte, as the model's `reads`
says. -/
def source (plugin model : String) : String :=
  s!"import Mitos.Core
import Lean.Data.Json
import Plugins.{plugin}
import {Accept.modelModule model}

/-! Generated by mitos-gate. Do not edit. -/

open Lean in
def markJson (f : _root_.Mitos.Fact) : Json :=
  let (k, extra) : String × List (String × Json) := match f.kind with
    | .provides => (\"provides\", [])
    | .requires => (\"requires\", [])
    | .binds t => (\"binds\", [(\"target\", Json.mkObj [(\"kind\", toJson t.kind), (\"key\", toJson t.key)])])
  let s : String := match f.scope with
    | .runtime => \"runtime\" | .dev => \"dev\" | .test => \"test\" | .build => \"build\"
  Json.mkObj ([(\"kind\", toJson k), (\"identKind\", toJson f.ident.kind), (\"start\", toJson f.span.start),
    (\"len\", toJson f.span.len), (\"scope\", toJson s)] ++ extra)

def main (args : List String) : IO UInt32 := do
  let bytes ← (← IO.getStdin).readBinToEnd
  let some s := String.fromUTF8? bytes
    | do IO.eprintln \"standard input is not UTF-8\"; return 3
  match args with
  | [\"run\"] =>
    for f in (_root_.{plugin}.extractor).run s do
      IO.println (markJson f).compress
    return 0
  | [\"reads\"] =>
    for path in (s.splitOn \"\\x00\").dropLast do
      IO.println (if _root_.{modelNamespace model}.reads path then \"y\" else \"n\")
    return 0
  | _ => IO.eprintln \"usage: worker run | worker reads\"; return 2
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
`packages` read-only, as the comparator's run does, and no network. Returns the program's real
path, or what Lake printed. -/
def build (dir packages : FilePath) : IO (Except String FilePath) := do
  let argv := #["--kill-after=10", toString buildSeconds, "bwrap"] ++
    Accept.lakeArgv dir packages Accept.lakeState #["build", "worker"]
  let r ← runOutput "timeout" argv dir
  if r.exitCode != 0 then return .error (failureText (r.stdout ++ r.stderr))
  return .ok (← IO.FS.realPath (dir / ".lake" / "build" / "bin" / "worker"))

/-! ## Running it -/

/-- How a launch ended. -/
inductive Status where
  | ok
  | timeout
  | exited (code : UInt32)
  | inputTooLarge
  | outputTooLarge
  | badOutput (why : String)
  /-- `Sandbox.refusals` found these reasons, and nothing started. -/
  | refused (rs : List Sandbox.Refusal)
  deriving BEq, Repr

def Status.tag : Status → String
  | .ok => "ok" | .timeout => "timeout" | .exited n => s!"exit {n}"
  | .inputTooLarge => "input-too-large" | .outputTooLarge => "output-too-large"
  | .badOutput why => s!"bad-output: {why}"
  | .refused rs => s!"refused: {Sandbox.Refusal.describe rs}"

/-- `timeout(1)` exits 124 when it stopped the command and 137 when it had to kill it. -/
def statusOfExit : UInt32 → Status
  | 0 => .ok
  | 124 => .timeout
  | 137 => .timeout
  | n => .exited n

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
and standard error. It refuses, starting nothing, for every reason of `Sandbox.refusals`, a root
caller among them, as `Sandbox.spawn` does. It starts `Sandbox.argv` with its own
`IO.Process.spawn`, not through `Sandbox.spawn`, because it feeds standard input (#1071 moves it
onto `Sandbox.spawn`). A launch that prints more than `caps.output` bytes is killed. -/
def launch (policy : Sandbox.Policy) (program : String) (args : Array String) (input : ByteArray)
    (caps : Caps := {}) : IO Ran := do
  if input.size > caps.input then return ⟨.inputTooLarge, .empty, ""⟩
  let argv := Sandbox.argv policy program args
  if let rs@(_ :: _) ← Sandbox.refusals program argv then return ⟨.refused rs, .empty, ""⟩
  flushParentStdoutBeforeChild
  let child ← IO.Process.spawn
    { cmd := argv[0]!, args := argv.extract 1 argv.size, stdin := .piped, stdout := .piped,
      stderr := .piped }
  let (stdin, child) ← child.takeStdin
  let feed ← IO.asTask (do try stdin.write input; stdin.flush catch _ => pure ()) .dedicated
  let err ← IO.asTask (BuiltScan.drainKeep child.stderr caps.stderr) .dedicated
  let out ← BuiltScan.readCapped child.stdout caps.output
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
  discard <| IO.wait feed
  return ⟨statusOfExit code, out, ← stderr ()⟩

/-- The marks of a worker's output: one line of JSON each, and no line but those. -/
def parseMarks (out : ByteArray) : Except String (Array Mark) := do
  let some text := String.fromUTF8? out | throw "the output is not UTF-8"
  let lines := (text.splitOn "\n").filter (!·.isEmpty)
  if text.length > 0 && !text.endsWith "\n" then throw "the output ends inside a line"
  lines.toArray.mapM fun l => do Mark.parse (← Json.parse l)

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

/-- The answers of `reads` over `paths`: one launch for all of them. -/
def runReads (policy : Sandbox.Policy) (program : String) (paths : Array String) (caps : Caps := {}) :
    IO (Except String (Array Bool)) := do
  let input := (String.join (paths.toList.map (· ++ "\x00"))).toUTF8
  let r ← launch policy program #["reads"] input caps
  if r.status != .ok then return .error s!"the worker ended: {r.status.tag}: {oneLine r.err}"
  let some text := String.fromUTF8? r.out | return .error "the worker's answers are not UTF-8"
  let answers := (text.splitOn "\n").dropLast
  if answers.length != paths.size || answers.any (fun a => a != "y" && a != "n") then
    return .error "the worker did not answer y or n for each path"
  return .ok (answers.toArray.map (· == "y"))

/-! ## The record check -/

/-- The fields of a record, as `(name, line)` pairs. -/
def recordLines (text : String) : List (String × String) :=
  (text.splitOn "\n").map fun l => ((l.splitOn ":").headD "", l)

/-- The names of the lines of `want` that differ from those of `have_`, or `["length"]`. -/
def differingFields (want have_ : String) : List String :=
  let (w, h) := (recordLines want, recordLines have_)
  if w.length != h.length then ["the record's shape"]
  else (w.zip h).filterMap fun (a, b) => if a.2 != b.2 then some (trim a.1) else none

/-- Gate 0's inputs for `plugin` when `accepted/<plugin>.json` is the record they give, byte for
byte, or why not. The record's `model` names the model to read, and then the whole record is
recomputed, with `paranoid` false and with it true, and compared: no other field of the file is
believed. Gate 0's report is captured, so standard output stays the caller's. -/
def checkRecord (c : Accept.Config) : IO (Except String Accept.Inputs) := do
  unless Accept.validIdent c.plugin do return .error s!"`{c.plugin}` is not a plain identifier"
  let file := c.workspace / "accepted" / s!"{c.plugin}.json"
  unless ← file.pathExists do return .error s!"{c.plugin}: there is no record {file}"
  let bytes ← IO.FS.readBinFile file
  let some text := String.fromUTF8? bytes | return .error s!"{c.plugin}: the record is not UTF-8"
  let some model := (Json.parse text >>= fun j => j.getObjValAs? String "model").toOption
    | return .error s!"{c.plugin}: the record names no model"
  let c := { c with model }
  let pluginFile := c.workspace / "Plugins" / s!"{c.plugin}.lean"
  let (log, r) ← IO.FS.withIsolatedStreams (Accept.provenance c pluginFile).run
  match r with
  | .error _ => return .error s!"{c.plugin}: gate 0 refused it: {oneLine (trim log)}"
  | .ok i =>
    -- A record is only hashes of public inputs, so it does not show that gate 1 passed, and the
    -- build below runs whatever a `#eval` or an `initialize` in the plugin says.
    let (log, r) ← IO.FS.withIsolatedStreams (Accept.lint c pluginFile i).run
    if let .error _ := r then
      return .error s!"{c.plugin}: gate 1 refused it: {oneLine (trim log)}"
    let chal := Accept.challenge c.plugin i.models.model
    let adequacy := Accept.adequacyChallenge i.models
    let mut off : List String := []
    for paranoid in [false, true] do
      let want ← Accept.recordText { c with paranoid } i chal adequacy
      if want == text then return .ok i
      if !paranoid then off := differingFields want text
    return .error s!"{c.plugin}: accepted/{c.plugin}.json differs from the record recomputed from the plugin, the models, core and the toolchain, in {", ".intercalate off}"

/-! ## A cache of built workers -/

/-- The layout of a cache entry and of `cacheInputs`. A change to either changes it, so an entry of
an older gate is never read as one of this gate. -/
def cacheFormat : String := "mitos-worker-cache 1"

/-- What a worker's build reads that the gate writes or pins, in a fixed order: the cache's format,
the commit of the Lean that built the gate, the toolchain pin and core's Lake manifest, then each
file of the judging directory, core's files first, by its path. `withWorker` writes exactly these
files, so two calls with equal inputs build the same worker. -/
def cacheInputs (githash : String) (i : Accept.Inputs) (files : List (FilePath × String)) :
    List (String × String) :=
  [("format", cacheFormat), ("gate-lean-githash", githash), ("lean-toolchain", i.toolchain),
    ("core-lake-manifest", i.lake.core)] ++ i.core.toList ++ files.map fun (p, t) => (p.toString, t)

/-- The text of a cache entry's `inputs.json`. -/
def entryText (inputs : List (String × String)) : String := (Lean.toJson inputs).compress

/-- The inputs an entry's `inputs.json` holds, when it reads as a list of pairs of strings. -/
def storedInputs (text : String) : Except String (List (String × String)) :=
  Json.parse text >>= Lean.fromJson?

/-- Whether an entry whose `inputs.json` is `stored` holds the worker built from `inputs`. The
entry's name, a SHA-256 of its text, only finds it: the decision compares the whole inputs, so
neither a collision nor an entry written for other inputs serves a worker. -/
def cacheHit (stored : String) (inputs : List (String × String)) : Bool :=
  match storedInputs stored with
  | .ok xs => xs == inputs
  | .error _ => false

/-- A cached worker serves a call only when its entry reads back as exactly the call's inputs. -/
theorem cacheHit_eq_true_iff {stored : String} {inputs : List (String × String)} :
    cacheHit stored inputs = true ↔ storedInputs stored = .ok inputs := by
  unfold cacheHit
  split
  · rename_i xs h
    rw [h, beq_iff_eq]
    exact ⟨fun e => e ▸ rfl, fun e => by cases e; rfl⟩
  · rename_i e h
    rw [h]
    exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

#guard cacheHit (entryText [("a", "x\x00\"\n"), ("b/c.lean", "é")]) [("a", "x\x00\"\n"), ("b/c.lean", "é")]
#guard !cacheHit (entryText [("a", "x")]) [("a", "y")]
#guard !cacheHit (entryText [("a", "x")]) [("a", "x"), ("b", "")]
#guard !cacheHit (entryText [("a", "x"), ("b", "y")]) [("b", "y"), ("a", "x")]
#guard !cacheHit "" [] && !cacheHit "{}" [] && cacheHit "[]" []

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

/-! ## Making a worker for an accepted plugin -/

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
  let packages ← IO.FS.realPath (c.mitosRoot / "core" / ".lake" / "packages")
  let dir ← IO.FS.realPath (← IO.FS.createTempDir)
  try
    Accept.writeJudging dir i files
    if let some out ← Accept.resolveJudgeLake dir packages then
      return .error s!"the judging workspace does not resolve with core's pins: {oneLine (trim out)}"
    match ← build dir packages with
    | .error out => return .error s!"the worker does not build: {oneLine (trim out)}"
    | .ok program =>
      IO.eprintln (ciLine s!"extract: {c.plugin}: the worker built")
      if let some cache := cache then storeWorker cache program inputs
      return .ok (← act program)
  finally
    if keep then IO.println (ciLine s!"  (judging directory kept: {dir})")
    else IO.FS.removeDirAll dir

/-! ## A list of paths in a file -/

/-- The most bytes `--paths-from` reads: the worker's input cap, which `extract select` gives the
worker the same paths under. -/
def maxListBytes : Nat := ({} : Caps).input

/-- The pieces of a list's text before each NUL, and the empty piece after the last. -/
def listPieces (text : String) : List String := (text.splitOn "\x00").dropLast

/-- The paths of a `--paths-from` list: each path followed by one NUL, as `runReads` writes them to
the worker, so no path is cut at a space or a newline. Refused unless the text is exactly its
paths, each non-empty and followed by a NUL. -/
def readList (text : String) : Except String (List String) :=
  if (listPieces text).contains "" then .error "a path is empty"
  else if String.join ((listPieces text).map (· ++ "\x00")) != text then
    .error "the list does not end in a NUL"
  else .ok (listPieces text)

/-- A list `readList` accepts is its paths, each followed by a NUL, and none of them is empty. -/
theorem readList_eq_ok {text : String} {ps : List String} (h : readList text = .ok ps) :
    String.join (ps.map (· ++ "\x00")) = text ∧ ∀ p ∈ ps, p ≠ "" := by
  unfold readList at h
  split at h
  · cases h
  · rename_i hne
    split at h
    · cases h
    · rename_i hj
      cases h
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hj
      refine ⟨hj, ?_⟩
      intro p hp hpe
      subst hpe
      exact hne (by simpa using hp)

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
  | f :: rest, a =>
    if f.startsWith "--" then .error s!"unknown or incomplete option {f}"
    else parseArgs rest { a with rest := a.rest ++ [f] }
  | [], a => .ok a

def policyFor (program : FilePath) (seconds : Nat) : IO Sandbox.Policy := do
  let p ← Sandbox.workerPolicy program.toString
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
  let some text := String.fromUTF8? (← IO.FS.readBinFile f)
    | return .error s!"--paths-from {f} is not UTF-8"
  return (readList text).mapError (s!"--paths-from {f}: " ++ ·)

/-- `extract run`: one JSON line per file, in order. 0 when every file ended `ok`, 1 when one did
not, 2 when nothing ran. -/
def runCommand (a : Args) (usage : String) : IO UInt32 := do
  let [plugin] := a.plugins | refuse usage "run takes one --plugin"
  if let some e := secondsError a.seconds then return ← refuse usage e
  let some ws := a.workspace | refuse usage "run needs --workspace"
  if a.rest.isEmpty then return ← refuse usage "run needs at least one file"
  let c : Accept.Config := { workspace := ws, mitosRoot := a.mitosRoot, plugin, model := "" }
  match ← checkRecord c with
  | .error e => refuse usage e
  | .ok i =>
    let run := fun (program : FilePath) => do
      let policy ← policyFor program a.seconds
      let mut bad := false
      for f in a.rest do
        let r ← runFile policy program.toString (← IO.FS.readBinFile f)
        IO.println (FileResult.toJson f r).compress
        if r.status != .ok then bad := true
      return bad
    match ← withWorker c i a.keep (a.cache.map FilePath.mk) run with
    | .error e => refuse usage s!"{plugin}: {e}"
    | .ok bad => return if bad then 1 else 0

/-- The plugins with a record in `<workspace>/accepted`, by name. -/
def acceptedPlugins (ws : FilePath) : IO (List String) := do
  let dir := ws / "accepted"
  unless ← dir.pathExists do return []
  let names := (← dir.readDir).filterMap fun e =>
    if e.path.extension == some "json" then some e.path.fileStem.get! else none
  return names.toList.mergeSort (· ≤ ·)

/-- `extract select`: `<path><TAB><plugin>` for each path a plugin's model reads. -/
def selectCommand (a : Args) (usage : String) : IO UInt32 := do
  let some ws := a.workspace | refuse usage "select needs --workspace"
  if let some e := secondsError a.seconds then return ← refuse usage e
  if a.rest.isEmpty then return ← refuse usage "select needs at least one path"
  let plugins ← if a.plugins.isEmpty then acceptedPlugins ws else pure a.plugins
  let mut hits : Array (String × String) := #[]
  for plugin in plugins do
    let c : Accept.Config := { workspace := ws, mitosRoot := a.mitosRoot, plugin, model := "" }
    match ← checkRecord c with
    | .error e => return ← refuse usage e
    | .ok i =>
      let ask := fun (program : FilePath) => do
        runReads (← policyFor program a.seconds) program.toString a.rest.toArray
      match ← withWorker c i a.keep (a.cache.map FilePath.mk) ask with
      | .error e => return ← refuse usage s!"{plugin}: {e}"
      | .ok (.error e) => return ← refuse usage s!"{plugin}: {e}"
      | .ok (.ok answers) =>
        for (path, yes) in a.rest.zip answers.toList do
          if yes then hits := hits.push (path, plugin)
  for (path, plugin) in hits do IO.println s!"{path}\t{plugin}"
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
          | _ => refuse usage s!"there is no command {cmd}: run or select"
    | [] => refuse usage "expected run or select"
  catch e =>
    IO.eprintln (ciLine s!"extract: {e}")
    return 2

#guard statusOfExit 0 == .ok && statusOfExit 124 == .timeout && statusOfExit 137 == .timeout &&
  statusOfExit 1 == .exited 1

end MitosGate.Worker
