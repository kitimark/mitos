module

public import Lean.Data.Json
public import MitosGate.Corpus
public import MitosGate.IndexMod
public import MitosGate.Sandbox
public import MitosGate.Worker
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Suite.SandboxProbes
public import MitosGateTest.Workspace

@[expose] public section

/-!
The worker (P3-005, #666): `mitos-gate extract`, and the pieces of `MitosGate.Worker` that it runs.

The pure half reads worker output as the gate does: `Mark.parse` takes the closed grammar and
refuses what is off it, and `readObservations` reads the text of each field from the bytes the gate
holds, so one span that cuts a character or leaves the file refuses the whole file.

The program half runs `extract run` on acme's accepted GoMod plugin over the 8 cases of the GoMod
corpus and compares what the gate reads from the marks with `expected.tsv`; reads what `extract
types` prints for each plugin; takes the digest of the
plugin's inputs, changes one byte of the plugin or of its corpus, and requires another digest, and
exit 2 with no run for `--expect` with the old one; and runs
`extract select` over paths; and runs both with `--cache`, which keeps a worker and serves it only
to a call with the same inputs. A launch that outlives its limit is stopped, and one that prints too
much is killed, through `Worker.launch`, the function `extract run` and gate 7 launch with. Its
program is a stand-in (`bash` in a busy loop, `yes`), so no diverging plugin is needed.

Like `SandboxProbes`, the program half needs a normal user, `bwrap`, unprivileged user namespaces,
and a core whose packages are built. It fails when they are missing. One case runs for every
caller: `Worker.launch` refuses a root caller, which `unshare --user --map-root-user` makes on any
host (`worker root launch refused`).
-/

namespace MitosGateTest.Suite.Extract

open Lean (Json)
open MitosGate MitosGate.Worker
open System (FilePath)

/-! ### The grammar -/

/-- `got` does not hold `part`. -/
def lacks (got part : String) : Bool := (got.splitOn part).length == 1


def parseLine (s : String) : Except String Mark := Json.parse s >>= Mark.parse

def ok (s : String) : Bool := (parseLine s).isOk

/-- A mark's line: its type, and each field as the JSON given. -/
def markOf (type : String) (fields : List String) : String :=
  s!"\{\"type\":{type},\"fields\":[{",".intercalate fields}]}"

def good : String :=
  markOf "\"go.requirement\"" ["{\"name\":\"module\",\"start\":7,\"len\":13}",
    "{\"name\":\"version\",\"start\":21,\"len\":6}"]

/-- Each of these differs from a good mark by one thing the grammar refuses. -/
def refused : List (String × String) :=
  let field := fun (f : String) => markOf "\"t\"" ["{\"name\":\"n\",\"start\":0,\"len\":1}", f]
  [ ("no type", "{\"fields\":[{\"name\":\"n\",\"start\":0,\"len\":1}]}"),
    ("a type that is a number", markOf "1" ["{\"name\":\"n\",\"start\":0,\"len\":1}"]),
    ("an empty type", markOf "\"\"" ["{\"name\":\"n\",\"start\":0,\"len\":1}"]),
    ("a type with a tab", markOf "\"go\\tmodule\"" ["{\"name\":\"n\",\"start\":0,\"len\":1}"]),
    ("a type with a C1 control",
      markOf "\"go\\u0085\"" ["{\"name\":\"n\",\"start\":0,\"len\":1}"]),
    ("no fields", "{\"type\":\"t\"}"),
    ("an empty list of fields", markOf "\"t\"" []),
    ("fields that are not a list",
      "{\"type\":\"t\",\"fields\":{\"name\":\"n\",\"start\":0,\"len\":1}}"),
    ("a field that is not an object", field "[\"n\",0,1]"),
    ("a negative start", field "{\"name\":\"m\",\"start\":-1,\"len\":1}"),
    ("a fractional length", field "{\"name\":\"m\",\"start\":0,\"len\":1.5}"),
    ("a string start", field "{\"name\":\"m\",\"start\":\"0\",\"len\":1}"),
    ("a field with no start", field "{\"name\":\"m\",\"len\":1}"),
    ("a field with no length", field "{\"name\":\"m\",\"start\":0}"),
    ("a field with no name", field "{\"start\":0,\"len\":1}"),
    ("an empty field name", field "{\"name\":\"\",\"start\":0,\"len\":1}"),
    ("a field name with a newline", field "{\"name\":\"b\\nc\",\"start\":0,\"len\":1}"),
    ("a line that is not an object", "[1,2]"),
    ("a line that is not JSON", "go.module 7 13") ]

def grammar : CheckM Unit := do
  expect "Mark.parse reads a mark" (ok good) "the good line is refused"
  expectEq "Mark.parse keeps each field" (parseLine good).toOption
    (some ⟨"go.requirement", [⟨"module", 7, 13⟩, ⟨"version", 21, 6⟩]⟩)
  expect "Mark.parse ignores a key it does not know"
    (ok ((good.dropEnd 1).toString ++ ",\"extra\":1}")) "an extra key is refused"
  for (what, line) in refused do
    expect s!"Mark.parse refuses {what}" (!ok line) s!"{line} is read"
  let m : Mark := ⟨"env.bind", [⟨"name", 3, 4⟩, ⟨"target", 9, 2⟩]⟩
  expectEq "Mark.parse reads what Mark.toJson writes" (Mark.parse m.toJson |>.toOption) (some m)
  expect "Mark.parse keeps text that is not ASCII"
    (ok (markOf "\"módulo\"" ["{\"name\":\"é\",\"start\":0,\"len\":1}"]))
    "a type that is not ASCII is refused"
  let line := good ++ "\n"
  expect "parseMarks reads lines that each end in a newline" (parseMarks line.toUTF8).isOk line
  expect "parseMarks refuses output that ends inside a line"
    (match parseMarks good.toUTF8 with
     | .error e => (e.splitOn "ends inside a line").length > 1
     | .ok _ => false) good

/-- A declared type's line, with these texts in place of its scope and of its one shape. -/
def typeOf (scope shape : String) : String :=
  s!"\{\"name\":\"t\",\"scope\":{scope},\"site\":\"a\",\"gap\":false,\"shapes\":[{shape}]}"

def shapeOf (parts : String) : String :=
  s!"\{\"fields\":[\"a\"],\"key\":\{\"kind\":\"k\",\"parts\":[{parts}]}}"

def typeGrammar : CheckM Unit := do
  let parse := fun (s : String) => (Json.parse s >>= TypeDecl.parse).toOption
  expectEq "TypeDecl.parse keeps each part" (parse (typeOf "\"test\"" (shapeOf "{\"lit\":\"/\"},{\"field\":\"a\"}")))
    (some ⟨"t", .test, "a", false, [⟨["a"], some ⟨"k", [.lit "/", .field "a"]⟩⟩]⟩)
  expectEq "TypeDecl.parse reads a shape without a key" (parse (typeOf "\"dev\"" "{\"fields\":[\"a\"]}"))
    (some ⟨"t", .dev, "a", false, [⟨["a"], none⟩]⟩)
  for (what, line) in [
      ("an unknown scope", typeOf "\"prod\"" (shapeOf "{\"field\":\"a\"}")),
      ("a key that is null", typeOf "\"dev\"" "{\"fields\":[\"a\"],\"key\":null}"),
      ("a part that is a text and a field",
        typeOf "\"dev\"" (shapeOf "{\"lit\":\"/\",\"field\":\"a\"}")),
      ("a part that is neither", typeOf "\"dev\"" (shapeOf "{}")),
      ("an empty text in a key", typeOf "\"dev\"" (shapeOf "{\"lit\":\"\"}")),
      ("a field name with a control character", typeOf "\"dev\"" "{\"fields\":[\"a\\tb\"]}"),
      ("a type with no gap",
        "{\"name\":\"t\",\"scope\":\"dev\",\"site\":\"a\",\"shapes\":[]}"),
      ("a mark", good)] do
    expect s!"TypeDecl.parse refuses {what}" (parse line).isNone line

/-- Texts full of digits, quotes and backslashes. -/
def oddTexts : List String :=
  ["k", "1234567890123456789012345", "\"12345678901234567890123\"", "a\\",
    "\\\"0000000000000000000000", "módulo/ä€𝄞", "{\"start\":99999999999999999999999}"]

/-- Marks of one to three fields, whose numbers run up to 19 digits and whose texts are
`oddTexts`: what `longNumber` must not take for a long number. -/
def generatedMarks : List Mark := Id.run do
  let mut out := #[]
  for t in oddTexts do
    for u in oddTexts do
      for n in [0, 7, 67108864, 9999999999999999999] do
        let f : FieldMark := ⟨u, n, 9999999999999999999 - n⟩
        for fields in [[f], [f, ⟨"x", n, 0⟩], [⟨t, 0, n⟩, f, f]] do
          out := out.push ⟨t, fields⟩
  return out.toList

/-- Declared types of every scope, with and without a key, with each of `texts` in every place. -/
def generatedTypes (texts : List String) : List TypeDecl := Id.run do
  let mut out := #[]
  for t in texts do
    for sc in Scope.all do
      for gap in [false, true] do
        for shapes in [[], [⟨[], none⟩], [⟨[t, "x"], none⟩, ⟨["x"], some ⟨t, []⟩⟩],
            [⟨["x"], some ⟨"k", [.lit t, .field t, .lit "/"]⟩⟩]] do
          out := out.push ⟨t, sc, t, gap, shapes⟩
  return out.toList

def numberGuard : CheckM Unit := do
  let lines := generatedMarks.map (·.toJson.compress)
  expect s!"longNumber passes the {lines.length} lines of generated marks"
    (lines.all (!longNumber ·)) (toString (lines.find? longNumber))
  expectEq "parseMarks reads back every generated mark"
    ((parseMarks (String.join (lines.map (· ++ "\n"))).toUTF8).toOption.map (·.toList))
    (some generatedMarks)
  let types := generatedTypes oddTexts
  expectEq "parseTypes reads back every generated type"
    ((parseTypes (String.join (types.map (·.toJson.compress ++ "\n"))).toUTF8).toOption.map (·.toList))
    (some types)
  let digits := fun (n : Nat) => String.ofList (List.replicate n '9')
  let at20 := markOf "\"t\"" [s!"\{\"name\":\"x\",\"start\":{digits 20},\"len\":1}"] ++ "\n"
  expect "parseMarks reads a number of 20 digits" (parseMarks at20.toUTF8).isOk at20
  let at21 := at20.replace (digits 20) (digits 21)
  expect "parseMarks refuses a number of 21 digits" (!(parseMarks at21.toUTF8).isOk) at21
  let huge := markOf "\"t\"" [s!"\{\"name\":\"x\",\"start\":0,\"len\":{digits 4000000}}"] ++ "\n"
  let t0 ← IO.monoMsNow
  let r := parseMarks huge.toUTF8
  let refused := !r.isOk
  let ms := (← IO.monoMsNow) - t0
  expect "parseMarks refuses a number of 4000000 digits in linear time" (refused && ms < 5000)
    s!"refused {refused} in {ms} ms"

/-! ### The digest check -/

def digestMessage : CheckM Unit := do
  expect "without --expect any digest passes" (digestError none "aa").isNone
  expect "the expected digest passes" (digestError (some "aa") "aa").isNone
  expect "another digest is refused, and both are named"
    (((digestError (some "aa") "bb").map fun m => !lacks m "aa" && !lacks m "bb") == some true)

/-! ### Reading texts -/

def readTable : CheckM Unit := do
  let bytes := "módulo/α".toUTF8
  let at_ := fun (s l : Nat) => readSlice bytes s l
  expectEq "readSlice reads a span of ASCII" (at_ 0 1) (some "m")
  expectEq "readSlice reads a whole character" (at_ 1 2) (some "ó")
  expectEq "readSlice refuses a span that starts inside a character" (at_ 2 2) none
  expectEq "readSlice refuses a span that ends inside a character" (at_ 1 1) none
  expectEq "readSlice reads a two-byte tail" (at_ (bytes.size - 2) 2) (some "α")
  expectEq "readSlice refuses a span past the end" (at_ (bytes.size - 1) 2) none
  expectEq "readSlice refuses a start past the end" (at_ (bytes.size + 1) 0) none
  expectEq "readSlice reads the empty span at the end" (at_ bytes.size 0) (some "")
  expectEq "readSlice reads the empty span at the start" (at_ 0 0) (some "")
  expectEq "readSlice refuses an empty span that starts inside a character" (at_ 2 0) none
  let mark := fun (spans : List (Nat × Nat)) =>
    (⟨"t", spans.map fun (s, l) => ⟨"f", s, l⟩⟩ : Mark)
  expectEq "readObservations gives each field the text at its span"
    ((readObservations bytes [mark [(0, 1), (1, 2)], mark [(1, 2)]]).toOption.map
      (·.map fun o => o.fields.map (·.text))) (some [["m", "ó"], ["ó"]])
  for (what, marks) in [("mark", [mark [(0, 1)], mark [(2, 1)]]),
      ("field of a mark whose other field reads", [mark [(0, 1), (2, 1)]])] do
    expect s!"readObservations refuses a file when one {what} does not read"
      (!(readObservations bytes marks).isOk) "a span that cuts a character gave an observation"
  expect "readObservations refuses a file that is not UTF-8"
    (!(readObservations (ByteArray.mk #[0xff, 0x61]) []).isOk) "bytes that are not UTF-8 gave observations"

/-! ### The launch -/

/-- The path of `name` under `/usr/bin` as the sandbox wants it: its own real path. -/
def usrBin (name : String) : IO String := do
  return (← IO.FS.realPath s!"/usr/bin/{name}").toString

def launchChecks (unique : String) : CheckM Unit := do
  let policy := fun (program : String) (seconds : Nat) => do
    IO.ofExcept ((← Sandbox.workerPolicy program).tighten seconds)
  let bash ← usrBin "bash"
  -- Exercise the same host detection and launch as extract run, including the loader.
  let actual ← policyFor bash 10
  let check := r#"[[ ! -w / && ! -w /usr && ! -w /dev && ! -e /etc/passwd ]] || exit 1
for p in "$@"; do
  [[ -L $p && $p -ef /usr$p && ! -w $p ]] || exit 2
done"#
  let aliases ← Sandbox.systemLinks "/"
  let r ← launch actual bash (#["-c", check, "worker"] ++ aliases.toArray) .empty
  expectEq "worker system paths are read-only inside the sandbox" r.status Status.ok
  -- a plugin over its time limit: busy, not asleep
  let marker := s!"extract-busy-{unique}"
  let t0 ← IO.monoMsNow
  let r ← launch (← policy bash 2) bash #["-c", s!"while :; do :; done # {marker}"] .empty
  let ms := (← IO.monoMsNow) - t0
  expectEq "a program over its time limit is stopped" r.status Status.timeout
  expect "the stop comes after the limit and well before the policy's" (2000 ≤ ms && ms ≤ 15000)
    s!"{ms} ms"
  IO.sleep 500
  let left ← SandboxProbes.live marker
  SandboxProbes.reap marker
  expect "nothing of a program that was stopped is left running" left.isEmpty (toString left)
  -- it is killed before its limit, as by the kernel at the memory limit
  let t0 ← IO.monoMsNow
  let r ← launch (← policy bash 10) bash #["-c", "kill -KILL $$"] .empty
  let ms := (← IO.monoMsNow) - t0
  expect "a program killed before its time limit is killed, not a timeout"
    (r.status == .killed && ms < 10000) s!"{repr r.status |>.pretty} after {ms} ms"
  -- it prints more than its cap
  let yes ← usrBin "yes"
  let r ← launch (← policy yes 10) yes #[] .empty { output := 4096 }
  expectEq "a program that prints past its cap is stopped" r.status Status.outputTooLarge
  -- it ends by itself
  let tru ← usrBin "true"
  let r ← runFile (← policy tru 10) tru .empty
  expect "a program that prints nothing ends ok with no marks" (r.status == .ok && r.marks.isEmpty)
    (repr r.status |>.pretty)
  let fls ← usrBin "false"
  let r ← runFile (← policy fls 10) fls .empty
  expectEq "a program that fails is its exit code" r.status (Status.exited 1)
  let big ← launch (← policy tru 10) tru #[] (ByteArray.mk (Array.replicate 5 0)) { input := 4 }
  expectEq "an input past its cap is not launched" big.status Status.inputTooLarge
  let edge ← launch (← policy tru 10) tru #[] (ByteArray.mk (Array.replicate 4 0)) { input := 4 }
  expectEq "an input of exactly its cap is launched" edge.status Status.ok
  let head ← usrBin "head"
  let atCap ← launch (← policy head 10) head #["-c", "10", "/dev/zero"] .empty { output := 10 }
  expect "an output of exactly its cap is kept" (atCap.status == .ok && atCap.out.size == 10)
    s!"{repr atCap.status |>.pretty}, {atCap.out.size} bytes"
  let pastCap ← launch (← policy head 10) head #["-c", "11", "/dev/zero"] .empty { output := 10 }
  expectEq "an output one byte past its cap is stopped" pastCap.status Status.outputTooLarge
  -- what it prints is not marks
  let echo ← usrBin "echo"
  let r ← runFile (← policy echo 10) echo .empty
  expect "a line that is not a mark is bad output" (match r.status with | .badOutput _ => true | _ => false)
    (repr r.status |>.pretty)

/-! ### Many files through one worker -/

/-- A worker of `run-batch`'s protocol in bash: each file's body says what to do. -/
def batchScript (marker : String) : String := s!"# {marker}
while IFS= read -r n; do
  [ -z \"$n\" ] && exit 0
  IFS= read -r -N \"$n\" body
  case \"$body\" in
    slow) while :; do :; done ;;
    crash) kill -KILL $$ ;;
    big) out=$(printf 'a%.0s' $(seq 5000)) ;;
    bad) out=$'nope\\n' ;;
    *) out='\{\"fields\":[\{\"len\":0,\"name\":\"x\",\"start\":0}],\"type\":\"'\"$body\"'\"}'$'\\n' ;;
  esac
  printf '%s\\n%s' \"$\{#out}\" \"$out\"
done"

/-- The same worker as `run`, one file in a process: every file it ends well is the type `alone`. -/
def aloneScript : String := "body=$(cat)
case \"$body\" in
  crash) kill -KILL $$ ;;
  bad) echo nope ;;
  *) echo '{\"fields\":[{\"len\":0,\"name\":\"x\",\"start\":0}],\"type\":\"alone\"}' ;;
esac"

def batchChecks (unique : String) : CheckM Unit := do
  let bash ← usrBin "bash"
  let marker := s!"extract-batch-{unique}"
  let policy ← IO.ofExcept ((← Sandbox.workerPolicy bash).tighten 2)
  let whole ← Sandbox.workerPolicy bash
  let go := fun (whole : Sandbox.Policy) (seconds : Nat) (inputs : Array (Option ByteArray)) => do
    let got ← IO.mkRef (#[] : Array FileResult)
    runFiles policy whole bash seconds inputs (fun r => got.modify (·.push r)) { output := 4096 }
      #["-c", aloneScript, "worker"] #["-c", batchScript marker, "worker"]
    got.get
  let rowsOf := fun (rs : Array FileResult) =>
    rs.toList.map fun r => (r.status.tag, r.marks.toList.map (·.type))
  let text := fun (s : String) => some s.toUTF8
  let t0 ← IO.monoMsNow
  let rs ← go whole 2 #[text "a", text "b", text "slow", text "c", text "crash", text "d", text "big",
    text "bad", text "e", none, some (ByteArray.mk #[0xff]), text "f"]
  let ms := (← IO.monoMsNow) - t0
  let rows := rowsOf rs
  expectEq "a batch settles each file as one process per file would"
    (rows.map fun r => (r.1.splitOn ":").head!)
    ["ok", "ok", "timeout", "ok", "killed", "ok", "output-too-large", "bad-output", "ok",
      "input-too-large", "ok", "ok"]
  expectEq "the files a batch settles are read by the batch, the rest alone" (rows.map (·.2))
    [["a"], ["b"], [], ["c"], [], ["d"], [], [], ["e"], [], ["alone"], ["f"]]
  expect "a file past its time costs that time once, not a retry" (ms < 12000) s!"{ms} ms"
  IO.sleep 500
  let left ← SandboxProbes.live marker
  SandboxProbes.reap marker
  expect "nothing of a batch that was stopped is left running" left.isEmpty (toString left)
  -- a limit that leaves a batch no room for one file runs every file alone
  let rs ← go whole 296 #[text "a", text "b"]
  expectEq "files whose time does not fit in a batch run alone" (rowsOf rs)
    [("ok", ["alone"]), ("ok", ["alone"])]

/-! ### A root caller -/

/-- `Worker.launch` of `true` through the launch fixture's `worker-launch`, behind
`unshare --user --map-root-user` when `mapped`, where the launch's effective user id is 0 on any
host, and behind no caller otherwise. -/
def rootLaunch (ctx : Context) (mapped : Bool) : IO SandboxProbes.Ran := do
  let toolchain ← match ← SandboxProbes.toolchainPrefix with
    | .ok t => pure t
    | .error e => return { code := 2, out := "", err := e }
  let fixture := ctx.root / "gate-test" / "fixtures" / "sandbox" / "Launch.lean"
  let v := #[(toolchain / "bin" / "lean").toString, "--run", fixture.toString, "worker-launch", "10",
    ← usrBin "true"]
  let (cmd, args) := if mapped then ("/usr/bin/unshare", #["--user", "--map-root-user", "--"] ++ v)
    else (v[0]!, v.extract 1 v.size)
  SandboxProbes.spawnRun cmd args #[("LEAN_PATH", ← IO.getEnv "LEAN_PATH")] 120000

/-- `worker root launch refused`: behind a root caller, `Worker.launch` starts nothing and says to
run it as a normal user, the launch fixture's exit 125. Without the refusal, `true` runs and exits
0. For a normal user, the same launch behind no caller must run `true` (the pin), so the fixture
does not exit 125 whoever calls it. -/
def rootCase (ctx : Context) : CheckM Unit := do
  let r ← rootLaunch ctx true
  expect "worker root launch refused" (r.holds (SandboxProbes.Launch.root r))
    s!"exit {r.code}: {r.err}"
  if (← SandboxProbes.effectiveUid) != some 0 then
    let r ← rootLaunch ctx false
    expect "pin: the worker root case's launch runs for a normal user" (r.holds (r.code == 0))
      s!"exit {r.code}: {r.err}"

/-! ### `mitos-gate extract` -/

def corpus (root : FilePath) : FilePath := root / "examples" / "acme" / "Models" / "GoMod" / "Corpus"

/-- `expected.tsv`: for each case, its lines less the case, in a sorted list. -/
def expectedByCase (text : String) : List (String × List String) :=
  let rows := (text.splitOn "\n").filterMap fun l =>
    if l.isEmpty || l.startsWith "#" then none
    else match l.splitOn "\t" with
      | case :: rest => some (case, "\t".intercalate rest)
      | [] => none
  let cases := (rows.map (·.1)).eraseDups
  cases.map fun c => (c, ((rows.filter (·.1 == c)).map (·.2)).mergeSort (· ≤ ·))

def rowOf (o : Observed) : String := "\t".intercalate (Corpus.seen o).cells

def copyTree (src dst : FilePath) : IO Unit :=
  Workspace.runOk "cp" #["-r", src.toString, dst.toString]

def runExtract (ctx : Context) (args : Array String) : IO IO.Process.Output :=
  Workspace.runGate ctx.root (#["extract"] ++ args) (cwd := ctx.root) (timeoutMs := some 1500000)

def acme (ctx : Context) : FilePath := ctx.root / "examples" / "acme"

def everyCase (ctx : Context) : CheckM Unit := do
  let dir := corpus ctx.root
  let pins ← IO.FS.readFile (dir / "pins.tsv")
  let names := (pins.splitOn "\n").filterMap fun l =>
    if l.isEmpty || l.startsWith "#" then none else (l.splitOn "\t").head?
  expectEq "the corpus has 8 go.mod cases" names.length 8
  let triage ← IO.FS.readFile (dir / "triage.tsv")
  expect "the corpus has no triage line"
    ((triage.splitOn "\n").all fun l => l.isEmpty || l.startsWith "#") "triage.tsv has a line"
  let want := expectedByCase (← IO.FS.readFile (dir / "expected.tsv"))
  let t0 ← IO.monoMsNow
  let files : Array String := names.toArray.map fun (n : String) => (dir / "cases" / (FilePath.mk n)).toString
  let out ← runExtract ctx
    (#["run", "--workspace", (acme ctx).toString, "--plugin", "GoMod"] ++ files)
  let ms := (← IO.monoMsNow) - t0
  expectEq "extract run on the 8 cases exits 0" out.exitCode 0
  unless out.exitCode == 0 do
    expect "extract run on the 8 cases prints its marks" false s!"{out.stdout}{out.stderr}"
    return
  let lines := (out.stdout.splitOn "\n").filter (!·.isEmpty)
  expectEq "extract run prints one line per file" lines.length names.length
  for (n, l) in names.zip lines do
    let bytes ← IO.FS.readBinFile (dir / "cases" / n)
    let parsed : Except String (String × Array Mark × String) := do
      let j ← Json.parse l
      let file ← j.getObjValAs? String "file"
      let status ← j.getObjValAs? String "status"
      let marks ← (← (← j.getObjVal? "marks").getArr?).mapM Mark.parse
      return (file, marks, status)
    match parsed with
    | .error e => expect s!"go.mod case {n}: the line parses" false e
    | .ok (file, marks, status) =>
      expectEq s!"go.mod case {n}: the file named is the one run" file (dir / "cases" / n).toString
      expectEq s!"go.mod case {n}: its status" status "ok"
      match readObservations bytes marks.toList with
      | .error e => expect s!"go.mod case {n}: every span reads" false e
      | .ok os =>
        let got := (os.map rowOf).mergeSort (· ≤ ·)
        let exp := (want.lookup n).getD []
        expect s!"go.mod case {n}: the gate's reading of the marks gives the model's observations"
          (got == exp && !exp.isEmpty)
          s!"{got.length} observations, expected.tsv has {exp.length}; first difference: {(got.zip exp).find? (fun (a, b) => a != b)}"
  expect "expected.tsv names no case the run did not read" (want.all fun (c, _) => names.contains c)
    (toString (want.map (·.1)))
  IO.eprintln s!"extract run: {names.length} files, build and run, {ms} ms"

/-- The digest that `extract digest` prints for `plugin`, or its whole output when it is not one
line `<digest> TAB <plugin>`. -/
def digestOf (ctx : Context) (ws : FilePath) (plugin : String) : IO String := do
  let r ← runExtract ctx #["digest", "--workspace", ws.toString, "--plugin", plugin]
  match r.stdout.splitOn "\t" with
  | [d, rest] => if r.exitCode == 0 && rest == plugin ++ "\n" then return d
  | _ => pure ()
  return s!"exit {r.exitCode}: {r.stdout}{r.stderr}"

def oneByte (ctx : Context) : CheckM Unit := do
  IO.FS.withTempDir fun tmp => do
    let ws := tmp / "acme"
    copyTree (acme ctx) ws
    let case := (corpus ctx.root / "cases" / "hard-block").toString
    let base := #["run", "--workspace", ws.toString, "--plugin", "GoMod"]
    let digest ← digestOf ctx ws "GoMod"
    expect "extract digest prints a SHA-256 for the plugin" (isDigest digest.toList) digest
    expectEq "the digest of a copy is the digest of the original" (← digestOf ctx (acme ctx) "GoMod")
      digest
    let go := runExtract ctx (base ++ #["--expect", digest, case])
    let before ← go
    expectEq "an untouched copy of the workspace runs with its digest" before.exitCode 0
    let list := tmp / "files"
    IO.FS.writeFile list (case ++ "\x00")
    let viaList ← runExtract ctx (base ++ #["--paths-from", list.toString])
    expectEq "extract run --paths-from prints what the same file as an argument prints"
      viaList.stdout before.stdout
    let plugin := ws / "Plugins" / "GoMod.lean"
    let source ← IO.FS.readFile plugin
    let corpusFile := ws / "Models" / "GoMod" / "Corpus" / "pins.tsv"
    let pins ← IO.FS.readFile corpusFile
    -- The digest covers the plugin, and every file of Models/, its corpus data too.
    for (what, file, text) in [("plugin", plugin, source), ("corpus", corpusFile, pins)] do
      IO.FS.writeFile file (text ++ " ")
      let changed ← digestOf ctx ws "GoMod"
      expect s!"a one-byte {what} edit gives another digest"
        (isDigest changed.toList && changed != digest) changed
      let r ← go
      expectEq s!"extract run --expect exits 2 after a one-byte {what} edit" r.exitCode 2
      expectContains s!"it names the plugin ({what})" r.stderr "GoMod"
      expectContains s!"it names both digests ({what})" r.stderr
        s!"its inputs have the digest {changed}, not {digest}"
      expect s!"it ran nothing ({what})" r.stdout.isEmpty r.stdout
      IO.FS.writeFile file text
    -- It covers the modules that the plugin reaches in Plugins/, and no others.
    let rows := ws / "Plugins" / "Shared" / "Go" / "Rows.lean"
    let unused := ws / "Plugins" / "GoMod" / "Unused.lean"
    for f in [rows, unused] do
      if let some dir := f.parent then IO.FS.createDirAll dir
      IO.FS.writeFile f "module\n"
    IO.FS.writeFile (ws / "Plugins" / "GoMod" / "Reads.lean")
      "module\n\npublic import Plugins.Shared.Go.Rows\n"
    expectEq "a module that the plugin does not import leaves its digest" (← digestOf ctx ws "GoMod") digest
    IO.FS.writeFile plugin (source.replace "module\n" "module\n\npublic import Plugins.GoMod.Reads\n")
    let whole ← digestOf ctx ws "GoMod"
    IO.FS.writeFile unused "module \n"
    expectEq "an edit of that module leaves the digest" (← digestOf ctx ws "GoMod") whole
    IO.FS.writeFile rows "module \n"
    let changed ← digestOf ctx ws "GoMod"
    expect "a one-byte edit of a module that the plugin reaches through another gives another digest"
      (isDigest whole.toList && isDigest changed.toList && changed != whole) s!"{whole}, {changed}"
    IO.FS.removeFile rows
    let missing ← digestOf ctx ws "GoMod"
    expectContains "gate 0 refuses a plugin with a missing module" missing
      "the plugin imports the module of Plugins/Shared/Go/Rows.lean"
    expectContains "gate 0 refuses a plugin with the name of the shared folder" (← digestOf ctx ws "Shared")
      "no plugin may be named Shared"
    IO.FS.writeFile plugin source
    let r ← runExtract ctx #["select", "--workspace", ws.toString, "--plugin", "GoMod",
      "--expect", String.ofList (List.replicate 64 '0'), "--", "go.mod"]
    expectEq "extract select --expect exits 2 for another digest" r.exitCode 2
    for (what, args) in [("a digest that is not one", base ++ #["--expect", "xyz", case]),
        ("no plugin", #["select", "--workspace", ws.toString, "--expect", digest, "--", "go.mod"])] do
      let r ← runExtract ctx args
      expectEq s!"extract exits 2 for --expect with {what}" r.exitCode 2
      expect s!"it prints nothing on standard output ({what})" r.stdout.isEmpty r.stdout
    IO.FS.writeFile plugin (source ++ "\n-- another accepted plugin\n")
    let r ← runExtract ctx (base ++ #[case])
    expectEq "without --expect an edited plugin that gates 0 and 1 pass runs" r.exitCode 0

def badInputs (ctx : Context) : CheckM Unit := do
  IO.FS.withTempDir fun tmp => do
    let ws := tmp / "acme"
    copyTree (acme ctx) ws
    let case := (corpus ctx.root / "cases" / "hard-block").toString
    let base := #["run", "--workspace", ws.toString, "--plugin", "GoMod"]
    let plugin := ws / "Plugins" / "GoMod.lean"
    let source ← IO.FS.readFile plugin
    IO.FS.writeFile (ws / "GoMod.lean") source
    let r ← runExtract ctx #["run", "--workspace", ws.toString, "--plugin", "../GoMod", case]
    expectEq "extract run exits 2 for a plugin name that is not an identifier" r.exitCode 2
    expectContains "it refuses the name itself, though Plugins/../GoMod.lean is a file"
      r.stderr "is not a plain identifier"
    IO.FS.removeFile (ws / "GoMod.lean")
    let r ← runExtract ctx base
    expectEq "extract run exits 2 with no file" r.exitCode 2
    let digest ← digestOf ctx ws "GoMod"
    expect "the clean plugin has a digest before the gate 1 refusal" (isDigest digest.toList) digest
    let marker := tmp / "built-code-ran"
    IO.FS.writeFile plugin (source ++ s!"\n#eval (IO.FS.writeFile \"{marker}\" \"x\" : IO Unit)\n")
    let evil ← digestOf ctx ws "GoMod"
    expect "extract digest reads a plugin that gate 1 refuses, and builds nothing"
      (isDigest evil.toList && evil != digest) evil
    for cmd in [base ++ #["--expect", evil, case],
        #["select", "--workspace", ws.toString, "--plugin", "GoMod", "--expect", evil, "--", "go.mod"]] do
      let r ← runExtract ctx cmd
      expectEq s!"a plugin gate 1 refuses is refused by {cmd[0]!}, even with its digest" r.exitCode 2
      expectContains s!"the refusal names gate 1 ({cmd[0]!})" r.stderr "gate 1"
    -- Each plugin of a call is checked on its own, so neither its neighbours nor their order matter.
    for plugins in [["GoMod", "ToyRequire"], ["ToyRequire", "GoMod"]] do
      let what := ", ".intercalate plugins
      let r ← runExtract ctx (#["select", "--workspace", ws.toString] ++
        plugins.toArray.flatMap (#["--plugin", ·]) ++ #["--", "go.mod", "deps.toy"])
      expectEq s!"extract select of {what} exits 2 when gate 1 refuses GoMod" r.exitCode 2
      expectContains s!"the refusal names the plugin and gate 1 ({what})" r.stderr
        "GoMod: gate 1 refused it"
      expect s!"it prints nothing of the plugin that passed ({what})" r.stdout.isEmpty r.stdout
    expect "its build-time code did not run" (!(← marker.pathExists)) "the marker file exists"
    IO.FS.writeFile plugin source
    for secs in ["0", "301", "x"] do
      let t0 ← IO.monoMsNow
      let r ← runExtract ctx #["run", "--workspace", ws.toString, "--plugin", "GoMod", "--seconds", secs, case]
      expectEq s!"extract run exits 2 for --seconds {secs}" r.exitCode 2
      expect s!"it refuses --seconds {secs} before it builds" ((← IO.monoMsNow) - t0 < 5000) "it took 5 s"
    let missing := tmp / "missing"
    let t0 ← IO.monoMsNow
    let r ← runExtract ctx #["run", "--workspace", ws.toString, "--plugin", "GoMod", case, missing.toString]
    expectEq "extract run exits 2 when a file after a good one cannot be read" r.exitCode 2
    expect "it prints no line and says which file" (r.stdout.isEmpty && !lacks r.stderr missing.toString)
      s!"{r.stdout}{r.stderr}"
    expect "it refuses before it builds" ((← IO.monoMsNow) - t0 < 5000) "it took 5 s"
    let notUtf8 := tmp / "not-utf8"
    IO.FS.writeBinFile notUtf8 (ByteArray.mk #[0x67, 0xff, 0x6f])
    let big := tmp / "big"
    IO.FS.withFile big .write fun h => do
      let chunk := ByteArray.mk (Array.replicate (1024 * 1024) 0x61)
      for _ in [0:64] do h.write chunk
      h.write (ByteArray.mk #[0x0a])
    let r ← runExtract ctx
      #["run", "--workspace", ws.toString, "--plugin", "GoMod", notUtf8.toString, big.toString, case]
    expectEq "extract run exits 1 when one file does not end ok" r.exitCode 1
    let lines := (r.stdout.splitOn "\n").filter (!·.isEmpty)
    expectEq "it still prints a line for each file" lines.length 3
    expect "the file that is not UTF-8 has status exit 3 and no marks"
      (lines.head?.any fun l => (l.splitOn "\"status\":\"exit 3\"").length > 1 &&
        (l.splitOn "\"marks\":[]").length > 1) (toString lines.head?)
    expect "a file one byte past the input cap is input-too-large"
      (lines[1]?.any fun l => (l.splitOn "\"status\":\"input-too-large\"").length > 1) (toString lines[1]?)
    expect "the file after it is still run" (lines.getLast?.any fun l => (l.splitOn "\"status\":\"ok\"").length > 1)
      (toString lines.getLast?)

def severalPlugins (ctx : Context) : CheckM Unit := do
  IO.FS.withTempDir fun tmp => do
    let ws := tmp / "acme"
    copyTree (acme ctx) ws
    let r ← runExtract ctx #["select", "--workspace", ws.toString, "--", "go.mod", "deps.toy"]
    expectEq "extract select with no --plugin exits 0" r.exitCode 0
    expectEq "it asks every plugin of Plugins/" r.stdout "go.mod\tGoMod\tsource\ndeps.toy\tToyRequire\tsource\n"
    -- An empty path and one with a line break reach each plugin as they reach one.
    let several := #["select", "--workspace", ws.toString, "--plugin", "ToyRequire", "--plugin", "GoMod"]
    let answer := "deps.toy\tToyRequire\tsource\ngo.mod\tGoMod\tsource\na\nb/go.mod\tGoMod\tsource\n"
    let r ← runExtract ctx (several ++ #["--keep", "--", "go.mod", "", "deps.toy", "a\nb/go.mod"])
    expectEq "several --plugin are answered in the order of the call" r.stdout answer
    let kept := ((r.stderr.splitOn "(judging directory kept: ").drop 1).map fun l => (l.splitOn ")").headD ""
    expectEq "--keep names the directory of each plugin on standard error" kept.length 2
    for d in kept do if ← (FilePath.mk d / "WorkerMain.lean").pathExists then IO.FS.removeDirAll d
    let paths := tmp / "several"
    IO.FS.writeFile paths "go.mod\x00deps.toy\x00a\nb/go.mod\x00"
    let r ← runExtract ctx (several ++ #["--paths-from", paths.toString])
    expectEq "they answer the same for the same paths in a list" r.stdout answer
    IO.FS.writeFile (ws / "Plugins" / "not a plugin.lean") ""
    let r ← runExtract ctx #["select", "--workspace", ws.toString, "--", "go.mod"]
    expectEq "extract select with no --plugin exits 2 beside an invalid plugin name" r.exitCode 2
    expectContains "it names the stray file" r.stderr "Plugins/not a plugin.lean"

def selecting (ctx : Context) : CheckM Unit := do
  let paths := #["go.mod", "tools/cmd/go.mod", "notgo.mod", "deps.toy", "README.md", "go.mod.orig"]
  let r ← runExtract ctx
    (#["select", "--workspace", (acme ctx).toString, "--"] ++ paths)
  expectEq "extract select exits 0" r.exitCode 0
  expectEq "extract select names each plugin with an interest in a path, and the class"
    ((r.stdout.splitOn "\n").filter (!·.isEmpty))
    ["go.mod\tGoMod\tsource", "tools/cmd/go.mod\tGoMod\tsource", "deps.toy\tToyRequire\tsource"]
  let r ← runExtract ctx
    (#["select", "--workspace", (acme ctx).toString, "--plugin", "GoMod", "--"] ++ paths)
  expectEq "extract select --plugin asks only that plugin"
    ((r.stdout.splitOn "\n").filter (!·.isEmpty)) ["go.mod\tGoMod\tsource", "tools/cmd/go.mod\tGoMod\tsource"]
  let r ← runExtract ctx #["select", "--workspace", (acme ctx).toString, "--plugin", "GoImport", "--",
    "a.go", "a_test.go", "examples/a.go", "vendor/a.go", "testdata/a_test.go", "_x/a.go", "a.txt"]
  expectEq "extract select prints the role a model reads a path in, or the reason it is excluded"
    ((r.stdout.splitOn "\n").filter (!·.isEmpty))
    ["a.go\tGoImport\tsource", "a_test.go\tGoImport\ttest", "examples/a.go\tGoImport\texample",
     "vendor/a.go\tGoImport\tvendored", "testdata/a_test.go\tGoImport\ttestdata",
     "_x/a.go\tGoImport\tignored"]
  IO.FS.withTempDir fun tmp => do
    let list := tmp / "paths"
    let viaList := #["select", "--workspace", (acme ctx).toString, "--plugin", "GoMod",
      "--paths-from", list.toString]
    IO.FS.writeFile list (String.join ((paths.toList ++ ["a b/go.mod"]).map (· ++ "\x00")))
    let r ← runExtract ctx viaList
    expectEq "extract select --paths-from exits 0" r.exitCode 0
    expectEq "extract select --paths-from answers as the same paths given as arguments, a space kept"
      ((r.stdout.splitOn "\n").filter (!·.isEmpty))
      ["go.mod\tGoMod\tsource", "tools/cmd/go.mod\tGoMod\tsource", "a b/go.mod\tGoMod\tsource"]
    IO.FS.writeFile list "go.mod\x00tools/cmd/go.mod"
    let r ← runExtract ctx viaList
    expectEq "extract select exits 2 for a list whose last path has no NUL" r.exitCode 2
    expectContains "it names the list" r.stderr "--paths-from"
    expectContains "it diagnoses the incomplete final entry" r.stderr "the list does not end in a NUL"
    IO.FS.writeFile list "go.mod\x00\x00"
    let r ← runExtract ctx viaList
    expectEq "extract select exits 2 for a list with an empty path" r.exitCode 2
    expectContains "it diagnoses the empty path" r.stderr "a path is empty"
    IO.FS.writeFile list "go.mod\x00"
    let r ← runExtract ctx (viaList ++ #["--", "go.mod"])
    expectEq "extract select exits 2 for paths given both as arguments and in a list" r.exitCode 2
    IO.FS.writeBinFile list (ByteArray.mk #[0x67, 0xff, 0x00])
    let r ← runExtract ctx viaList
    expectEq "extract select exits 2 for a list that is not UTF-8" r.exitCode 2
    expectContains "it diagnoses the malformed bytes" r.stderr "is not UTF-8"
    IO.FS.writeFile list ""
    let ps ← pathsOf { pathsFrom := some list.toString }
    expectEq "the empty file is a valid list of zero paths" ps.toOption (some [])
    let r ← runExtract ctx viaList
    expectEq "select still requires at least one path" r.exitCode 2
    expectContains "it diagnoses an empty request" r.stderr "select needs at least one path"
    -- Invalid UTF-8 distinguishes passing the size check from passing the parser.
    IO.FS.withFile list .write fun h => do
      let chunk := ByteArray.mk (Array.replicate (1024 * 1024) 0xff)
      for _ in [0:64] do h.write chunk
    let r ← runExtract ctx viaList
    expectEq "an invalid list at 64 MiB exits 2" r.exitCode 2
    expectContains "exactly 64 MiB reaches UTF-8 validation" r.stderr "is not UTF-8"
    IO.FS.withFile list .append fun h => h.write (ByteArray.mk #[0])
    let r ← runExtract ctx viaList
    expectEq "a list one byte past 64 MiB exits 2" r.exitCode 2
    expectContains "the cap applies before UTF-8 validation" r.stderr "67108865 bytes, more than 67108864"

/-- `extract types` prints what each model declares: the reviewed lines, written here by hand, one
per type, for every plugin in `Plugins/`. -/
def declaring (part : Fin 2) (ctx : Context) : CheckM Unit := do
  let shape := fun (kind key : String) (fields : List String) =>
    let names := ",".intercalate (fields.map fun f => s!"\"{f}\"")
    s!"\{\"fields\":[{names}],\"key\":\{\"kind\":\"{kind}\",\"parts\":[\{\"field\":\"{key}\"}]}}"
  let lineOf := fun (gap : Bool) (name scope site : String) (shapes : List String) =>
    s!"\{\"gap\":{gap},\"name\":\"{name}\",\"scope\":\"{scope}\",\"shapes\":[" ++
      ",".intercalate shapes ++ s!"],\"site\":\"{site}\"}\n"
  let line := lineOf false
  let reviewed : List (String × String) :=
    [ ("DeployBinding", line "deploy.workload" "runtime" "program"
          ["{\"fields\":[\"environment\",\"workload\",\"program\"]}"] ++
        line "deploy.binding" "runtime" "key"
          ["{\"fields\":[\"environment\",\"workload\",\"key\",\"service\"]}"] ++
        lineOf true "deploy.binding-gap" "runtime" "at"
          ["{\"fields\":[\"environment\",\"workload\",\"key\",\"at\"]}",
            "{\"fields\":[\"environment\",\"workload\",\"at\"]}", "{\"fields\":[\"at\"]}"]),
      ("GhaUses", line "gha.uses" "build" "value" [shape "gha-uses" "value" ["value"]]),
      ("GoEnv", line "go.env-read" "runtime" "key" [shape "env" "key" ["key"]]),
      ("GoGrpcClient", line "grpc.client-call" "runtime" "method"
          ["{\"fields\":[\"client\",\"package\",\"constructor\",\"receiver\",\"method\"]}",
            "{\"fields\":[\"package\",\"constructor\",\"method\"]}"] ++
        lineOf true "grpc.client-gap" "runtime" "constructor" ["{\"fields\":[\"constructor\"]}"] ++
        line "grpc.raw-call" "runtime" "call"
          ["{\"fields\":[\"receiver\",\"call\"]}", "{\"fields\":[\"call\"]}"]),
      ("GoGrpcConn", line "grpc.connection" "runtime" "use"
          ["{\"fields\":[\"dial\",\"conn\",\"key\",\"constructor\",\"use\"]}",
            "{\"fields\":[\"dial\",\"conn\",\"key\",\"use\"]}"] ++
        lineOf true "grpc.connection-gap" "runtime" "use"
          ["{\"fields\":[\"constructor\",\"use\"]}", "{\"fields\":[\"use\"]}"] ++
        line "go.main" "runtime" "package" ["{\"fields\":[\"package\"]}"]),
      ("GoGrpcServer", line "grpc.registration" "runtime" "register"
          ["{\"fields\":[\"package\",\"register\"]}", "{\"fields\":[\"register\"]}"] ++
        lineOf true "grpc.registration-gap" "runtime" "register" ["{\"fields\":[\"register\"]}"] ++
        line "grpc.handler" "runtime" "register"
          ["{\"fields\":[\"register\",\"type\"]}", "{\"fields\":[\"register\",\"package\",\"type\"]}"] ++
        lineOf true "grpc.handler-gap" "runtime" "register" ["{\"fields\":[\"register\"]}"] ++
        line "go.method" "runtime" "method" ["{\"fields\":[\"package\",\"type\",\"method\"]}"]),
      ("GoGrpcStub", line "grpc.stub-method" "runtime" "method"
          [shape "grpc-method" "operation" ["package", "constructor", "client", "method", "operation"],
            shape "grpc-method" "operation"
              ["package", "constructor", "client", "method", "constant", "operation"]] ++
        lineOf true "grpc.stub-gap" "runtime" "method"
          ["{\"fields\":[\"package\",\"constructor\",\"client\",\"method\"]}"] ++
        line "grpc.stub-service" "runtime" "register"
          ["{\"fields\":[\"package\",\"register\",\"descriptor\",\"service\"]}"]),
      ("GoImport", line "go.import" "runtime" "package"
        [shape "go-package" "package" ["package"], shape "go-package" "package" ["alias", "package"]]),
      ("GoMod", line "go.module" "runtime" "module" [shape "go-module" "module" ["module"]] ++
        line "go.requirement" "runtime" "module" [shape "go-module" "module" ["module", "version"]] ++
        line "go.replace" "runtime" "module" ["{\"fields\":[\"module\",\"target\"]}"]),
      ("LeanImport", line "lean.import" "build" "import"
          (([["import", "name"], ["public", "import", "name"], ["meta", "import", "name"],
            ["public", "meta", "import", "name"], ["import", "all", "name"],
            ["meta", "import", "all", "name"]] : List (List String)).map (shape "lean-module" "name")) ++
        line "lean.header" "build" "end" ["{\"fields\":[\"end\"]}", "{\"fields\":[\"end\",\"module\"]}",
          "{\"fields\":[\"end\",\"prelude\"]}", "{\"fields\":[\"end\",\"module\",\"prelude\"]}"] ++
        lineOf true "lean.header-invalid" "build" "at" ["{\"fields\":[\"at\"]}"] ++
        lineOf true "lean.header-unsupported" "build" "at" ["{\"fields\":[\"at\"]}"]),
      ("ProtoRpc", line "proto.rpc" "runtime" "method"
          ["{\"fields\":[\"package\",\"service\",\"method\"],\"key\":{\"kind\":\"grpc-method\",\"parts\":[" ++
              "{\"lit\":\"/\"},{\"field\":\"package\"},{\"lit\":\".\"},{\"field\":\"service\"}," ++
              "{\"lit\":\"/\"},{\"field\":\"method\"}]}}",
            "{\"fields\":[\"service\",\"method\"],\"key\":{\"kind\":\"grpc-method\",\"parts\":[" ++
              "{\"lit\":\"/\"},{\"field\":\"service\"},{\"lit\":\"/\"},{\"field\":\"method\"}]}}"] ++
        lineOf true "proto.rpc-gap" "runtime" "method" ["{\"fields\":[\"method\"]}"]),
      ("ToyRequire", line "toy.requirement" "runtime" "name" [shape "toy" "name" ["name"]]) ]
  let ask := fun (args : Array String) =>
    runExtract ctx (#["types", "--workspace", (acme ctx).toString] ++ args)
  -- Both suites use this same table. IndexMod.byMod_join_perm covers each row once.
  for (plugin, want) in IndexMod.byMod reviewed 2 part.val do
    let r ← ask #["--plugin", plugin]
    expectEq s!"extract types {plugin} exits 0" r.exitCode 0
    expectEq s!"extract types {plugin} prints what its model declares" r.stdout want
  if part != 0 then return
  expectEq "every plugin has a reviewed declaration"
    (← workspacePlugins (acme ctx)).toOption (some (reviewed.map (·.1)))
  for (what, args, why) in ([
      ("with no plugin", #[], "types takes one --plugin"),
      ("with two plugins", #["--plugin", "GoMod", "--plugin", "GoEnv"], "types takes one --plugin"),
      ("with a path", #["--plugin", "GoMod", "--", "go.mod"], "types takes no paths")]
      : List (String × Array String × String)) do
    let r ← ask args
    expectEq s!"extract types {what} exits 2" r.exitCode 2
    expectContains s!"extract types {what} says why" r.stderr why
    expect s!"extract types {what} prints nothing" r.stdout.isEmpty r.stdout

/-- The entries of a worker cache: its directories, less any `.new-` one a store left. -/
def cacheEntries (cache : FilePath) : IO (Array FilePath) := do
  unless ← cache.pathExists do return #[]
  return (← cache.readDir).filterMap fun e =>
    if e.fileName.startsWith "." then none else some e.path

/-- Extract owns the gate side of the reviewed examples. Graph feeds the same files
to the runner. No gate encoder or runner parser computes the expected replies. -/
def contracts (ctx : Context) (ws cache list : FilePath) : CheckM Unit := do
  let dir := ctx.root / "tests" / "contracts"
  let f ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "extract.json")))
  let good ← IO.ofExcept (f.getObjValAs? (List String) "accept")
  let bad ← IO.ofExcept (f.getObjValAs? (List String) "reject")
  expectEq "the naming rule takes exactly the accepted names"
    ((bad ++ good).filter fun p => (AcceptAll.stem ".lean" (p ++ ".lean")).isSome) good
  let mark ← IO.ofExcept (f.getObjVal? "badMark")
  expect "the gate refuses a negative mark offset" (!(Mark.parse mark).isOk) mark.compress
  let wire ← IO.ofExcept (f.getObjValAs? String "wire")
  let asked ← IO.ofExcept (f.getObjValAs? (List String) "asked")
  let selected ← IO.ofExcept (f.getObjValAs? String "selected")
  IO.FS.writeFile list wire
  let decoded ← pathsOf { pathsFrom := some list.toString }
  expectEq "the gate decodes the reviewed list in order" decoded.toOption (some asked)
  let flags := #["--workspace", ws.toString, "--plugin", "GoMod", "--cache", cache.toString]
  let sel ← runExtract ctx (#["select"] ++ flags ++ #["--paths-from", list.toString])
  expectEq "the shared list is selectable" sel.exitCode 0
  expectEq "select prints the reviewed lines" sel.stdout selected
  let r ← runExtract ctx (#["run"] ++ flags ++
    #["--", "tests/contracts/web/go.mod", "tests/contracts/sdk/go.mod"])
  expectEq "both shared modules run" r.exitCode 0
  expectEq "run prints the reviewed marks in file order" r.stdout (← IO.FS.readFile (dir / "run.jsonl"))

/-- `--cache`: the first call builds the worker and keeps it; the next `run` and a `select` run the
kept one with no build and print what a call with no cache prints; an entry whose inputs differ
from the call's is not used and is left as it is; and an edited plugin misses the kept worker, and
is refused before the cache is read when `--expect` names the old digest. -/
def caching (ctx : Context) : CheckM Unit := do
  IO.FS.withTempDir fun tmp => do
    let ws := tmp / "acme"
    copyTree (acme ctx) ws
    let cache := tmp / "cache"
    let case := (corpus ctx.root / "cases" / "hard-block").toString
    let runArgs := #["run", "--workspace", ws.toString, "--plugin", "GoMod", case]
    let plain ← runExtract ctx runArgs
    expectEq "extract run with no cache exits 0" plain.exitCode 0
    let go := runExtract ctx (runArgs ++ #["--cache", cache.toString])
    let cold ← go
    expectEq "extract run --cache exits 0 with an empty cache" cold.exitCode 0
    expectContains "with an empty cache it builds the worker" cold.stderr "the worker built"
    expectEq "it prints what a call with no cache prints" cold.stdout plain.stdout
    let entries ← cacheEntries cache
    expectEq "it keeps one entry" entries.size 1
    let warm ← go
    expectEq "the next call exits 0" warm.exitCode 0
    expectContains "the next call runs the kept worker" warm.stderr "the worker from the cache"
    expect "and builds none" (lacks warm.stderr "the worker built") warm.stderr
    expectEq "and prints the same" warm.stdout plain.stdout
    let sel ← runExtract ctx #["select", "--workspace", ws.toString, "--plugin", "GoMod", "--cache",
      cache.toString, "--", "go.mod", "README.md", "tools/go.mod"]
    expectEq "extract select with the cache exits 0" sel.exitCode 0
    expectContains "select runs the worker that run kept" sel.stderr "the worker from the cache"
    expectEq "and answers as the model reads" sel.stdout "go.mod\tGoMod\tsource\ntools/go.mod\tGoMod\tsource\n"
    let declared ← runExtract ctx #["types", "--workspace", ws.toString, "--plugin", "GoMod",
      "--cache", cache.toString]
    expectEq "extract types with the cache exits 0" declared.exitCode 0
    expectContains "types runs the worker that run kept" declared.stderr "the worker from the cache"
    expectEq "and prints the three types GoMod declares" ((declared.stdout.splitOn "\n").length) 4
    let list := tmp / "paths"
    let byFile (cmd : String) := runExtract ctx #[cmd, "--workspace", ws.toString, "--plugin",
      "GoMod", "--cache", cache.toString, "--paths-from", list.toString]
    IO.FS.writeFile list "é a\nb/go.mod\x00go.mod\x00é a\nb/go.mod\x00"
    let r ← byFile "select"
    expectEq "select reads spaces, newlines and UTF-8" r.exitCode 0
    expectEq "select keeps order and duplicates" r.stdout
      "é a\nb/go.mod\tGoMod\tsource\ngo.mod\tGoMod\tsource\né a\nb/go.mod\tGoMod\tsource\n"
    IO.FS.writeFile list (case ++ "\x00" ++ case ++ "\x00")
    let r ← byFile "run"
    expectEq "run accepts two identical paths" r.exitCode 0
    expectEq "run returns a result for each occurrence" r.stdout (plain.stdout ++ plain.stdout)
    contracts ctx ws cache list
    expectEq "no call added an entry" (← cacheEntries cache).size 1
    let some entry := entries[0]? | expect "the cache has an entry" false
    let stored := entry / "inputs.json"
    let text ← IO.FS.readFile stored
    let other := text.replace cacheFormat "mitos-worker-cache 0"
    expect "the inputs edit changes the entry" (other != text) "no format in inputs.json"
    IO.FS.writeFile stored other
    let r ← go
    expectEq "a call whose entry holds other inputs exits 0" r.exitCode 0
    expectContains "it does not use that entry's worker: it builds" r.stderr "the worker built"
    expectEq "and prints what a call with no cache prints" r.stdout plain.stdout
    expectEq "the entry is left as it is" (← IO.FS.readFile stored) other
    IO.FS.writeFile stored text
    let digest ← digestOf ctx ws "GoMod"
    let plugin := ws / "Plugins" / "GoMod.lean"
    IO.FS.writeFile plugin ((← IO.FS.readFile plugin) ++ " ")
    let expecting := #["--cache", cache.toString, "--expect", digest]
    let r ← runExtract ctx (runArgs ++ expecting)
    expectEq "with a kept worker, extract run --expect still exits 2 after a one-byte plugin edit"
      r.exitCode 2
    let e ← runExtract ctx (#["types", "--workspace", ws.toString, "--plugin", "GoMod"] ++ expecting)
    expect "and extract types --expect prints no declaration for it" (e.exitCode == 2 && e.stdout.isEmpty)
      s!"exit {e.exitCode}: {e.stdout}"
    expectContains "it names the old digest" e.stderr digest
    expect "it ran nothing" r.stdout.isEmpty r.stdout
    let r ← go
    expectEq "without --expect the edited plugin runs" r.exitCode 0
    expectContains "the kept worker is not used for the edited plugin" r.stderr "the worker built"
    expectEq "and its worker is a second entry" (← cacheEntries cache).size 2

/-- Execute the exact encoder embedded in WorkerMain. Compare with the gate's
library printer even for rejected fields, so no escape can change line framing
or turn a control character into an accepted identity. -/
def encoderProbe : String := Worker.encoder ++ r#"
open MitosGate.Worker MitosGateTest.Suite.Extract in
#eval show IO Unit from do
  let controls := (List.range 32 ++ List.range' 127 33).map (fun n => String.singleton (Char.ofNat n))
  let odd := "" :: controls
  let marks := generatedMarks ++ (Mark.mk "t" []) :: odd.flatMap fun s =>
    [⟨s, [⟨"x", 0, 1⟩]⟩, ⟨"t", [⟨"x", 0, 1⟩, ⟨"left" ++ s, 0, 1⟩]⟩]
  for m in marks do
    let line := markLine ⟨m.type, m.fields.map fun f => ⟨f.name, ⟨f.start, f.len⟩, "never emitted"⟩⟩
    unless line == m.toJson.compress do
      throw (IO.userError s!"expected {m.toJson.compress}, got {repr line}")
    unless (parseMarks (line ++ "\n").toUTF8).isOk == m.textOk do
      throw (IO.userError s!"wrong verdict for {repr line}")
  let types := generatedTypes (oddTexts ++ odd)
  for t in types do
    let scope : Mitos.Scope := match t.scope with
      | .runtime => .runtime | .dev => .dev | .test => .test | .build => .build
    let shapes : List Mitos.Shape := t.shapes.map fun s => ⟨s.fields, s.key.map fun k =>
      ⟨k.kind, k.parts.map fun | .lit s => .lit s | .field n => .field n⟩⟩
    let line := typeLine ⟨t.name, scope, t.site, shapes, t.gap⟩
    unless line == t.toJson.compress do
      throw (IO.userError s!"expected {t.toJson.compress}, got {repr line}")
    unless (parseTypes (line ++ "\n").toUTF8).isOk == t.textOk do
      throw (IO.userError s!"wrong verdict for {repr line}")
  IO.println s!"encoder: {marks.length} marks and {types.length} types agree"
"#

/-! ### `readSlice` and core's `Span.text` -/

/-- A probe that imports core and the gate, which no module of `gate-test/` may import together, and
compares `Worker.readSlice` with core's `Span.text` on every span, past the end too, of every string
of at most 4 characters over an alphabet with a character of each UTF-8 length. -/
def bridgeProbe : String := "import Mitos.Core
import MitosGate.Worker
import MitosGateTest.Suite.Extract

def alphabet : List Char := ['a', '\\n', 'é', '€', '𝄞']

def strings : Nat → List (List Char)
  | 0 => [[]]
  | n + 1 => [] :: (strings n).flatMap fun cs => alphabet.map (· :: cs)

#eval show IO Unit from do
  let mut n := 0
  for cs in (strings 4).eraseDups do
    let bytes := (String.ofList cs).toUTF8
    for start in List.range (bytes.size + 2) do
      for len in List.range (bytes.size + 2) do
        let core := (Mitos.Span.text ⟨start, len⟩ cs).map String.ofList
        let gate := MitosGate.Worker.readSlice bytes start len
        unless core == gate do
          throw (IO.userError s!\"bridge: {repr cs} at {start}+{len}: core {repr core}, gate {repr gate}\")
        n := n + 1
  IO.println s!\"bridge: {n} spans agree\"
"

/-- The bridge of #1071: `readSlice` agrees with `Span.text` on the probe's inputs. -/
def bridge : CheckM Unit := do
  let leanPath := (← IO.getEnv "LEAN_PATH").getD ""
  IO.FS.withTempDir fun tmp => do
    let file := tmp / "ReadSliceBridge.lean"
    IO.FS.writeFile file (bridgeProbe ++ encoderProbe)
    let r ← Workspace.runProc "lean" #[file.toString] (some tmp) #[("LEAN_PATH", some leanPath)]
      (some 600000)
    expect "readSlice agrees with core's Span.text on every span of the generated strings"
      (r.exitCode == 0 && (r.stdout.splitOn " spans agree").length > 1) s!"exit {r.exitCode}: {r.stdout}{r.stderr}"
    expect "worker encoder agrees with the gate printer and parser"
      (r.exitCode == 0 && r.stdout.contains " types agree") s!"exit {r.exitCode}: {r.stdout}{r.stderr}"
    IO.eprintln (trim r.stdout)

/-- Each suite checks its own runner before it tries to launch a worker. -/
def onHost (checks : Context → CheckM Unit) (ctx : Context) : CheckM Unit := do
  match ← SandboxProbes.Host.check (refuser := "Worker.launch") with
  | .error e => expect "the host can run a worker" false e
  | .ok _ => checks ctx

def run (ctx : Context) : CheckM Unit := do
  grammar
  typeGrammar
  numberGuard
  digestMessage
  readTable
  bridge
  rootCase ctx
  onHost (fun ctx => do
    launchChecks s!"{(← IO.monoNanosNow) % 1000000000}"
    batchChecks s!"{(← IO.monoNanosNow) % 1000000000}"
    everyCase ctx) ctx

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.Extract
