module

public import CliTest.Kit
public import Cli.Trial

public section

/-! A made-up project that shows a wrong answer: no private name gets through, wherever it is. The ten cases of `testdata/trial` are wrong
answers that `mitos` once gave. Each is one file, as a person would paste it, so no tool takes its files for a part of this repository. -/

namespace CliTest.Suite
open System (FilePath)
open Cli.Trial (Case Did Expect entries refused publicWords)

/-- Write the files of a pasted case below `dir`. Each begins with a line `== <path>`. -/
private def unpack (dir : FilePath) (text : String) : IO Unit := do
  for part in (("\n" ++ text).splitOn "\n== ").drop 1 do
    let path :: body := part.splitOn "\n" | continue
    if let some d := (dir / path).parent then IO.FS.createDirAll d
    let body := "\n".intercalate body
    IO.FS.writeFile (dir / path) (if body.endsWith "\n" then body else body ++ "\n")

/-- The ten cases, each in a folder of its own. -/
private def trialCases (c : Context) (at_ : String) : IO (List (String × FilePath)) := do
  let files := (← (c.cli / "CliTest" / "testdata" / "trial").readDir).toList.mergeSort fun a b => a.fileName ≤ b.fileName
  files.mapM fun f => do
    let name : String := (f.fileName.dropSuffix ".txt").copy
    let dir := c.tmp / at_ / name
    unpack dir (← IO.FS.readFile f.path)
    return (name, dir)

private def found (dir : FilePath) : IO (List String) := return refused publicWords (← entries dir)

/-- A case with one more file is refused for this one reason. -/
private def refusedFor (c : Context) (name path text why : String) : CheckM Unit := group name do
  let dir := c.tmp / "planted" / name
  unpack dir "== a.go\npackage main\n== case\nask: mitos uses f\n"
  expectEq "accepted before" (← found dir) []
  if let some d := (dir / path).parent then IO.FS.createDirAll d
  IO.FS.writeFile (dir / path) text
  expectEq "the reason" (← found dir) [why]

private def words (c : Context) : CheckM Unit := do
  let cases ← trialCases c "words"
  expectEq "ten cases" cases.length 10
  for (name, dir) in cases do expectEq s!"{name} is accepted" (← found dir) []
  refusedFor c "in the code" "b.go" "package main\n\nfunc chargeCard() {}\n" "b.go:3 has the word chargeCard"
  refusedFor c "at the start and the end" "b.go" "acmePay" "b.go:1 has the word acmePay"
  refusedFor c "in a file name" "b/acmePay.go" "package b\n" "the name \"b/acmePay.go\":1 has the word acmePay"
  refusedFor c "in a folder name" "acmePay/b.go" "package b\n" "the name \"acmePay/b.go\":1 has the word acmePay"
  refusedFor c "in a hidden file" ".github/b" "acmePay\n" ".github/b:1 has the word acmePay"
  refusedFor c "in a string" "b.go" "package main\nvar x = \"a.acmePay/b\"\n" "b.go:2 has the word acmePay"
  refusedFor c "after an escape" "b.go" "var x = \"a\\nacme\"\n" "b.go:1 has the word nacme"
  refusedFor c "in a comment" "b.go" "package main // for acmePay\n" "b.go:1 has the word acmePay"
  refusedFor c "in the file case" "case" "ask: mitos uses f\nsays: acmePay\n" "case:2 has the word acmePay"
  refusedFor c "next to a public word" "b.go" "var x_acme int\n" "b.go:1 has the word x_acme"
  refusedFor c "a public word in other letters" "b.go" "var RETURN int\n" "b.go:1 has the word RETURN"
  refusedFor c "a long number" "b.go" "var x = 4711\n" "b.go:1 has the word 4711"
  refusedFor c "not ASCII" "b.go" "var x = \"é\"\n" "b.go has a letter that is not plain ASCII"
  refusedFor c "a control letter" "b.go" "var x = \"\x1b\"\n" "b.go has a letter that is not plain ASCII"
  refusedFor c "a name that is not ASCII" "é.go" "var x int\n" "the name \"é.go\" has a letter that is not plain ASCII"
  refusedFor c "a long file" "b.go" (String.join (List.replicate 120 "x\n")) "it is larger than 12 files, 120 lines or 160 letters in a line"
  refusedFor c "a long line" "b.go" (String.join (List.replicate 90 "x ")) "it is larger than 12 files, 120 lines or 160 letters in a line"
  refusedFor c "a very large file" "b.go" (String.join (List.replicate 30000 "x ")) "b.go is too large"
  let dir := c.tmp / "odd"
  let odd (name why : String) (make : IO Unit) : CheckM Unit := do
    unpack dir "== a.go\npackage main\n"
    make
    expectEq name (← found dir) [why]
    IO.FS.removeDirAll dir
  odd "bytes that are no text" "b.go is not plain ASCII" (IO.FS.writeBinFile (dir / "b.go") ⟨#[0xff, 0xfe]⟩)
  odd "a link" "b.go is a link" (discard <| must dir "ln" #["-s", "a.go", "b.go"])
  odd "a link to a folder" "b is a link" (discard <| must dir "ln" #["-s", "/", "b"])
  odd "a pipe" "b is no plain file" (discard <| must dir "mkfifo" #["b"])
  odd "an empty folder" "b is an empty folder" (IO.FS.createDir (dir / "b"))
  odd "many files" "it is larger than 12 files, 120 lines or 160 letters in a line" do
    for i in [0:20] do IO.FS.writeFile (dir / s!"b{i % 10}{if i < 10 then "" else ".go"}") "x"

/-- For each case what `mitos` said when it was wrong, what it says when it is right, and what the last command did. The bugs get repaired, so the
suite does not ask `mitos` itself. The right answers are written by hand. -/
private def canned : List (String × String × String × Did) := [
  ("D3", "COMPLETE for direct uses, given lean.\nNothing uses f.g (A.lean:2) directly.\n",
    "COMPLETE for direct uses, given lean.\n1 use f.g (A.lean:2) directly:\n  A.lean\n    1 f   def f (n : Nat) : Nat := g n\n", ⟨1, "error: build failed\n"⟩),
  ("D6", "COMPLETE for direct uses in b.go, given Go's type checker.\n1 use a.f directly in b.go:\n  a.go\n    3 main   func main() { f() }\n",
    "COMPLETE for direct uses in b.go, given Go's type checker.\nNothing uses a.f directly in b.go.\n", ⟨1, "b.go:1\n"⟩),
  ("G3", "COMPLETE, given Go's type checker.\noperation a.S/F reaches nothing.\n", "OPEN: a.main registers a service that is not known.\n", ⟨1, "panic: 1\nmain.T.F(...)\n"⟩),
  ("K1", "[passed] lake lint  (0 s)\nPASSED on exactly these files: 1 of 1.\n", "[FAILED] lake build  (exit 1, 0 s)\n", ⟨1, "error: build failed\n"⟩),
  ("K10", "COMPLETE, given Lean, Lake, mitos.toml, scripts.\n[to run] lake build\n", "OPEN: a command whose name is in a variable.\n[to run] lake build\n", ⟨1, ""⟩),
  ("K2", "[passed] lake build  (0 s)\nPASSED on exactly these files: 1 of 1.\n", "[passed] lake build  (0 s)\n[FAILED] lake build A; ./t.sh  (exit 1, 0 s)\n",
    ⟨1, "Build completed successfully (5 jobs).\n"⟩),
  ("L1", "NO, given lean.\nNo link leads from declaration f to declaration t, however far.\n", "OPEN: an elaborator uses f.\n", ⟨1, "error: build failed\n"⟩),
  ("L4", "OPEN: there can be more direct uses in B.lean.\n", "COMPLETE for direct uses in B.lean, given lean.\nNothing uses S (A.lean:1) directly in B.lean.\n", ⟨0, ""⟩),
  ("P5", "COMPLETE for direct uses, given Go's type checker.\nNothing uses a.f directly.\n",
    "COMPLETE for direct uses, given Go's type checker.\n1 use a.f directly:\n  a.go\n    3 a.main   func main() { f() }\n", ⟨1, "vet: ./a.go:3:15: undefined: f\n"⟩),
  ("T2", "mitos: it is not known if anything is named C.get: the reader ts failed\n", "COMPLETE for direct uses, given TypeScript.\n2 use C.get directly:\n", ⟨0, ""⟩)]

private def judged (c : Context) : CheckM Unit := do
  let cases ← trialCases c "judged"
  expectEq "each case has its output" (cases.map (·.1)).mergeSort (canned.map (·.1)).mergeSort
  for (name, wrong, right, truth) in canned do
    let some (_, dir) := cases.find? (·.1 == name) | continue
    match Case.parse (← IO.FS.readFile (dir / "case")) with
    | .error e => expect s!"{name} can be read" false e
    | .ok k =>
      expectEq s!"{name}: a wrong answer" (k.notSo ⟨0, wrong⟩ truth) []
      expect s!"{name}: a right answer" !(k.notSo ⟨0, right⟩ truth).isEmpty
      expect s!"{name}: the truth is another one" !(k.notSo ⟨0, wrong⟩ ⟨truth.code + 1, ""⟩).isEmpty

private def rows : CheckM Unit := do
  let good := "do: a\nask: mitos b: c\nsays: d\nlacks: e\ntruth: f\nshows: g\nexit: 1\n"
  expectEq "all rows" (Case.parse good).toOption
    (some { first := ["a"], ask := "mitos b: c", wrong := [.has "d", .lacks "e"], truth := "f", shown := [.has "g", .exit 1] })
  let bad (name text : String) : CheckM Unit := expect name (Case.parse text).toOption.isNone (toString (repr (Case.parse text).toOption))
  bad "nothing" ""
  bad "no answer that is wrong" "ask: mitos b\ntruth: f\nexit: 1\n"
  bad "only what is lacking, as in any error" "ask: mitos b\nlacks: e\ntruth: f\nexit: 1\n"
  bad "no truth" "ask: mitos b\nsays: d\n"
  bad "a truth without what it shows" "ask: mitos b\nsays: d\ntruth: f\n"
  bad "an empty text, which is in all output" "ask: mitos b\nsays:\ntruth: f\nexit: 1\n"
  bad "a question to another program" "ask: a b\nsays: d\ntruth: f\nexit: 1\n"
  bad "two questions" "ask: mitos b\nask: mitos c\nsays: d\ntruth: f\nexit: 1\n"
  bad "an answer after the truth" "ask: mitos b\ntruth: f\nsays: d\nexit: 1\n"
  bad "an exit code that is no number" "ask: mitos b\nsays: d\ntruth: f\nexit: x\n"
  bad "an unknown row" "note: x\nask: mitos b\nsays: d\ntruth: f\nexit: 1\n"

/-- The whole way, with a program in the place of `mitos` that writes down each call and prints what it is told to. -/
private def whole (c : Context) : CheckM Unit := do
  let some (_, dir) := (← trialCases c "whole").find? (·.1 == "D6") | throw (.userError "no case D6")
  let (standIn, out, calls) := (c.tmp / "stand-in", c.tmp / "out", c.tmp / "calls")
  IO.FS.writeFile standIn s!"#!/bin/sh\necho \"$*\" >> '{calls}'\ncat '{out}'\n"
  discard <| must c.tmp "chmod" #["+x", standIn.toString]
  let check (go : Bool) : IO (Bool × String) := do
    let (text, ok) ← IO.FS.withIsolatedStreams (Cli.Trial.check dir go standIn)
    return (ok, text)
  let some (_, wrong, right, _) := canned.find? (·.1 == "D6") | throw (.userError "no output for D6")
  IO.FS.writeFile out wrong
  let (ok, text) ← check false
  expectEq "without the flag it is not ready" ok false
  for part in ["$ mitos uses f --in b.go --use grpc\n", "$ git grep -c f b.go; sed", "== a.go\npackage main", "NOT READY: nothing ran", "--run"] do
    expect s!"it shows {part}" (has text part) text
  expectEq "nothing ran" (← calls.pathExists) false
  let (ok, text) ← check true
  expect "a wrong answer is ready" (ok && has text "\nREADY: ") text
  expectEq "the question ran once" (← IO.FS.readFile calls) "uses f --in b.go --use grpc\n"
  IO.FS.writeFile out right
  let (ok, text) ← check true
  expect "a right answer is not" (!ok && has text "NOT READY: not so for `mitos uses f" && !has text "\nREADY") text
  IO.FS.writeFile out wrong
  IO.FS.writeFile (dir / "b.go") "package main\n\nfunc g() { f() }\n"
  let (ok, text) ← check true
  expect "nor is a case whose truth is another one" (!ok && has text "NOT READY: not so for `git grep") text
  IO.FS.removeFile calls
  IO.FS.writeFile (dir / "b.go") "package main\n\nfunc acmePay() {}\n"
  let (ok, text) ← check true
  expect "nor one with a private name" (!ok && has text "NOT READY: nothing ran" && has text "b.go:3 has the word acmePay") text
  expectEq "and it does not run" (← calls.pathExists) false
  IO.FS.removeFile (dir / "case")
  IO.FS.writeFile (dir / "b.go") "package main\n"
  let (ok, text) ← check true
  expect "nor one without the file `case`" (!ok && has text "it has no file `case`") text

/-- The program itself, on a case that calls a true message wrong, so that no bug is needed. -/
private def program (c : Context) : CheckM Unit := do
  let p ← c.project "program" [("a/a.go", "package main\n"), ("a/t.sh", "#!/bin/sh\nmv a.go b.go\n"),
    ("a/case", "do: ./t.sh\nask: mitos rules\nsays: mitos.toml\ntruth: git status -s && git rev-parse HEAD\nshows: b.go\nexit: 0\n")]
  let r ← p.run ["trial", "check", "a"]; r.code? 1 "without the flag"; r.says ["$ ./t.sh", "NOT READY: nothing ran"]
  let r ← p.run ["trial", "check", "a", "--run"]; r.code? 0 "with it"; r.says ["nothing says how this project is wired", "The text to share:", "READY: "]
  expectEq "the folder is as before" (← p.git #["status", "--porcelain"]) ""
  let r ← p.run ["trial", "check", "a", "--now"]; r.code? 1 "an unknown option"; r.silent "$ "
  (← p.run ["trial", "check", "b"]).code? 1 "a folder that is not there"
  (← p.run ["--help"]).says ["trial check <folder> [--run]", "runs nothing without --run", "is no sandbox"]

def trial : Suite where
  name := "Trial"
  run c := do
    words c
    judged c
    rows
    whole c
    program c

end CliTest.Suite
