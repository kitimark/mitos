module

public import CliTest.Kit
public import Cli.CaseFiles
public import Cli.PublicWords

public section

/-! A made-up project that shows a wrong answer: no private name gets through, wherever it is. The ten cases of `testdata/trial` are wrong
answers that `mitos` once gave. Each is one file, as a person would paste it, so no tool takes its files for a part of this repository. -/

namespace CliTest.Suite
open System (FilePath)
open Cli.Trial (entries refused publicWords)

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

def trial : Suite where
  name := "Trial"
  run c := do
    words c

end CliTest.Suite
