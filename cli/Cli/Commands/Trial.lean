module

public import Cli.Case.Run
public import Cli.Commands.Help

public section

/-!
# `mitos trial`
-/

namespace Cli.Commands
open Cli.Case
open System (FilePath)

def trialHelp : String := "Report a wrong answer of mitos without showing your code

Make a small project that gives the same wrong answer. Write it from nothing, and do not cut down your own code: think what kind
of code misled mitos. Each name is one letter, or one letter and one digit: `f`, `T1`, `a/b.go`. That goes for paths, texts and
comments too. At most 12 files and 120 lines. Add a file `case` that says what to ask and what is true:

  ask: mitos uses f --use grpc
  says: missing: none
  lacks: a.go
  truth: go run .
  shows: main.main

`says` is what mitos prints and is wrong, and `lacks` what it leaves out. Each `ask` needs a `says`, since an error lacks everything.
Before you use `lacks`, ask about something that works, and see how mitos writes such a name: `lacks` with a name that it never writes is always so. `truth` is a command that anybody can run, with what it
`shows` or its `exit: 1`. A good one lets `f` panic, so that the program itself shows who called it. Nobody checks that it answers the
question, so say to yourself why both cannot be right. `do: <command>` runs something
before the question, such as `do: lake build`. Rows can repeat. No Git repository is needed, since each run makes a new one.

  mitos trial check <folder or file>         refuses each word that is not public, and shows the files and commands. It runs nothing
  mitos trial check <folder or file> --run   runs the commands too, and says if the case is ready to share. There is no sandbox

A file is such a text, as from an issue. If somebody else made the case, read what is shown before you run it.

Nothing is sent."

private def Want.text : Want → String
  | .says t => s!"it prints: {t}"
  | .lacks t => s!"it does not print: {t}"
  | .exits n => s!"it ends with {n}"

private def checkCase (path : String) (mayRun : Bool) : IO UInt32 := do
  let folder ← FilePath.isDir path
  let fs ← if folder then readFolder (← IO.FS.realPath path) else do
    let some fs := parse (← IO.FS.readFile path) | throw (.userError s!"{path} has text before the first line `== <path>`")
    pure fs
  let some rows := fs.find? (·.path == "case") | throw (.userError "it has no file `case`. `mitos trial` says what is in it")
  let public_ ← goWords fs
  let no := refused public_.contains fs
  if !no.isEmpty then
    for r in no.eraseDups do IO.println s!"[refused] {r.text}"
    IO.println "NOT READY, and nothing was run. Names are one letter, or one letter and one digit."
    return 1
  let steps ← match stepsOf rows.lines with
    | .ok s => pure s
    | .error e => throw (.userError s!"the file `case`: {e}")
  -- Somebody else wrote this, and a command can do all that the user can.
  unless mayRun do
    IO.println s!"{render fs}"
    IO.println s!"These commands are in it:\n{"\n".intercalate (steps.map ("  " ++ ·.command))}"
    IO.println "NOTHING WAS RUN. The files can have more commands. Give the same command with --run to run them. There is no sandbox, so read them first if you did not write them."
    return 3
  let good ← IO.mkRef true
  runSteps fs steps fun s o => do
    IO.println s!"$ {s.command}"
    let ls := linesOf o.text
    for l in ls.take 25 do IO.println s!"  {shown l}"
    if ls.length > 25 then IO.println s!"  … and {ls.length - 25} more lines"
    IO.println s!"  (exit {o.code})"
    for w in s.wants do
      let ok := w.holds o
      IO.println s!"[{if ok then "so it is" else "NOT SO"}] {Want.text w}"
      unless ok do good.set false
  unless ← good.get do IO.println "NOT READY: something in the file `case` is not so."; return 1
  IO.println "READY: it runs, all that it says is so, and each word is made up or public. Whether mitos is wrong is for a reader to judge."
  if folder then
    IO.println s!"\nThis is the text to share:\n\n{render fs}\nNothing was sent. Read it first. A place for it is https://github.com/kitimark/mitos/issues, where everybody sees it with\nyour account, and an account can show who you work for."
  return 0

def trial : List String → IO UInt32
  | [] => do IO.println trialHelp; return 0
  | ["check", path] => checkCase path false
  | ["check", path, "--run"] => checkCase path true
  | as => throw <| .userError <| match as.find? fun a => a.startsWith "-" && a != "--run" with
    | some a => unknownOption "trial" a
    | none => "`mitos trial check` takes one folder or file, and --run. `mitos trial` says how to make a case"

end Cli.Commands
