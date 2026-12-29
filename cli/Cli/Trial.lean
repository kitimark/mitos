module

public import Cli.Case
public import Cli.CaseFiles
public import Cli.PublicWords

public section

/-!
# `mitos trial check`: does a made-up project show a wrong answer, with no private name in it?
-/

namespace Cli.Trial
open System (FilePath)

/-- A case with no private name. Only such a one is shown as a whole or run, so `accepted` holds for all that a person copies from the output. -/
structure Accepted where
  files : List Entry
  free : refused publicWords files = []

private def Entry.text (e : Entry) : String := (e.bytes.toOption.bind String.fromUTF8?).getD ""

/-- The text to read, and to share. -/
def Accepted.text (a : Accepted) : String :=
  "\n".intercalate (a.files.map fun e => s!"== {e.path}\n{e.text}")

/-- Run the case in a folder of its own, with `mitos` as the program of that name, and give what is not so. The files are the ones that were
checked. The text that a person shares cannot say which file is a program, so each with a first line `#!` is one. -/
def run (a : Accepted) (c : Case) (mitos : FilePath) : IO (List String) := IO.FS.withTempDir fun tmp => do
  let (dir, bin) := (tmp / "a", tmp / "bin")
  IO.FS.createDirAll bin
  for e in a.files do
    if e.path == "case" then continue
    let file := dir / e.path
    IO.FS.createDirAll (file.parent.getD dir)
    IO.FS.writeFile file e.text
    if e.text.startsWith "#!" then IO.setAccessRights file ⟨⟨true, true, true⟩, {}, {}⟩
  discard <| sh "ln" #["-s", mitos.toString, (bin / "mitos").toString]
  -- Neither the user's settings of Git nor a repository or a toolchain around this call may change the result.
  let env := #[("PATH", some s!"{bin}:{(← IO.getEnv "PATH").getD ""}"), ("GIT_CONFIG_GLOBAL", some "/dev/null"), ("GIT_CONFIG_NOSYSTEM", some "1"),
    ("GIT_AUTHOR_NAME", some "a"), ("GIT_AUTHOR_EMAIL", some "a"), ("GIT_COMMITTER_NAME", some "a"), ("GIT_COMMITTER_EMAIL", some "a"),
    ("GIT_DIR", none), ("GIT_WORK_TREE", none), ("GIT_INDEX_FILE", none), ("ELAN_TOOLCHAIN", none)]
  for args in [#["init", "-q", "-b", "main"], #["add", "-A"], #["commit", "-qm", "a"]] do discard <| sh "git" args dir.toString env
  let step (command : String) : IO Did := do
    IO.println s!"$ {command}"
    (← IO.getStdout).flush
    let o ← IO.Process.output { cmd := "bash", args := #["-c", "exec 2>&1\n" ++ command], cwd := some dir, env, stdin := .null }
    for l in lines o.stdout do IO.println s!"  {l}"
    IO.println s!"  (exit {o.exitCode})"
    return ⟨o.exitCode.toNat, o.stdout⟩
  for d in c.first do discard <| step d
  let answer ← step c.ask
  return c.notSo answer (← step c.truth)

/-- Whether the case is ready to be shared. It runs only if `go` says so, because its commands can come from a stranger. -/
def check (folder : FilePath) (go : Bool) (mitos : FilePath) : IO Bool := do
  let no (why : List String) : IO Bool := do
    IO.println (s!"NOT READY: {why.headD ""}")
    for w in why.drop 1 do IO.println s!"  {w}"
    return false
  let files ← entries folder
  if h : refused publicWords files = [] then
    let a : Accepted := ⟨files, h⟩
    let some file := files.find? (·.path == "case") | no [s!"it has no file `case`. This is its form:\n{Case.form}"]
    match Case.parse file.text with
    | .error e => no [s!"{e}. This is the form of the file `case`:\n{Case.form}"]
    | .ok c =>
      unless go do
        IO.println s!"{a.text}\nThis is the whole case. These commands would run, as you and with all that you may do:"
        for r in c.first ++ [c.ask, c.truth] do IO.println s!"  $ {r}"
        return ← no ["nothing ran. Read the files too, because a build runs code from them. Then add --run."]
      match ← run a c mitos with
      | [] =>
        IO.println s!"\nThe text to share:\n\n{a.text}\nREADY: mitos is wrong here, and each word is made up or public. Read this text before you share it. \
          What the commands printed is not a part of it, and can have paths of yours."
        return true
      | bad => no bad
  else
    let bad := refused publicWords files
    let more := if bad.length > 20 then [s!"… and {bad.length - 20} more"] else []
    no ("nothing ran, because a private name could be in it. Use one letter, one letter and a digit, or a public word." :: bad.take 20 ++ more)

/-- `mitos trial …` -/
def main (args : List String) : IO UInt32 := do
  let answer (folder : String) (go : Bool) : IO UInt32 := do
    unless ← (folder : FilePath).isDir do throw (.userError s!"{folder} is not a folder")
    return if ← check folder go (← IO.appPath) then 0 else 1
  match args with
  | ["check", "--run", f] | ["check", f, "--run"] => answer f true
  | ["check", f] =>
    if f.startsWith "-" then throw (.userError "trial check needs a folder")
    answer f false
  | _ => throw (.userError "it is `mitos trial check <folder> [--run]`")

end Cli.Trial
