module

public import Cli.Case.Steps
public import Cli.Case.Words

public section

/-!
# Running a made-up case

It runs in a new folder with a Git repository of its own, from the text and not from the user's folder. So what is shared is what was run.
-/

namespace Cli.Case
open System (FilePath)

/-- The names that a list of Go's standard packages has for the packages that a case imports. -/
def goNames (imports : List String) (api : String) : List String :=
  (api.splitOn "\n").flatMap fun l =>
    let rest := (l.dropPrefix? "pkg ").map (·.copy)
    let package := (rest.map fun r => (r.takeWhile fun (c : Char) => c != ',' && c != ' ').copy).getD ""
    if !imports.contains package then [] else
      package.splitOn "/" ++ ((words ((rest.getD "").drop package.length).toString.toList).filter fun w => w.head?.any (·.isUpper)).map String.ofList

/-- All that stands in quotes in a file of Go, which has each package that it imports. -/
private def quoted (fs : List File) : List String :=
  (fs.filter (·.path.endsWith ".go")).flatMap fun f => f.lines.flatMap fun l => (l.splitOn "\"").drop 1

/-- Go comes with these lists. Without them only the names in `publicWords` count. -/
def goWords (fs : List File) : IO (Std.HashSet String) := do
  let strings := quoted fs
  if strings.isEmpty then return ∅
  try
    let dir : FilePath := (← sh "go" #["env", "GOROOT"]).trimAscii.copy / "api"
    let lists := (← dir.readDir).filter fun e => e.fileName.startsWith "go1" && e.fileName.endsWith ".txt"
    return .ofList (← lists.toList.mapM fun e => return goNames strings (← IO.FS.readFile e.path)).flatten
  catch _ => return ∅

/-- The files below a folder, or the reason why they are no case. A link is never followed, and a large folder is not read to its end. -/
partial def readFolder (dir : FilePath) : IO (List File) := do
  return (← go dir "" []).mergeSort fun a b => a.path ≤ b.path
where
  go (dir : FilePath) (above : String) (fs : List File) : IO (List File) := do
    let mut fs := fs
    for e in ← dir.readDir do
      if e.fileName == ".git" then continue
      let name := above ++ e.fileName
      let about ← e.path.symlinkMetadata
      if about.type == .dir then fs ← go e.path (name ++ "/") fs; continue
      if about.type != .file then throw (.userError s!"{shown name} is a link or no normal file")
      if about.byteSize > 20000 then throw (.userError s!"{shown name} is too large for a made-up case")
      if fs.length ≥ 12 then throw (.userError "it has more than 12 files")
      let some text := String.fromUTF8? (← IO.FS.readBinFile e.path) | throw (.userError s!"{shown name} is not a text")
      let ls := linesOf text
      if ls.any heading then throw (.userError s!"{shown name} has a line that starts with `== `, which starts a file in the text")
      fs := ⟨name, ls⟩ :: fs
    return fs

/-- Run a program with its output in the files `out` and `err`, which can be the same one. It is stopped with all that it started after `seconds`,
and then there is no exit code. -/
def runFor (seconds : Nat) (dir out err : FilePath) (cmd : String) (args : Array String) (env : Array (String × Option String)) : IO (Option UInt32) := do
  let child ← IO.Process.spawn { cmd := "bash", args := #["-c", ": >\"$0\" >\"$1\"; exec >>\"$0\" 2>>\"$1\"; shift; exec \"$@\"", out.toString, err.toString, cmd] ++ args
                                 cwd := some dir, env, stdin := .null, setsid := true }
  for _ in [0:seconds * 100] do
    if let some code ← child.tryWait then return code
    IO.sleep 10
  child.kill; discard <| child.wait
  return none

/-- What a program wrote to a file. -/
def readLog (log : FilePath) : IO String := return (String.fromUTF8? (← IO.FS.readBinFile log)).getD "(it printed something that is no text)"

private def runStep (seconds : Nat) (dir log : FilePath) (command : String) (env : Array (String × Option String)) : IO Outcome := do
  let code ← runFor seconds dir log log "bash" #["-c", command] env
  let text ← readLog log
  return match code with
    | some c => ⟨c.toNat, text⟩
    | none => ⟨124, text ++ s!"\nstopped after {seconds} seconds"⟩

/-- For a repository of a case's own, whatever the user has set. -/
def gitEnv : Array (String × Option String) := #[
  -- With one of these Git would work on another repository.
  ("GIT_DIR", none), ("GIT_WORK_TREE", none), ("GIT_INDEX_FILE", none), ("GIT_COMMON_DIR", none), ("GIT_OBJECT_DIRECTORY", none),
  ("GIT_ALTERNATE_OBJECT_DIRECTORIES", none), ("GIT_NAMESPACE", none),
  -- The user's own settings of Git, such as a hook or a signature, are not in the text.
  ("GIT_CONFIG_GLOBAL", some "/dev/null"), ("GIT_CONFIG_SYSTEM", some "/dev/null"),
  ("GIT_AUTHOR_NAME", some "a"), ("GIT_AUTHOR_EMAIL", some "a"), ("GIT_COMMITTER_NAME", some "a"), ("GIT_COMMITTER_EMAIL", some "a")]

/-- Run each step in a new folder, and give `each` what came out. -/
def runSteps (fs : List File) (steps : List Step) (each : Step → Outcome → IO Unit) : IO Unit := IO.FS.withTempDir fun tmp => do
  let (dir, bin) := (tmp / "a", tmp / "bin")
  IO.FS.createDirAll dir; IO.FS.createDirAll bin
  for f in fs do
    if f.path == "case" then continue
    if let some d := (dir / f.path).parent then IO.FS.createDirAll d
    IO.FS.writeFile (dir / f.path) ("\n".intercalate f.lines ++ "\n")
    -- The text has no file modes, and a file that starts like this is meant to be run.
    if f.lines.head?.any (·.startsWith "#!") then discard <| sh "chmod" #["+x", (dir / f.path).toString]
  -- The same program that runs now, whatever else is on PATH.
  discard <| sh "ln" #["-s", (← IO.appPath).toString, (bin / "mitos").toString]
  let env := #[("PATH", some s!"{bin}:{(← IO.getEnv "PATH").getD ""}"), ("ELAN_TOOLCHAIN", none)] ++ gitEnv
  let start ← runStep 60 dir (tmp / "log") "git init -q -b main && git add -A && git commit -q --allow-empty -m a" env
  if start.code != 0 then throw (.userError s!"no repository could be made for the case: {start.text}")
  for s in steps do each s (← runStep 120 dir (tmp / "log") s.command env)

end Cli.Case
