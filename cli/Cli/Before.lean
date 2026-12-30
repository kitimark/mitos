module

public import Cli.Reader
public import Cli.Run

public section

/-!
# Does it also fail without the change?

The files as they were before the change go into a Git worktree of their own, so nothing in the user's folder is
touched. What Lake built is copied there, or a project on Mathlib would start from nothing.
-/

namespace Cli
open System (FilePath)

private def kilobytes (cmd : String) (args : Array String) (column : Nat) : IO Nat := do
  let out ← IO.Process.output { cmd, args }
  let last := (lines out.stdout).getLast?.getD ""
  return ((((last.replace "\t" " ").splitOn " ").filter (· != "")).getD column "").toNat?.getD 0

private def same (a b : FilePath) : IO Bool := do
  try return (← IO.FS.readFile a) == (← IO.FS.readFile b) catch _ => return false

/-- Take what Lake built for one package. The packages that it depends on are shared and not copied, because they are
large. That is only safe if both sides want the same versions and the same Lean: Lake would change them. -/
private def takeBuild (root at_ package : String) : IO Unit := do
  let (here, there) := ((root : FilePath) / package / ".lake", (at_ : FilePath) / package / ".lake")
  unless ← ((at_ : FilePath) / package).pathExists do return
  IO.FS.createDirAll there
  if ← (here / "packages").pathExists then
    let mut alike := ← same (here / ".." / "lake-manifest.json") (there / ".." / "lake-manifest.json")
    for d in [package, ""] do
      let (a, b) := ((root : FilePath) / d / "lean-toolchain", (at_ : FilePath) / d / "lean-toolchain")
      if (← a.pathExists) || (← b.pathExists) then alike := alike && (← same a b)
    if alike then discard <| sh "ln" #["-s", (here / "packages").toString, (there / "packages").toString]
  if ← (here / "build").pathExists then
    IO.FS.createDirAll (there / "build")
    let (a, b) := ((here / "build" / ".").toString, (there / "build").toString)
    -- A file system that can share the bytes of a copy does so.
    unless (← IO.Process.output { cmd := "cp", args := #["-a", "--reflink=auto", a, b] }).exitCode == 0 do
      discard <| sh "cp" #["-pR", a, b]

private def folderOf (root : String) : IO String := return ((← home) / "mitos" / s!"before-{hash root}").toString

private def drop (root at_ : String) : IO Unit := do
  if ← (at_ : FilePath).pathExists then discard <| sh "git" #["worktree", "remove", "--force", at_] root
  discard <| sh "git" #["worktree", "prune"] root

/-- Delete the copy, if an unfinished run left one. -/
def dropBefore (root : String) : IO Unit := do drop root (← folderOf root)

/-- Run one command on the files of `base`, where the change began. -/
def runBefore (root base command : String) (wait : Nat) : IO Verdict := do
  let rev ← try sh "git" #["merge-base", base, "HEAD"] root
    catch _ => throw (.userError s!"{base} is no commit that shares its history with this one, so nobody knows where the change began")
  let rev := rev.trimAscii.copy
  let at_ ← folderOf root
  let first := do return ((← sh "git" #["rev-parse", "--path-format=absolute", "--git-path", "mitos-first-tree"] at_).trimAscii.copy : FilePath)
  let there ← if ← (at_ : FilePath).pathExists then
      -- Also the files, since an earlier command can have changed them.
      try pure ((← sh "git" #["rev-parse", "HEAD"] at_).trimAscii.copy == rev && (← IO.FS.readFile (← first)) == (← nameOf at_).1) catch _ => pure false
    else pure false
  -- One that is there belongs to a run that nobody has seen the end of.
  unless there do
    discard <| stopRuns root fun o => return o.at_ == at_
    drop root at_
    discard <| sh "git" #["worktree", "add", "-q", "--detach", at_, rev] root
    IO.FS.writeFile (← first) (← nameOf at_).1
    let packages := (lines (← sh "git" #["ls-files", "--others", "--ignored", "--exclude-standard", "--directory"] root)).filterMap fun d =>
      if d == ".lake/" then some "" else (d.dropSuffix? "/.lake/").map (·.copy)
    let mut need := 0
    for p in packages do
      let build := ((root : FilePath) / p / ".lake" / "build")
      if ← build.pathExists then need := need + (← kilobytes "du" #["-sk", build.toString] 0)
    let free ← kilobytes "df" #["-Pk", at_] 3
    if need * 2 > free then IO.println "The disk has no room for a copy of what is built, so this builds from nothing."
    else for p in packages do takeBuild root at_ p
  IO.println s!"Before the change, at {(rev.take 8).copy}:"
  let v ← runChecks root [command] wait (at_ := at_)
  match v with
  | .passed => IO.println (if (← passed root (← nameOf root).1 (← envName root [command])).contains command then "It passes without your change, and with it."
      else "It passes without your change. If it fails with it, then the change breaks it.")
  | .failed => IO.println "It fails without your change too. Compare the errors: the reason can be another one. Files that Git ignores\nare missing there, apart from what Lake built."
  | .unknown => return v
  drop root at_
  return v

end Cli
