module

public import Cli.Repo
public import Cli.Found.Kept

public section

/-!
# What is kept under `.git`, so that the next question is fast
-/

namespace Cli

/-- Run `act` while no other call of `mitos` holds the lock with this name. The system takes a lock back when its process
ends. Where a lock cannot be had, `act` runs without one, so it still has to stand another one next to it. -/
def alone {α : Type} (dir : System.FilePath) (name : String) (act : IO α) : IO α := do
  let held ← try
      IO.FS.createDirAll dir
      let h ← IO.FS.Handle.mk (dir / s!"lock-{name}") .write
      h.lock
      pure (some h)
    catch _ => pure none
  try act finally if let some h := held then h.unlock

/-- A name that no other call uses. -/
def ownName : IO String := return s!"{← IO.Process.getPID}-{← IO.monoNanosNow}"

private def folderOf (root : String) : IO System.FilePath :=
  return System.FilePath.mk (← sh "git" #["rev-parse", "--path-format=absolute", "--git-path", "mitos-read"] root).trimAscii.copy

/-- Write what `name` read, in the place of all that is kept of it. Only the newest is kept: it can be large, and an old one is of no use. A call that was
stopped leaves a `tmp-` file. -/
def putNewest (dir : System.FilePath) (name file : String) (bytes : ByteArray) : IO Unit := do
  try
    IO.FS.createDirAll dir
    for e in ← dir.readDir do
      if [s!"{name}-", s!"tmp-{name}-"].any (e.fileName.startsWith ·) then IO.FS.removeFile e.path
    let own := dir / s!"tmp-{file}-{← ownName}"
    IO.FS.writeBinFile own bytes
    IO.FS.rename own (dir / file)
  catch e => IO.eprintln s!"mitos: what {name} read could not be kept, so the next question reads it again: {e}"

/-- Keep what an extension printed for exactly these files. Calls that start together wait for the first one, and take what it kept. `now` gives the key again:
if a file changed while it was read, nobody knows which text was read. -/
def keptText (root name : String) (key : UInt64) (now : IO UInt64) (make : IO String) : IO String := do
  let dir ← folderOf root
  let name := name.replace "/" "_"
  let file := s!"{name}-{key}"
  -- Another call can remove the file at any time.
  let saved : IO (Option String) := try return (Sealed.open? (← IO.FS.readBinFile (dir / file))).bind String.fromUTF8? catch _ => pure none
  if let some x ← saved then return x
  alone dir name do
    if let some x ← saved then return x
    let x ← make
    if (← now) == key then putNewest dir name file (Sealed.close x.toUTF8)
    return x

/-- The time of this moment, as the disk of `dir` has it. Another clock can say something else. -/
def timeAt (dir : System.FilePath) : IO IO.FS.SystemTime := do
  let own := dir / s!"tmp-time-{← ownName}"
  IO.FS.writeFile own ""
  try return (← own.metadata).modified finally IO.FS.removeFile own

/-- Keep what a reader found, for as long as each answer is the same that it asked the disk for (`Asks.same_answers`). `who` names the reader. Calls that
start together wait for the first one. -/
def keptByAnswers (root name : String) (who : UInt64) (make : IO (List Fact)) : IO (List Fact) := do
  let dir ← folderOf root
  let file := s!"{name}-{who}"
  let saved : IO (Option (List Fact)) := try
      let some s := Snapshot.load (← IO.FS.readBinFile (dir / file)) | return none
      let now ← answers root (s.asked.map (·.1))
      let disk := Std.HashMap.ofList ((s.asked.map (·.1)).zip now)
      return if unchanged id s.asked (disk.getD · 0) then some s.facts else none
    catch _ => pure none
  -- When the kept file was written, if there is one.
  let written : IO (Option IO.FS.SystemTime) := try some <$> (·.modified) <$> (dir / file).metadata catch _ => pure none
  let before ← written
  if let some x ← saved then return x
  alone dir name do
    -- Another call can have written it since then. All that was asked is not asked twice for the same file.
    if (← written) != before then if let some x ← saved then return x
    let now : IO (Option IO.FS.SystemTime) := try some <$> timeAt dir catch _ => pure none
    let first ← now
    let facts ← make
    let asked := unique (facts.filterMap fun | .asked _ q => some q | _ => none)
    -- Only what a unit rests on is needed later.
    let facts := facts.filter fun | .asked none _ => false | _ => true
    let found ← answers root asked
    -- If something was written while the reader ran, nobody knows which text it read. One that asked nothing would be right for ever.
    let kept ← match first, ← now with
      | some a, some b => pure <| if asked.isEmpty || (← writtenIn root asked a b) then none else some (Snapshot.save { asked := asked.zip found, facts })
      | _, _ => pure (some .empty) -- Nothing can be written there, and `putNewest` says so.
    if let some bytes := kept then putNewest dir name file bytes
    return facts

end Cli
