module

public import Cli.Repo
public import Cli.Sealed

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

/-- Keep the output of a reader for the exact files that it read. Calls that start together wait for the first one, and
take what it kept. A kept file that is damaged is as good as none (`Cli/Sealed.lean`). `now` gives the key again: if a file changed while it was read, nobody knows which text was read. -/
def kept (root name : String) (key : UInt64) (now : IO UInt64) (make : IO String) : IO String := do
  let dir := System.FilePath.mk (← sh "git" #["rev-parse", "--path-format=absolute", "--git-path", "mitos-read"] root).trimAscii.copy
  let name := name.replace "/" "_"
  let file := s!"{name}-{key}"
  -- Another call can remove the file at any time.
  let saved : IO (Option String) := try return (Sealed.open? (← IO.FS.readBinFile (dir / file))).bind String.fromUTF8? catch _ => pure none
  if let some text ← saved then return text
  alone dir name do
    if let some text ← saved then return text
    let text ← make
    unless (← now) == key do return text
    try
      IO.FS.createDirAll dir
      -- Only the newest is kept: it can be large, and an old one is of no use. A call that was stopped leaves a `tmp-` file.
      for e in ← dir.readDir do
        if [s!"{name}-", s!"tmp-{name}-"].any (e.fileName.startsWith ·) then IO.FS.removeFile e.path
      let own := dir / s!"tmp-{file}-{← ownName}"
      IO.FS.writeBinFile own (Sealed.close text.toUTF8)
      IO.FS.rename own (dir / file)
    catch e => IO.eprintln s!"mitos: what {name} read could not be kept, so the next question reads it again: {e}"
    return text

end Cli
