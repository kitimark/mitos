module

public import Cli.Words

public section

/-!
# The files of a case, as they are on the disk
-/

namespace Cli.Trial
open System (FilePath)

/-- All that is below `dir`, hidden files too, in the order of the names. It stops when there are more files than a case can have, so a folder that
is no case costs nothing. Only a plain file is opened: another kind can lead out of the folder or never end. An empty folder has a
name that somebody could read, so it is there as well. -/
partial def entries (dir : FilePath) : IO (List Entry) := do
  let rec walk (at_ : FilePath) (path : String) (out : Array Entry) : IO (Array Entry) := do
    let found := (← at_.readDir).qsort (·.fileName < ·.fileName)
    if found.isEmpty then return out.push ⟨path, .error "is an empty folder"⟩
    let mut out := out
    for e in found do
      if out.size > maxFiles then return out
      let path := if path == "" then e.fileName else s!"{path}/{e.fileName}"
      let data ← e.path.symlinkMetadata
      match data.type with
      | .dir => out ← walk e.path path out
      | .symlink => out := out.push ⟨path, .error "is a link"⟩
      | .other => out := out.push ⟨path, .error "is no plain file"⟩
      | .file =>
        let large := data.byteSize > (maxLines * (maxColumns + 1)).toUInt64
        out := out.push ⟨path, ← if large then pure (.error "is too large") else .ok <$> IO.FS.readBinFile e.path⟩
    return out
  return (← walk dir "" #[]).toList

end Cli.Trial
