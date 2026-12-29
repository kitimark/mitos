module

public import Cli.Named
public import Std.Data.HashMap
public import Std.Data.HashSet

public section

/-!
# The tracked files that a path can mean
-/

namespace Cli

structure Files where
  all : Std.HashSet String
  /-- Scripts by the last part of their path. -/
  scripts : Std.HashMap String (List String)

def Files.of (fs : List String) : Files where
  all := Std.HashSet.ofList fs
  scripts := (fs.filter scriptFile).foldl (init := ∅) fun m f =>
    let base := (f.splitOn "/").getLast!
    m.insert base (f :: m.getD base [])

/-- The tracked files that a path in `file` can mean: from the root, from its own folder, or each script with that end. More
than one means that nobody knows which. Then all of them count, since any of them can be the one that runs. -/
def Files.find (fs : Files) (file path : String) (part : Bool) : List String :=
  let own := join ("/".intercalate (file.splitOn "/").dropLast) path
  if !part && fs.all.contains (clean path) && !path.startsWith "/" then [clean path]
  else if (part || path.contains '/') && fs.all.contains own then [own]
  else if part && fs.all.contains (clean path) then [clean path]
  else if scriptFile path then
    (fs.scripts.getD (path.splitOn "/").getLast! []).filter fun s => s == clean path || s.endsWith ("/" ++ clean path)
  else []

end Cli
