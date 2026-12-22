module

public import MitosRun
public import Lean.Elab.ParseImportsFast

@[expose] public section

/-!
The source files that define a plugin's extractor: `Plugins/<P>.lean` and every module of
`Plugins`, `Models` and `Mitos` that it imports, directly or through one another. A benchmark holds
their digest from its own build, and compares it with the digest of the files that a scan reads.
`eval/score/lakefile.toml` names the folders that hold these files as inputs of each benchmark, so
Lake rebuilds it when one changes, a comment included. Library pins
are not in the digest, and the Lean version is checked apart.
-/

namespace Score.Sources

open Lean (Name)
open System (FilePath)

/-- Where module `m` lies in the repository, when it is the repository's own. -/
def fileOf (m : Name) : Option FilePath :=
  match m.getRoot with
  | `Plugins | `Models => some ("examples" / "acme" / Lean.modToFilePath "." m "lean")
  | `Mitos => some ("core" / Lean.modToFilePath "." m "lean")
  | _ => none

#guard (fileOf `Plugins.GoEnv).isSome && (fileOf `Mitos.Core.Spec).isSome
#guard (fileOf `Mathlib.Data.List.Basic).isNone && (fileOf `MitosGate.Accept).isNone

/-- The digest of the sources of `plugin` in the repository at `root`. IO glue: it reads the files
and hashes their names and texts, each with its length before it. -/
def digest (root : FilePath) (plugin : String) : IO String := do
  let mut todo := [Name.mkSimple "Plugins" |>.str plugin]
  let mut seen : List (String × String) := []
  repeat
    let m :: rest := todo | break
    todo := rest
    let some file := fileOf m | continue
    if seen.any (·.1 == m.toString) then continue
    let text ← IO.FS.readFile (root / file)
    seen := (m.toString, text) :: seen
    todo := (← Lean.parseImports' text file.toString).imports.toList.map (·.module) ++ todo
  let parts := (seen.mergeSort fun a b => decide (a.1 ≤ b.1)).map fun (m, text) =>
    s!"{m} {text.utf8ByteSize}\n{text}\n"
  IO.FS.withTempDir fun tmp => do
    IO.FS.writeFile (tmp / "sources") (String.join parts)
    MitosRun.ResultCache.digest (tmp / "sources")

end Score.Sources
