module

public import Cli.Lake
public import Cli.Reader
import Mitos.Extension
public meta import Lean.Elab.Command
public meta import Lean.Elab.Term

public section

/-!
# Extensions that a project writes in Lean
-/

namespace Cli
open Mitos

/-- Each module of Mitos that an extension gets with `Mitos.Extension`, with its text as this program was made from it. -/
syntax "mitos_sources%" : term

open Lean Elab Term in
elab_rules : term
  | `(mitos_sources%) => do
    let some cli := (System.FilePath.mk (← getFileName)).parent >>= (·.parent) | throwError "this file is in no folder"
    let mut out : Array Expr := #[]
    for m in (← getEnv).header.moduleNames do
      if m.getRoot == `Mitos then
        let text ← IO.FS.readFile (modToFilePath cli m "lean")
        out := out.push (← Meta.mkAppM ``Prod.mk #[mkStrLit m.toString, mkStrLit text])
    Meta.mkListLit (← Meta.mkAppM ``Prod #[mkConst ``String, mkConst ``String]) out.toList

private def mitosSources : List (String × String) := mitos_sources%

/-- What an extension says about itself. -/
structure Wants where
  dir : String
  name : String
  files : List String
  calls : List String
  rels : List String
  newCode : Bool

private def program (root dir : String) : String := s!"{root}/{dir}/.lake/build/bin/extension"

/-- Build the package in `dir`. Lean checks its proofs here. -/
def extension (root tree dir : String) : IO Wants := do
  let text ← keptText root s!"wants-{dir}" (hash (tree, dir)) (return hash (← treeOf root, dir)) do
    if (← IO.Process.output { cmd := "git", args := #["check-ignore", "-q", s!"{dir}/.lake/"], cwd := some root }).exitCode != 0 then
      throw (.userError s!"add `.lake/` to .gitignore, or each build of the extension {dir} counts as a change")
    let out ← IO.Process.output { cmd := "lake", args := #["build", "extension"], cwd := some s!"{root}/{dir}" }
    if out.exitCode != 0 then throw (.userError s!"the extension {dir} does not compile:\n{out.stdout}{out.stderr}")
    sh (program root dir) #["wants"] root
  let j ← IO.ofExcept (Lean.Json.parse text)
  let list (k : String) : IO (List String) := do return (← IO.ofExcept (j.getObjValAs? (Array String) k)).toList
  return ⟨dir, ← IO.ofExcept (j.getObjValAs? String "name"), ← list "files", ← list "calls", ← list "rels", ← IO.ofExcept (j.getObjValAs? Bool "newCode")⟩

/-- Why a proved extension does not run what it proved, or rests on more than Lean's own three axioms. -/
private def refused (root dir : String) (onDisk : List String) : IO (List String) := IO.FS.withTempDir fun tmp => do
  -- The check looks at the module `Extension`, so the program has to be made from it.
  let roots := ((← readPackages root (onDisk.filter (below dir))).flatMap (·.targets)).filter (·.name == "extension") |>.map (·.globs)
  unless roots == [["Extension"]] do return ["its program is not made from Extension.lean"]
  let file := (tmp / "Check.lean").toString
  IO.FS.writeFile file (include_str ".." / "readers" / "proof" / "Check.lean")
  let out := lines (← sh "lake" #["env", "lean", file] s!"{root}/{dir}")
  unless out.contains "checked" do throw (.userError s!"its proof could not be checked: {out}")
  -- What the proof says is about this Mitos. Another one can print something else than what was proved.
  let others := (out.filterMap fun l => (l.dropPrefix? "mitos: ").map (·.copy.splitOn " ")).filterMap fun
    | [m, of] => if (mitosSources.lookup m).any (textHash · == of) then none else some m
    | _ => some "Mitos"
  let other := if others.isEmpty then [] else [s!"its Mitos is not the one of this program: {", ".intercalate others}"]
  return other ++ out.filterMap fun l => (l.dropPrefix? "no: ").map (·.copy)

def Wants.read (w : Wants) (root tree : String) (onDisk : List String) (calls : List Lean.Json) (salt : UInt64) : IO Found := do
  try
    let text ← keptText root s!"extension-{w.dir}" (hash (tree, w.dir, salt)) (return hash (← treeOf root, w.dir, salt)) do
      let mut files : Array Lean.Json := #[]
      for f in onDisk do
        if w.files.any (globMatch · f) then
          files := files.push (.mkObj [("path", f), ("text", ← IO.FS.readFile s!"{root}/{f}")])
      let mine := calls.filter fun c => (c.getObjValAs? String "to").toOption.any fun to =>
        w.calls.any fun n => to == n || to.endsWith ("." ++ n) || to.endsWith ("/" ++ n)
      let input := (Lean.Json.mkObj [("files", .arr files), ("calls", .arr mine.toArray)]).compress
      let out ← IO.FS.withTempDir fun tmp => do
        IO.FS.writeFile (tmp / "input.json") input
        sh (program root w.dir) #["read", (tmp / "input.json").toString] root
      if (out.splitOn s!"{w.name} (proved)").length > 1 then
        let no ← refused root w.dir onDisk
        unless no.isEmpty do throw (.userError s!"it says that it is proved, and {", ".intercalate no}")
      pure out
    match Found.parse w.name w.rels text with
    | .ok f => return f
    | .error e => return .fail "extension" w.name w.rels e
  catch e => return .fail "extension" w.name w.rels (((toString e).take 600).copy)

end Cli
