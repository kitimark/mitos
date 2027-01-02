module

public import Cli.Declared
public import Cli.Reader
import Cli.LeanText

public section

/-!
# Who says where the declarations of a file are

A small program for Go, one for TypeScript and one for C, which only parse, and `LeanText` for Lean.
-/

namespace Cli
open Decl

/-- Who says where the declarations of some files are. `none` is this program itself. -/
structure Shower where
  language : String
  endings : List String
  reader : Option Reader

private def shower (name language : String) (endings : List String) (tool : String × String) (compiled : Bool) (source : List (String × String))
    (build : String × List String) : Shower :=
  ⟨language, endings, some { name, file := "", rels := [], tool := some tool, compiled, source, build }⟩

def showers : List Shower := [
  shower "show-go" "Go" [".go"] ("go", "version") true
    [("main.go", include_str ".." / "readers" / "show" / "main.go"), ("go.mod", include_str ".." / "readers" / "show" / "go.mod")]
    ("go", ["build", "-o", "reader", "."]),
  -- It is built like the reader for TypeScript, and gives the names that it gives.
  shower "show-ts" "TypeScript or JavaScript" [".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs"] ("node", "--version") false
    [("main.ts", include_str ".." / "readers" / "show" / "ts" / "main.ts"), ("start.sh", include_str ".." / "readers" / "show" / "ts" / "start.sh"),
      ("names.ts", include_str ".." / "readers" / "show" / "ts" / "names.ts"), ("tsconfig.json", include_str ".." / "readers" / "show" / "ts" / "tsconfig.json"),
      ("package.json", include_str ".." / "readers" / "show" / "ts" / "package.json"), ("package-lock.json", include_str ".." / "readers" / "show" / "ts" / "package-lock.json")]
    ("npm", ["run", "--silent", "build"]),
  shower "show-c" "C or C++" [".c", ".h", ".cc", ".cpp", ".cxx", ".hpp", ".hh", ".hxx"] ("go", "version") true
    [("main.go", include_str ".." / "readers" / "show" / "c" / "main.go"), ("text.go", include_str ".." / "readers" / "c" / "text.go"),
      ("go.mod", include_str ".." / "readers" / "show" / "c" / "go.mod")]
    ("go", ["build", "-o", "reader", "."]),
  ⟨"Lean", [".lean"], none⟩]

def shownLanguages : String := ", ".intercalate (showers.map (·.language))

def Shower.reads (s : Shower) (file : String) : Bool := s.endings.any (file.endsWith ·)

/-- A row of a reader (`readers/README.md`, What `mitos show` asks). -/
private def row (files : Array String) (l : String) : Except String (Decl ⊕ String) := do
  let file (n : String) : Except String String := match n.toNat?.bind (files[·]?) with
    | some f => .ok f
    | none => .error s!"a file that `mitos show` did not ask for: {l}"
  match l.splitOn "\t" with
  | ["unread", _, n, _, _, _] => return .inr (← file n)
  | [kind, name, n, first, last, broken] =>
    let file ← file n
    match kind, first.toNat?, last.toNat? with
    | "named", some first, some last => .ok (.inl { name, file, first, last, broken := broken.toNat? })
    | "inner", some first, some last => .ok (.inl { kind := .inner, name, file, first, last, broken := broken.toNat? })
    | "part", some first, some last => .ok (.inl { kind := .part, name, file, first, last, broken := broken.toNat? })
    | "unnamed", some first, some last => .ok (.inl { kind := .unnamed, name, file, first, last, broken := broken.toNat? })
    | _, _, _ => .error s!"a line that `mitos show` does not know: {l}"
  | _ => .error s!"a line that `mitos show` does not know: {l}"

/-- What was read, and why something was not. -/
structure Shown where
  decls : List Decl := []
  unread : List String := []

/-- With a word, a name that does not end with it can be left out. -/
private def Shower.decls (s : Shower) (root word : String) (files : List String) : IO Shown := do
  if files.isEmpty then return {}
  try
    match s.reader with
    | none =>
      let mut out : Shown := {}
      let mut all := #[]
      for f in files do
        match ← (IO.FS.readFile s!"{root}/{f}").toBaseIO with
        | .ok text => all := all ++ (LeanText.decls f text).filter fun d => d.broken.isSome || (plain d.name).endsWith word
        | .error e => out := { out with unread := out.unread ++ [s!"{f} cannot be read: {e}"] }
      return { out with decls := all.toList }
    | some r =>
      let version ← if r.compiled then sh "go" #["version"] root else pure ""
      let rows ← IO.ofExcept ((lines (← sh (← built r root version []).toString #[root, word] root (input := some ("\x00".intercalate files)))).mapM (row files.toArray))
      return { decls := rows.filterMap (·.getLeft?), unread := (rows.filterMap (·.getRight?)).map (· ++ " cannot be read") }
  catch e => return { unread := [s!"{many files.length "file"} of {s.language} {if files.length == 1 then "was" else "were"} not read: {((toString e).take 600).copy}"] }

/-- The declarations of these files, and if `inner` those inside of a function. -/
def declsOf (root : String) (files : List String) (word : String := "") (inner : Bool := false) : IO Shown := do
  let tasks ← showers.mapM fun s => IO.asTask (s.decls root word (files.filter s.reads))
  tasks.foldlM (init := {}) fun out t => do
    let one ← IO.ofExcept t.get
    return { decls := out.decls ++ one.decls.filter fun d => inner || d.kind != .inner, unread := out.unread ++ one.unread }

end Cli
