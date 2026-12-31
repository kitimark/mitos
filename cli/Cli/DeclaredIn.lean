module

public import Cli.Declared
public import Cli.Reader

public section

/-!
# Who says where the declarations of a file are

A small program for each language, which only parses.
-/

namespace Cli
open Decl

/-- Who says where the declarations of some files are. -/
structure Shower where
  language : String
  endings : List String
  reader : Reader

private def shower (name language : String) (endings : List String) (tool : String × String) (compiled : Bool) (source : List (String × String))
    (build : String × List String) : Shower :=
  ⟨language, endings, { name, file := "", rels := [], tool := some tool, compiled, source, build }⟩

def showers : List Shower := [
  shower "show-go" "Go" [".go"] ("go", "version") true
    [("main.go", include_str ".." / "readers" / "show" / "main.go"), ("go.mod", include_str ".." / "readers" / "show" / "go.mod")]
    ("go", ["build", "-o", "reader", "."]),
  -- It is built like the reader for TypeScript, and gives the names that it gives.
  shower "show-ts" "TypeScript or JavaScript" [".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs"] ("node", "--version") false
    [("main.ts", include_str ".." / "readers" / "ts" / "show.ts"), ("start.sh", include_str ".." / "readers" / "ts" / "show.sh"),
      ("names.ts", include_str ".." / "readers" / "ts" / "names.ts"), ("tsconfig.json", include_str ".." / "readers" / "ts" / "tsconfig.json"),
      ("package.json", include_str ".." / "readers" / "ts" / "package.json"), ("package-lock.json", include_str ".." / "readers" / "ts" / "package-lock.json")]
    ("npm", ["run", "--silent", "build"])]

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
    let version ← if s.reader.compiled then sh "go" #["version"] root else pure ""
    let rows ← IO.ofExcept ((lines (← sh (← built s.reader root version []).toString #[root, word] root (input := some ("\x00".intercalate files)))).mapM (row files.toArray))
    return { decls := rows.filterMap (·.getLeft?), unread := (rows.filterMap (·.getRight?)).map (· ++ " cannot be read") }
  catch e => return { unread := [s!"{many files.length "file"} of {s.language} {if files.length == 1 then "was" else "were"} not read: {((toString e).take 600).copy}"] }

/-- The declarations of these files. -/
def declsOf (root : String) (files : List String) (word : String := "") : IO Shown := do
  let tasks ← showers.mapM fun s => IO.asTask (s.decls root word (files.filter s.reads))
  tasks.foldlM (init := {}) fun out t => do
    let one ← IO.ofExcept t.get
    return { decls := out.decls ++ one.decls, unread := out.unread ++ one.unread }

end Cli
