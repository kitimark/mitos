module

public import Cli.Commands.Options
public import Cli.Declared
public import Cli.Reader
import Cli.Code
import Cli.LeanText

public section

/-!
# `mitos show`

It needs no facts of a reader. Git finds the files with the word, their text is parsed as it is now, and nothing is kept.
-/

namespace Cli.Commands
open Decl

/-- Who says where the declarations of some files are. `none` is this program itself. -/
private structure Shower where
  language : String
  endings : List String
  reader : Option Reader

private def shower (name language : String) (endings : List String) (tool : String × String) (compiled : Bool) (source : List (String × String))
    (build : String × List String) : Shower :=
  ⟨language, endings, some { name, file := "", rels := [], tool := some tool, compiled, source, build }⟩

private def showers : List Shower := [
  shower "show-go" "Go" [".go"] ("go", "version") true
    [("main.go", include_str ".." / ".." / "readers" / "show" / "main.go"), ("go.mod", include_str ".." / ".." / "readers" / "show" / "go.mod")]
    ("go", ["build", "-o", "reader", "."]),
  -- It is built like the reader for TypeScript, and gives the names that it gives.
  shower "show-ts" "TypeScript or JavaScript" [".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs"] ("node", "--version") false
    [("main.ts", include_str ".." / ".." / "readers" / "ts" / "show.ts"), ("start.sh", include_str ".." / ".." / "readers" / "ts" / "show.sh"),
      ("names.ts", include_str ".." / ".." / "readers" / "ts" / "names.ts"), ("tsconfig.json", include_str ".." / ".." / "readers" / "ts" / "tsconfig.json"),
      ("package.json", include_str ".." / ".." / "readers" / "ts" / "package.json"), ("package-lock.json", include_str ".." / ".." / "readers" / "ts" / "package-lock.json")]
    ("npm", ["run", "--silent", "build"]),
  ⟨"Lean", [".lean"], none⟩]

private def languages : String := ", ".intercalate (showers.map (·.language))

private def Shower.reads (s : Shower) (file : String) : Bool := s.endings.any (file.endsWith ·)

/-- A row of a reader (`readers/README.md`, What `mitos show` asks). -/
private def row (l : String) : Except String (Decl ⊕ String) :=
  match l.splitOn "\t" with
  | ["unread", _, file, _, _, _] => .ok (.inr file)
  | [kind, name, file, first, last, broken] =>
    match kind, first.toNat?, last.toNat? with
    | "named", some first, some last => .ok (.inl { name, file, first, last, broken := broken.toNat? })
    | "part", some first, some last => .ok (.inl { kind := .part, name, file, first, last, broken := broken.toNat? })
    | "unnamed", some first, some last => .ok (.inl { kind := .unnamed, name, file, first, last, broken := broken.toNat? })
    | _, _, _ => .error s!"a line that `mitos show` does not know: {l}"
  | _ => .error s!"a line that `mitos show` does not know: {l}"

/-- What was read, and why something was not. -/
private structure Shown where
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
      let rows ← IO.ofExcept ((lines (← sh (← built r root version []).toString #[root, word] root (input := some ("\n".intercalate files ++ "\n")))).mapM row)
      return { decls := rows.filterMap (·.getLeft?), unread := (rows.filterMap (·.getRight?)).map (· ++ " cannot be read") }
  catch e => return { unread := [s!"{many files.length "file"} of {s.language} {if files.length == 1 then "was" else "were"} not read: {((toString e).take 600).copy}"] }

private def declsOf (root : String) (files : List String) (word : String := "") : IO Shown := do
  let tasks ← showers.mapM fun s => IO.asTask (s.decls root word (files.filter s.reads))
  tasks.foldlM (init := {}) fun out t => do
    let one ← IO.ofExcept t.get
    return { decls := out.decls ++ one.decls, unread := out.unread ++ one.unread }

/-- The files with this word that `show` can read, tracked or new. -/
private def withWord (root : String) (pattern : Bool) (word : String) : IO (List String) := do
  let ends := showers.flatMap (·.endings.map ("*" ++ ·))
  let out ← IO.Process.output { cmd := "git", cwd := some root, args := #["grep", "--untracked", "-IlzF"] ++ (if pattern then #[] else #["-w"]) ++ #["-e", word, "--"] ++ ends.toArray }
  -- Git ends with 1 if it found nothing.
  if out.exitCode > 1 then throw (.userError s!"git grep: {out.stderr.trimAscii}")
  return (out.stdout.splitOn "\x00").filter (· != "")

/-- `a.go:120`, also as `a.go:120:5` and `a.go:120-140`. -/
private def lineOf (asked : String) : Option (String × Nat) :=
  let number (s : String) := ((s.splitOn "-").headD "").toNat?
  match (asked.splitOn ":").reverse with
  | a :: b :: rest@(_ :: _) => match number b, number a with
    | some n, some _ => some (":".intercalate rest.reverse, n)
    | _, some n => some (":".intercalate (b :: rest).reverse, n)
    | _, _ => none
  | [a, file] => (number a).map (file, ·)
  | _ => none

#guard lineOf "a/b.go:12" == some ("a/b.go", 12) && lineOf "b.go:12:5" == some ("b.go", 12) && lineOf "b.go:12-20" == some ("b.go", 12)
#guard lineOf "b.go:Server.Get" == none && lineOf "Server.Get" == none

/-- A test has names of its own, and few questions are about them. -/
private def inTest (file : String) : Bool :=
  file.endsWith "_test.go" || ([".test.", ".spec."].any fun e => (((file.splitOn "/").getLastD "").splitOn e).length > 1) || (file.splitOn "/").contains "__tests__"

private def placeOf (d : Decl) : String := s!"{d.file}:{d.first}" ++ if d.last == d.first then "" else s!"-{d.last}"

private def list (ds : List Decl) (limit : Nat := 20) : List String :=
  (ds.take limit).map (fun d => s!"  {d.name}  {placeOf d}") ++ if ds.length > limit then [s!"  … and {ds.length - limit} more"] else []

/-- One question: what to show, and what to say before it. -/
private def atLine (root file : String) (line : Nat) : IO (List Decl × List String) := do
  let here := (← (fromRoot root file).toBaseIO).toOption.getD file
  let file ← if ← System.FilePath.pathExists s!"{root}/{here}" then pure here else
    match (← files root).filter (·.endsWith ("/" ++ clean file)) with
    | [f] => pure f
    | [] => throw (.userError s!"there is no file {file}")
    | fs => throw (.userError ("\n".intercalate (s!"{fs.length} files end with {file}. Which one?" :: (fs.take 20).map ("  " ++ ·))))
  unless showers.any (·.reads file) do throw (.userError s!"{file} is in no language that `mitos show` reads: {languages}")
  let all ← declsOf root [file]
  unless all.unread.isEmpty do throw (.userError ("\n".intercalate all.unread))
  if let some d := around all.decls line then return ([d], [])
  let count := ((← IO.FS.readFile s!"{root}/{file}").splitOn "\n").length
  if line > count then throw (.userError s!"{file} has {count} lines, and no line {line}")
  let next := (all.decls.filter fun d => d.kind != .part && d.first > line).minOn? (·.first)
  throw (.userError (s!"no declaration has line {line} of {file}" ++ match next with | some d => s!". The next one is {d.name}  {placeOf d}" | none => ""))

private def called (root asked : String) : IO (List Decl × List String) := do
  if (← (fromRoot root asked).toBaseIO).toOption.any (· != "") && (← System.FilePath.pathExists asked) then
    throw (.userError s!"{asked} is a file or a folder. Give a line of it, as in {asked}:120, or a name")
  let word := wordOf asked
  if word == "" then throw (.userError s!"{asked} is no name")
  let files ← withWord root (asked.contains '*') word
  let parts := ((withDots (tidy asked)).splitOn ".").filter (· != "")
  let owner := ".".intercalate parts.dropLast
  -- A type, a class or a namespace has its name in the same file, and a folder or a module in its path. Only a package at the root has it in neither.
  let near ← if owner == "" || asked.contains '*' then pure files else do
    let own := Std.HashSet.ofList (← withWord root false (wordOf owner))
    pure (files.filter fun f => !f.contains '/' || own.contains f || (f.splitOn (wordOf owner)).length > 1)
  let ends := if asked.contains '*' then "" else word
  let all ← declsOf root near ends
  let mods ← if !asked.contains '/' then pure [] else
    (lines (← sh "git" #["ls-files", "-co", "--exclude-standard", "--", "go.mod", "*/go.mod"] root)).filterMapM fun f =>
      return (((← (IO.FS.readFile s!"{root}/{f}").toBaseIO).toOption).bind modulePath).map (·, folderOf f)
  let own (ds : List Decl) := match ds.filter (!inTest ·.file) with | [] => ds | own => own
  let rs := readings mods asked
  let found := own (meant rs all.decls)
  let kinds := unique (found.map (·.name))
  let notes := all.unread.map ("? " ++ ·)
  -- A name can have several declarations: one for each system in Go, a type and a value in TypeScript.
  if kinds.length == 1 && found.length ≤ 4 then return (found, notes)
  if !found.isEmpty then throw (.userError ("\n".intercalate (s!"{found.length} declarations are named {asked}. Which one? Give more of its name, or its line." :: list found ++ notes)))
  -- A constructor of Lean or a function behind `where` has no place of its own here. It is in what it belongs to.
  if owner != "" then
    if let [d] := own (meant (readings mods owner) (← declsOf root (← withWord root (asked.contains '*') (wordOf owner)) (if asked.contains '*' then "" else wordOf owner)).decls) then
      let has := (d.text ((← IO.FS.readFile s!"{root}/{d.file}").splitOn "\n")).any (hasWord word ·.2)
      if has || d.file.endsWith ".lean" && word == "mk" then return ([d], s!"nothing is declared as {asked}. This is what it can be a part of:" :: notes)
  let all ← if near.length == files.length then pure all else declsOf root files ends
  let broken := unique (all.decls.filterMap fun d => d.broken.map fun n => s!"? {d.file} has a syntax error in line {n}, or a text that looks like one, so {asked} can be in it")
  let alike := own (all.decls.filter fun d => d.kind != .unnamed && lastPart (plain d.name) == word)
  let why := if files.isEmpty then [s!"No file here of {languages} has the word {word}."]
    else if !alike.isEmpty then "Named alike:" :: list alike 5
    else [s!"{many files.length "file"} {if files.length == 1 then "has" else "have"} the word {word}, and none declares it: {", ".intercalate (files.take 3)}{if files.length > 3 then ", …" else ""}"]
  throw (.userError ("\n".intercalate (s!"nothing is named {asked}" :: notes ++ broken ++ why)))

/-- More lines than this are cut. In Prometheus, raft, Renovate and zod one of 200 declarations is longer. -/
private def limit : Nat := 400

private def print (root : String) (all : Bool) (d : Decl) : IO String := do
  let ls := d.text ((← IO.FS.readFile s!"{root}/{d.file}").splitOn "\n")
  let (shown, left) := if all then (ls, 0) else cut limit ls
  let guess := match d.broken with
    | some n => [s!"? {d.file} has a syntax error in line {n}, or a text that looks like one, so these lines can be wrong"]
    | none => []
  return "\n".intercalate (s!"{d.name}  {placeOf d}" :: guess ++ shown.map (fun (i, l) => s!"{i}\t{l}") ++
    if left == 0 then [] else [s!"… {left} more lines, up to line {d.last}. --all shows them"])

def showNamed (args : List String) : IO UInt32 := do
  let o ← options ["--all"] args {}
  if o.names.isEmpty then throw (.userError "show takes a name, or a file with a line, as in a.go:120")
  let root ← root
  let mut (found, notes, lost) := ([], [], [])
  for asked in unique o.names do
    match ← (match lineOf asked with | some (f, n) => atLine root f n | none => called root asked).toBaseIO with
    | .ok (ds, more) => (found, notes) := (found ++ ds, notes ++ more)
    | .error e => lost := lost ++ [toString e]
  let limit := if o.all then (found.map (·.last)).foldl max 0 else limit
  let texts ← (once limit found).mapM (print root o.all)
  IO.println ("\n\n".intercalate ((if notes.isEmpty then [] else ["\n".intercalate (unique notes)]) ++ texts ++ lost))
  return if lost.isEmpty then 0 else 1

end Cli.Commands
