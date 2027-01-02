import Say
import Lex

/-!
# The files of a Lean project, and what Lake built from them

Each question to the disk is kept, and all other files go to the disk through this one. A path is from the root.
-/

set_option autoImplicit false

open Lean

/-- The questions of this run, for `mitos` to ask again before it uses what was found. -/
initialize asked : IO.Ref (List Ir.Question) ← IO.mkRef []

private def asks (q : Ir.Question) : IO Unit := asked.modify (q :: ·)

private def quiet {α : Type} (act : IO α) : IO (Option α) := try some <$> act catch _ => pure none

def bytesOf (root path : String) : IO (Option ByteArray) := do asks (.file path); quiet (IO.FS.readBinFile s!"{root}/{path}")

/-- The text of a file, or nothing if it is not there or no UTF-8. -/
def textOf (root path : String) : IO (Option String) := return (← bytesOf root path).bind String.fromUTF8?

def isThere (root path : String) : IO Bool := do asks (.there path); System.FilePath.pathExists s!"{root}/{path}"

/-- Whether a folder is there, also behind a link. -/
def isFolder (root path : String) : IO Bool := do asks (.there path); System.FilePath.isDir s!"{root}/{path}"

/-- Whether links lead to another place than the path says. -/
def isReal (root path : String) : IO Bool := do
  asks (.real path)
  let whole := if path == "." then root else s!"{root}/{path}"
  return (← quiet (IO.FS.realPath whole)).map toString == some whole

/-- What is in a folder, or nothing if it is none or a link. A file counts only if it is one of Lean. -/
def namesIn (root path : String) : IO (Option (List String)) := do
  let folder := System.FilePath.mk s!"{root}/{path}"
  unless (← folder.symlinkMetadata).type == .dir do return none
  asks (.folder path [".lean"])
  return some ((← folder.readDir).toList.map (·.fileName))

/-- What Git says of the repository. -/
def git (root : String) (args : Array String) : IO String := do
  asks (.command ("git" :: args.toList))
  let out ← IO.Process.output { cmd := "git", args, cwd := some root }
  if out.exitCode != 0 then throw (.userError s!"git: {out.stderr}")
  return out.stdout

/-- The files with one of these endings, also those that are not added yet. -/
def listed (root : String) (patterns : Array String) : IO (List String) := do
  let list ← git root (#["ls-files", "-z", "--cached", "--others", "--exclude-standard"] ++ patterns)
  return ((list.splitOn "\x00").filter (· != "")).eraseDups

/-- Those of these files that are there. They belong to a build that was asked for. -/
def there (files : List String) : IO (List System.FilePath) := (files.map System.FilePath.mk).filterM (·.pathExists)

/-- The root without links. `mitos` gives it, so it is no question. -/
def wholeOf (root : String) : IO String := return (← IO.FS.realPath root).toString

/-- The modules that are built below these folders, each with its file. Each file that matters is a question of its own. -/
partial def modulesIn (path : SearchPath) : IO (List (Name × System.FilePath)) := do
  let rec go (dir : System.FilePath) (m : Name) : IO (List (Name × System.FilePath)) := do
    unless ← dir.isDir do return []
    return (← (← dir.readDir).toList.mapM fun e => do
      if e.fileName.endsWith ".olean" then return [(m.str (e.fileName.dropEnd 6).copy, e.path)]
      if (e.fileName.splitOn ".").length > 1 then return []
      go e.path (m.str e.fileName)).flatten
  return (← path.mapM (go · .anonymous)).flatten

/-- Newer versions keep the code of a `module` in two files, and the second one cannot be read without the first. -/
def inTwo : Bool := (fromJson? (toJson #[#["a"]]) : Except String ImportArtifacts) matches .ok _

/-- The files with the code of a `module`, in their order, or `none` if one that has to be there is not. -/
def codeFiles (whole : String) : IO (Option (Array System.FilePath)) := do
  if !inTwo then return some (← there [whole ++ ".ir"]).toArray
  if (← there [whole ++ ".ir.sig"]).isEmpty then return none
  return some (← there [whole ++ ".ir.sig", whole ++ ".ir"]).toArray

/-- The files of each module that Lean would not find by itself, for its import. Lean goes by the first part of a name, and only to the first folder that
has it. A project can have `Lean.Mine`, and Lean's own folder has the rest of `Lean`. Of two files for one module the first one counts. -/
def hidden (path : SearchPath) (modules : List (Name × System.FilePath)) : IO (NameMap ImportArtifacts) := do
  let mut out : NameMap ImportArtifacts := {}
  let mut first : Std.HashMap Name System.FilePath := {}
  let mut seen : NameSet := {}
  for (m, file) in modules do
    if seen.contains m then continue
    seen := seen.insert m
    let r := m.getRoot
    let found ← match first[r]? with
      | some d => pure d
      | none => pure ((← path.findWithExt "olean" r).bind (·.parent) |>.getD "")
    first := first.insert r found
    if (found / System.FilePath.mk s!"{"/".intercalate (m.components.map (·.toString (escape := false)))}.olean") == file then continue
    let is (e : String) : IO (Array String) := return (← there [file.toString ++ e]).toArray.map (·.toString)
    let ir := ((← codeFiles (file.withExtension "").toString).getD #[]).map (·.toString)
    let oleans := #[file.toString] ++ (← is ".server") ++ (← is ".private")
    -- Versions of Lean differ in the form, and each one reads its own.
    let files := if inTwo then toJson #[oleans, ir] else toJson (#[file.toString] ++ ir ++ oleans.extract 1 oleans.size)
    out := out.insert m (← IO.ofExcept (fromJson? files))
  return out

/-! ## Which compiled file belongs to a source -/

/-- Lake's trace of a file: the path and the hash of the source that it was built from. -/
def traced (trace : Json) : Option (String × String) := do
  let inputs ← (trace.getObjVal? "inputs").toOption.bind (·.getArr?.toOption)
  inputs.findSome? fun i => do
    let .arr #[.str p, .str h] := i | none
    if p.endsWith ".lean" then some (p, h) else none

/-- The file that a trace is about. It has the whole path, and the build can come from a folder of another place. So this is the file
with this path, or else the one with the longest path that `path` ends with. -/
def builtFrom (root path : String) (files : List String) : Option String :=
  (files.find? fun f => s!"{root}/{f}" == path).orElse fun _ =>
    (files.filter fun f => path.endsWith s!"/{f}").foldl (init := none) fun best f => if best.any (·.length ≥ f.length) then best else some f

#guard builtFrom "/r" "/r/sub/Lone.lean" ["Lone.lean", "sub/Lone.lean"] == some "sub/Lone.lean"
#guard builtFrom "/r" "/r/sub/Lone.lean" ["Lone.lean"] == some "Lone.lean"
#guard builtFrom "/x/sub" "/x/sub/Lone.lean" ["sub/Lone.lean", "Lone.lean"] == some "Lone.lean"
#guard builtFrom "/r" "/ci/sub/Lone.lean" ["Lone.lean", "sub/Lone.lean"] == some "sub/Lone.lean"

/-- The compiled files that Lake made from `rel`, a path below its package. The source folder of a library is not
known, so each end of the path is tried, and the trace says whether it is the right one. `files` are all of the project. -/
def compiled (root package rel : String) (files : List String) : IO (Option (String × String)) := do
  let full := if package == "" then rel else s!"{package}/{rel}"
  let mut parts := rel.splitOn "/"
  while !parts.isEmpty do
    let base := s!"{if package == "" then "" else package ++ "/"}.lake/build/lib/lean/{((("/".intercalate parts).dropEnd 5).copy)}"
    if let some trace ← textOf root (base ++ ".trace") then
      if let some (p, h) := (Json.parse trace).toOption.bind traced then
        -- Nearly always it is this one, and then no other file has to be looked at.
        if p == s!"{root}/{full}" || builtFrom root p files == some full then return some (base, h)
    parts := parts.tail
  return none

/-- As Lake makes it: line ends do not count. -/
def textHash (text : String) : String :=
  let h := mixHash 1723 (hash (text.replace "\r\n" "\n"))
  let digits := String.ofList (Nat.toDigits 16 h.toNat)
  "".pushn '0' (16 - digits.length) ++ digits

/-- The nearest package that a file is in. `packages` has the nearest first. -/
def packageOf (packages : List String) (path : String) : Option String :=
  packages.find? fun p => p == "" || path.startsWith (p ++ "/")


/-! ## Which package can import from which -/

/-- A module as the path of its file has it, with `.` between the parts and without `«»`. -/
def plainName (m : Name) : String := m.toString (escape := false)

/-- What a file imports now, or `none` if that is not known. Lean does not compile a file with an error in its imports,
so such a file uses nothing. It does compile one with a byte in a comment that is no UTF-8. -/
def headerOf (root path : String) : IO (Option (Array Name)) := do
  let some bytes ← bytesOf root path | return none
  let file := s!"{root}/{path}"
  let text := (String.fromUTF8? bytes).getD (String.ofList (bytes.toList.map fun b => if b < 128 then Char.ofNat b.toNat else '?'))
  if let some h ← (some <$> parseImports' text file) <|> pure none then return some (h.imports.map (·.module))
  let (_, _, log) ← Parser.parseHeader (Parser.mkInputContext text file)
  return if log.hasErrors then some #[] else none

/-- A path from the folder `dir` of the repository, or `none` if it leaves the repository. -/
def inRepo (root dir path : String) : Option String := do
  let (dir, path) ← if path.startsWith "/" then (if path.startsWith (root ++ "/") then some ("", (path.drop root.length).copy) else none) else some (dir, path)
  let parts ← ((dir ++ "/" ++ path).splitOn "/").foldlM (init := []) fun (up : List String) x =>
    if x == "" || x == "." then some up else if x == ".." then (if up.isEmpty then none else some up.tail) else some (x :: up)
  return "/".intercalate parts.reverse

/-- What a package says about where its modules come from: whether it has a manifest, and folders of packages of this
repository. `none` if one thing in it is not understood. -/
def saysNeeds (env : Environment) (root : String) (packages : List String) (p : String) : IO (Option (Bool × List String)) := do
  let short (f : String) := if p == "" then f else s!"{p}/{f}"
  let read (f : String) : IO (Option String) := textOf root (short f)
  -- A link can lead to another folder than its name says.
  let real (d : String) : IO Bool := isReal root (if d == "" then "." else d)
  if ← isThere root (short ".lake/package-overrides.json") then return none
  let toml ← read "lakefile.toml"
  let lean := (← read "lakefile.lean").map (withoutComments env)
  if toml.isNone && lean.isNone then return none
  let text := toml.getD "" ++ "\n" ++ lean.getD ""
  let manifest ← read "lake-manifest.json"
  let mut out := []
  match manifest with
  | none =>
    -- Lake then goes by the lakefile, and only a path can be followed here.
    let count (t : String) := (text.splitOn t).length
    if lean.any (fun l => (l.splitOn "require").length > 1) || count "git" > 1 || count "path = \"" < count "[[require]]" then return none
  | some m =>
    let some entries := (Json.parse m).toOption.bind fun j => (j.getObjValAs? (Array Json) "packages").toOption | return none
    for e in entries do
      match (e.getObjValAs? String "type").toOption, (e.getObjValAs? String "dir").toOption with
      | some "path", some d =>
        let some d := inRepo root p d | return none
        unless packages.contains d && (← real d) do return none
        out := d :: out
      -- A folder in a clone, and the clone can be of this repository.
      | some "git", _ => if (e.getObjValAs? String "subDir").toOption.isSome then return none
      | _, _ => return none
  -- A manifest can be out of date, and `srcDir` can lead into another package. A path that is put together, such as
  -- `".." / "one"`, is not understood.
  if ((lean.getD "").splitOn "\"").zipIdx.any fun (t, i) => if i % 2 == 0 then t.contains '/' else t == ".." || t.contains '{' then return none
  if toml.any fun t => t.contains '\\' || (t.splitOn "\"\"\"").length > 1 || (t.splitOn "'''").length > 1 then return none
  for t in (text.split fun c => c == '"' || c == '\'').toList do
    let t := t.copy
    match inRepo root p t with
    | none => if t.startsWith "/" || t.startsWith ".." then return none
    | some d =>
      -- What Lake fetched is not of this repository.
      if t != "" && d != p && !(d.splitOn "/").contains ".lake" && (← isFolder root (if d == "" then "." else d)) then
        unless ← real d do return none
        let some q := packageOf packages (d ++ "/") | return none
        out := q :: packages.filter (·.startsWith (d ++ "/")) ++ out
  return some (manifest.isSome, out)

/-- The packages of this repository that each package can import from, itself included. A package that needs it counts
with all that it needs, and so does one around it, because Lake then goes by their manifest. A package without an entry
could import from each one. That is so if it has no manifest, and if any package is not understood, which could be the one
that needs it. -/
def neededBy (env : Environment) (root : String) (packages : List String) : IO (Std.HashMap String (List String)) := do
  let mut says : Std.HashMap String (Bool × List String) := {}
  for p in packages do
    let some x ← saysNeeds env root packages p | return {}
    says := says.insert p x
  let needs (p : String) : List String := (says.getD p (false, [])).2
  let all (next : String → List String) (start : List String) : List String := Id.run do
    let mut out := start
    let mut todo := start
    while !todo.isEmpty do
      todo := (todo.flatMap next).eraseDups.filter (!out.contains ·)
      out := out ++ todo
    return out
  return .ofList <| (packages.filter fun p => (says.getD p (false, [])).1).map fun p =>
    (p, all needs (all (fun p => packages.filter fun q => q == "" || p.startsWith (q ++ "/") || (needs q).contains p) [p]))

/-- The Lean files that Git ignores and that a file imports, such as generated code. What Lake fetched and another repository are not
looked at. -/
partial def ignored (root : String) (files : List String) : IO (List String) := do
  let list ← git root #["ls-files", "-z", "--others", "--ignored", "--exclude-standard", "--directory", "--", "*.lean"]
  let outside (f : String) : Bool := (f.splitOn "/").any [".lake", ".git", ".mitos", "node_modules"].contains
  let rec below (f : String) : IO (List String) := do
    if outside f then return []
    if let some names ← namesIn root f then
      if ← isThere root s!"{f}/.git" then return []
      return (← names.mapM fun n => below s!"{f}/{n}").flatten
    return if f.endsWith ".lean" then [f] else []
  let mut rest ← ((list.splitOn "\x00").filter fun f => f != "" && !outside f).flatMapM fun f => below (if f.endsWith "/" then (f.dropEnd 1).copy else f)
  let mut out := []
  let mut todo := files.filter (·.endsWith ".lean")
  while !rest.isEmpty && !todo.isEmpty do
    let headers ← todo.mapM fun f => headerOf root f
    let wanted := (headers.flatMap fun h => (h.getD #[]).toList).map fun m => "/" ++ "/".intercalate ((plainName m).splitOn ".") ++ ".lean"
    let (now, later) := rest.partition fun f => wanted.any fun w => ("/" ++ f).endsWith w
    (rest, todo, out) := (later, now, now ++ out)
  return out

/-! ## Which file imports which -/

/-- Which files each file imports, by their numbers. Two packages can have a module with one name, so its own package
comes first, and then the ones that it `needs`. If that does not settle it, each of them counts. `known` is the module of
a file that was read. The module of another file is some end of its path. -/
def importsOf (needs : Std.HashMap String (List String)) (files : Array (String × String × Option Name × Option (Array Name))) : Array (Array Nat) := Id.run do
  let mut byModule : Std.HashMap String (Array Nat) := {}
  for ((path, _, known, _), i) in files.zipIdx do
    match known with
    | some m => byModule := byModule.insert (plainName m) ((byModule.getD (plainName m) #[]).push i)
    | none => pure ()
    do
      let mut parts := ((path.dropEnd 5).copy).splitOn "/"
      while !parts.isEmpty do
        let m := ".".intercalate parts
        -- Another package can know a file by another name, if its `srcDir` is another folder.
        unless known.map plainName == some m do byModule := byModule.insert m ((byModule.getD m #[]).push i)
        parts := parts.tail
  return files.map fun (_, package, _, imports) => (imports.getD #[]).flatMap fun m =>
    let all := byModule.getD (plainName m) #[]
    let near := all.filter fun i => files[i]!.2.1 == package
    if near.any fun i => files[i]!.2.2.1 == some m then near else
      -- A folder of a package can be a package too, and the module is still found by its path.
      let path := "/".intercalate ((plainName m).splitOn ".") ++ ".lean"
      let near := all.filter fun i => (needs[package]?).any fun ps => ps.contains files[i]!.2.1 ||
        ps.any fun p => files[i]!.1 == (if p == "" then path else s!"{p}/{path}")
      if near.isEmpty then all else near

/-- What a file can reach through imports, itself included. -/
def reachOf (imports : Array (Array Nat)) (start : Nat) : Std.HashSet Nat := Id.run do
  let mut seen := (∅ : Std.HashSet Nat).insert start
  let mut todo := [start]
  for _ in [0:imports.size] do
    let i :: rest := todo | break
    todo := rest
    for j in imports[i]! do
      unless seen.contains j do
        seen := seen.insert j
        todo := j :: todo
  return seen

