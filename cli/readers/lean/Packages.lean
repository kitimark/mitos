import Built

/-! # The Lake packages of a repository, and which can import from which -/

set_option autoImplicit false

open Lean

/-- A module as the path of its file has it, with `.` between the parts and without `«»`. -/
def plainName (m : Name) : String := m.toString (escape := false)

/-- What a file imports now, or `none` if that is not known. Lean does not compile a file with an error in its imports,
so such a file uses nothing. It does compile one with a byte in a comment that is no UTF-8. -/
def headerOf (file : String) : IO (Option (Array Name)) := do
  let some bytes ← (some <$> IO.FS.readBinFile file) <|> pure none | return none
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
def saysNeeds (root : String) (packages : List String) (p : String) : IO (Option (Bool × List String)) := do
  let dir := if p == "" then root else s!"{root}/{p}"
  let read (f : String) : IO (Option String) := do return (← (IO.FS.readFile s!"{dir}/{f}").toBaseIO).toOption
  -- A link can lead to another folder than its name says.
  let real (d : String) : IO Bool := do
    let f := if d == "" then root else s!"{root}/{d}"
    return ((← (IO.FS.realPath f).toBaseIO).toOption.map toString) == some f
  if ← System.FilePath.pathExists s!"{dir}/.lake/package-overrides.json" then return none
  let toml ← read "lakefile.toml"
  let lean := (← read "lakefile.lean").map bare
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
      if t != "" && d != p && !(d.splitOn "/").contains ".lake" && (← System.FilePath.isDir (if d == "" then root else s!"{root}/{d}")) then
        unless ← real d do return none
        let some q := packageOf packages (d ++ "/") | return none
        out := q :: packages.filter (·.startsWith (d ++ "/")) ++ out
  return some (manifest.isSome, out)

/-- The packages of this repository that each package can import from, itself included. A package that needs it counts
with all that it needs, and so does one around it, because Lake then goes by their manifest. A package without an entry
could import from each one. That is so if it has no manifest, and if any package is not understood, which could be the one
that needs it. -/
def neededBy (root : String) (packages : List String) : IO (Std.HashMap String (List String)) := do
  let mut says : Std.HashMap String (Bool × List String) := {}
  for p in packages do
    let some x ← saysNeeds root packages p | return {}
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
  let list ← run root "git" #["ls-files", "-z", "--others", "--ignored", "--exclude-standard", "--directory"]
  let outside (f : String) : Bool := (f.splitOn "/").any [".lake", ".git", "node_modules"].contains
  let rec below (f : String) : IO (List String) := do
    if outside f || (← System.FilePath.pathExists s!"{root}/{f}/.git") then return []
    let real := System.FilePath.mk s!"{root}/{f}"
    if (← real.symlinkMetadata).type == .dir then
      return (← (← real.readDir).toList.mapM fun e => below s!"{f}/{e.fileName}").flatten
    return if f.endsWith ".lean" then [f] else []
  let mut rest ← ((list.splitOn "\x00").filter fun f => f != "" && !outside f).flatMapM fun f => below (if f.endsWith "/" then (f.dropEnd 1).copy else f)
  let mut out := []
  let mut todo := files.filter (·.endsWith ".lean")
  while !rest.isEmpty && !todo.isEmpty do
    let headers ← todo.mapM fun f => headerOf s!"{root}/{f}"
    let wanted := (headers.flatMap fun h => (h.getD #[]).toList).map fun m => "/" ++ "/".intercalate ((plainName m).splitOn ".") ++ ".lean"
    let (now, later) := rest.partition fun f => wanted.any fun w => ("/" ++ f).endsWith w
    (rest, todo, out) := (later, now, now ++ out)
  return out
