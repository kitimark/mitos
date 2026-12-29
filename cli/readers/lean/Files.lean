import Lean

/-!
# The files of a Lean project, as Lean built them

This finds the compiled files of each source, says whether they are fresh, and which file can import which.
-/

set_option autoImplicit false

open Lean

/-- One Lean file of the project. `base` is its compiled files without their last extension. -/
structure Source where
  path : String
  base : Option String

structure Read where
  path : String
  package : String
  mod : ModuleData
  index : Server.Ilean
  /-- Why it is not to be trusted. -/
  old : Option String
  text : String
  /-- The hash of the text that it was built from. -/
  of : String

def run (root cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args, cwd := some root }
  if out.exitCode != 0 then throw (.userError s!"{cmd}: {out.stderr}")
  return out.stdout

/-- Lake's trace of a file: the path and the hash of the source that it was built from. -/
def traced (trace : Json) : Option (String × String) := do
  let inputs ← (trace.getObjVal? "inputs").toOption.bind (·.getArr?.toOption)
  inputs.findSome? fun i => do
    let .arr #[.str p, .str h] := i | none
    if p.endsWith ".lean" then some (p, h) else none

/-- The compiled files that Lake made from `rel`, a path below its package. The source folder of a library is not
known, so each end of the path is tried, and the trace says whether it is the right one. -/
def compiled (package rel : String) : IO (Option (String × String)) := do
  let mut parts := rel.splitOn "/"
  while !parts.isEmpty do
    let base := s!"{package}/.lake/build/lib/lean/{((("/".intercalate parts).dropEnd 5).copy)}"
    if ← System.FilePath.pathExists (base ++ ".trace") then
      if let some (p, h) := (Json.parse (← IO.FS.readFile (base ++ ".trace"))).toOption.bind traced then
        if p.endsWith ("/" ++ rel) then return some (base, h)
    parts := parts.tail
  return none

/-- As Lake makes it: line ends do not count. -/
def textHash (text : String) : String :=
  let h := mixHash 1723 (hash (text.replace "\r\n" "\n"))
  let digits := String.ofList (Nat.toDigits 16 h.toNat)
  "".pushn '0' (16 - digits.length) ++ digits

/-- Where Lean says that each name was written. Its own file format is read with its own types. -/
unsafe def rangesUnsafe (mod : ModuleData) : Array (Name × DeclarationRanges) :=
  let ext : MapDeclarationExtension DeclarationRanges := declRangeExt
  match mod.entries.find? (·.1 == ext.name) with
  | some (_, xs) => unsafeCast xs
  | none => #[]

/-- The theorems that hold by `rfl`. -/
unsafe def silentUnsafe (mod : ModuleData) : Array Name :=
  let ext : PersistentEnvExtension Name Name NameSet := defeqAttr.ext
  match mod.entries.find? (·.1 == ext.name) with
  | some (_, xs) => unsafeCast xs
  | none => #[]

@[implemented_by silentUnsafe] opaque silent (mod : ModuleData) : Array Name

@[implemented_by rangesUnsafe] opaque ranges (mod : ModuleData) : Array (Name × DeclarationRanges)

/-- The nearest package that a file is in. `packages` has the nearest first. -/
def packageOf (packages : List String) (path : String) : Option String :=
  packages.find? fun p => p == "" || path.startsWith (p ++ "/")

def load (root : String) (packages : List String) (path : String) : IO (Except String Read) := do
  let some package := packageOf packages path | return .error "is not built"
  let (dir, rel) := if package == "" then (root, path) else (s!"{root}/{package}", (path.drop (package.length + 1)).copy)
  let some (base, h) ← compiled dir rel | return .error "is not built"
  try
    let parts ← [".olean", ".olean.server", ".olean.private"].filterMapM fun e => do
      let f := System.FilePath.mk (base ++ e)
      return if ← f.pathExists then some f else none
    let mods ← readModuleDataParts parts.toArray
    let some mod := mods.back? | return .error "is not built"
    let index ← Server.Ilean.load (base ++ ".ilean")
    let text ← IO.FS.readFile s!"{root}/{path}"
    return .ok ⟨path, package, mod.1, index, if textHash text == h then none else some "changed since it was built", text, h⟩
  catch e => return .error s!"cannot be read: {((toString e).take 200).copy}"

/-- The names that a source writes down, with file and line. The rest is made by Lean. -/
abbrev Written := Std.HashMap Name (String × Nat)

/-- A name that Lean made belongs to the written one that it is under: `f.match_1` is a part of `f`. Lean can make such a
part private, also when `f` is not. -/
def Written.owner (k : Written) (n : Name) : Name :=
  ((up n).orElse fun _ => (privateToUserName? n).bind up).getD n
where
  up (m : Name) : Option Name :=
    if k.contains m then some m else match m with
      | .str p _ | .num p _ => up p
      | .anonymous => none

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

/-- A source without its comments, in the same lines. A comment leaves a space, and each `"` that is left starts or ends a
text. A name in `«»` can have any of these signs in it. -/
def bare (text : String) : String := Id.run do
  let cs := text.toList.toArray
  let at_ (i : Nat) := cs.getD i ' '
  let mut out : Array Char := #[]
  let mut depth := 0
  -- In a text: the number of `#` that end it, or none if a backslash can hide its end.
  let mut quoted : Option (Option Nat) := none
  let mut i := 0
  while i < cs.size do
    let c := at_ i
    let next := at_ (i + 1)
    let mut step := 1
    if c == '\n' then out := out.push c
    else if depth > 0 then
      if c == '-' && next == '/' then (depth, step) := (depth - 1, 2)
      else if c == '/' && next == '-' then (depth, step) := (depth + 1, 2)
    else match quoted with
      | some none =>
        if c == '\\' && next != '\n' then
          out := out.push ' '
          step := 2
        else
          out := out.push c
          if c == '"' then quoted := none
      | some (some n) =>
        if c == '"' then
          if (List.range n).all fun k => at_ (i + 1 + k) == '#' then
            out := out.push c
            quoted := none
            step := n + 1
        else out := out.push c
      | none =>
        if c == '«' then
          while i + step < cs.size && at_ (i + step) != '»' && at_ (i + step) != '\n' do step := step + 1
          out := out ++ (cs.extract i (i + step)).map fun c => if c == '"' then ' ' else c
        else if c == '/' && next == '-' then
          out := out.push ' '
          (depth, step) := (1, 2)
        else if c == '-' && next == '-' then
          while i + step < cs.size && at_ (i + step) != '\n' do step := step + 1
        else if c == '\'' && next == '"' && at_ (i + 2) == '\'' then step := 3
        else if c == '\'' && next == '\\' && at_ (i + 3) == '\'' then step := 4
        else
          out := out.push c
          if c == '"' then
            let mut n := 0
            while n < i && at_ (i - 1 - n) == '#' do n := n + 1
            let raw := i > n && at_ (i - 1 - n) == 'r' && !(i > n + 1 && ((at_ (i - 2 - n)).isAlphanum || at_ (i - 2 - n) == '_'))
            quoted := some (if raw then some n else none)
    i := i + step
  return String.ofList out.toList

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

/-- Which files each file imports, by their numbers. Two packages can have a module with one name, so its own package
comes first, and then the ones that it `needs`. If that does not settle it, each of them counts. `known` is the module of
a file that was read. The module of another file is some end of its path. -/
def importsOf (needs : Std.HashMap String (List String)) (files : Array (String × String × Option Name × Option (Array Name))) : Array (Array Nat) := Id.run do
  let mut byModule : Std.HashMap String (Array Nat) := {}
  for ((path, _, known, _), i) in files.zipIdx do
    match known with
    | some m => byModule := byModule.insert (toString m) ((byModule.getD (toString m) #[]).push i)
    | none => pure ()
    do
      let mut parts := ((path.dropEnd 5).copy).splitOn "/"
      while !parts.isEmpty do
        let m := ".".intercalate parts
        -- Another package can know a file by another name, if its `srcDir` is another folder.
        unless known.map toString == some m do byModule := byModule.insert m ((byModule.getD m #[]).push i)
        parts := parts.tail
  return files.map fun (_, package, _, imports) => (imports.getD #[]).flatMap fun m =>
    let all := byModule.getD (toString m) #[]
    let near := all.filter fun i => files[i]!.2.1 == package
    if near.any fun i => files[i]!.2.2.1 == some m then near else
      -- A folder of a package can be a package too, and the module is still found by its path.
      let path := "/".intercalate ((toString m).splitOn ".") ++ ".lean"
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

/-- The parts of each name in a command, without the dots. A text counts if one in the command has a `{`, because it can
have code in it, as in `s!"{x}"`. -/
def wordsOf (command : String) : List String :=
  let parts := (command.splitOn "\"").zipIdx
  let code := parts.any fun (t, i) => i % 2 == 1 && t.contains '{'
  let text := " ".intercalate ((parts.filter fun (_, i) => code || i % 2 == 0).map (·.1))
  -- `!` and `'` can be in a name and cannot start one: `!done` is `done` after a sign.
  ((text.split fun c => !isIdRest c).toList.map fun w => (w.dropWhile fun c => !isIdFirst c && !c.isDigit).copy).filter (· != "")

/-- Whether a source without its comments has an `example`, or a command such as `#guard`, at any place outside of a text.
`#[1]` is an array. -/
def checksOnly (source : String) : Bool :=
  let code := " ".intercalate (((source.splitOn "\"").zipIdx.filter (·.2 % 2 == 0)).map (·.1))
  (code.split fun c => !isIdRest c && c != '.').toList.any (·.copy == "example") ||
    ((code.splitOn "#").drop 1).any fun t => (t.take 1).copy.any Char.isAlpha

/-- Each command with the number of its first line. A line at the margin starts one. -/
def commandsOf (lines : Array String) : Array (Nat × String) := Id.run do
  let mut out := #[]
  let mut block := #[]
  let mut start := 1
  let mut quoted := false
  for (l, i) in (lines.push "end").zipIdx 1 do
    if (!l.isEmpty && !l.startsWith " " && !quoted) || i > lines.size then
      if !block.isEmpty then out := out.push (start, "\n".intercalate block.toList)
      block := #[]
      start := i
    block := block.push l
    if (l.splitOn "\"").length % 2 == 0 then quoted := !quoted
  return out

/-- What a declaration quotes: a name such as `` `f ``, or each word if it quotes a syntax, which can be anything. -/
def quotedIn (command : String) : List String :=
  let parts := command.splitOn "`"
  if (parts.drop 1).any (·.startsWith "(") || (command.splitOn "q(").length > 1 then wordsOf command
  else (parts.drop 1).flatMap fun t => wordsOf (t.takeWhile fun c => isIdRest c || c == '.').copy

/-- The words of the commands of a source. -/
def wordsIn (text : String) (which : String → Bool := fun _ => true) : List String :=
  (((commandsOf ((bare text).splitOn "\n").toArray).toList.map (·.2)).filter which).flatMap wordsOf

/-- The name that a line at the margin declares, if it does nothing for a source that does not name it. An instance and
a declaration with an attribute such as `simp` are not of this kind. -/
def quietly (line : String) : Option String :=
  match (line.splitOn " ").dropWhile ["private", "protected", "public", "noncomputable", "partial", "@[expose]", "@[inline]"].contains with
  | kind :: name :: _ => if ["def", "abbrev", "theorem", "lemma", "structure", "inductive"].contains kind
      then some (String.ofList (name.toList.takeWhile fun c => ![':', '(', '{', '['].contains c)) else none
  | _ => none

/-- Names that a source can use without writing them. The elaborator finds a name in three ways: the source writes it, it is
in the type or the value of a name that it has already found, or something was registered for it. This gives the third:

- an instance, a declaration with an attribute, and one that an `attribute` command names,
- what a macro, a notation or another command writes, and what is quoted for a tactic,
- a part of a declaration, such as a field. `{ s with x := 1 }` uses the other fields.

Each doubt counts as registered. -/
def registeredIn (r : Read) (all : Array (Name × DeclarationRanges)) : List Name × List String := Id.run do
  let lines := ((bare r.text).splitOn "\n").toArray
  let mut names := []
  let mut declares : Std.HashSet Nat := {}
  for (n, d) in all do
    let first := (List.range' d.range.pos.line (d.range.endPos.line + 1 - d.range.pos.line)).find? fun l => !(lines.getD (l - 1) "").trimAscii.isEmpty
    let line := lines.getD (first.getD 1 - 1) ""
    if let some l := first then declares := declares.insert l
    match quietly line with
    | some x =>
      let u := toString ((privateToUserName? n).getD n)
      unless u == x || u.endsWith ("." ++ x) do names := n :: names
    | none => names := n :: names
  -- What the other commands write, and what a declaration quotes.
  let mut words := []
  for (start, text) in commandsOf lines do
    let word := (((text.splitOn "\n").headD "").splitOn " ").headD ""
    if declares.contains start then words := quotedIn text ++ words
    else unless ["", "example", "instance", "open", "namespace", "section", "end", "variable", "universe", "import", "module",
        "public", "set_option", "export", "#guard", "#eval", "#check", "#print", "#reduce", "#synth", "#guard_msgs"].contains word do
      words := wordsOf text ++ words
  return (names, words)

/-- Lean keeps a `match`, a case split or a proof as a definition of its own, named after the first declaration that needs
it. Another one with the same `match` uses it again, and that is no use of the first. -/
def isShared : Name → Bool
  | .str _ s => ["match_", "_sparseCasesOn_", "_proof_"].any fun k => s.startsWith k && (s.drop k.length).all fun c => c.isDigit || c == '_'
  | _ => false

/-- All that was read, and which name is where. Each file has a number, and those that were read come first. -/
structure Project where
  reads : Array Read
  /-- Files that could not be read, and why. -/
  bad : Array (String × String)
  /-- The text of each of them. -/
  texts : Std.HashMap String String
  /-- Path, package, the module if it is known, and what it imports now. -/
  nodes : Array (String × String × Option Name × Option (Array Name))
  imports : Array (Array Nat)
  /-- What each file imported when it was built. -/
  compiledImports : Array (Array Nat)
  /-- Builds that are not to be trusted, with the changed file. -/
  old : Std.HashMap Nat String
  known : Written
  own : Std.HashSet Name
  /-- Two programs both have a `main`, and two packages can have more names in common. -/
  homes : Std.HashMap Name (Array Nat)
  /-- How many names look like this one in a source. Each file can have a private name of its own. -/
  alike : Std.HashMap Name Nat
  /-- What each part that declarations share uses itself. -/
  shared : Std.HashMap Name (List Name)
  /-- The written names by their last part. -/
  byLast : Std.HashMap String (List Name)
  /-- Names that a source can use without writing them. -/
  registered : Std.HashSet Name

/-- A build is as old as the oldest one that it rests on. -/
def oldOf (reads : Array Read) (compiledImports : Array (Array Nat)) : Std.HashMap Nat String := Id.run do
  let mut old : Std.HashMap Nat String := {}
  for (r, i) in reads.zipIdx do if r.old.isSome then old := old.insert i r.path
  let mut more := true
  while more do
    more := false
    for i in [0:reads.size] do
      unless old.contains i do
        if let some o := compiledImports[i]!.findSome? (old[·]?) then
          old := old.insert i o
          more := true
  return old

/-- The names that the sources write, without what Lean makes for a type. -/
def writtenIn (reads : Array Read) : Written := Id.run do
  let mut written : Written := {}
  for r in reads do
    let all := Std.HashMap.ofList (ranges r.mod).toList
    for (n, d) in all do
      -- What Lean makes for a type, such as `casesOn`, has the place of the type.
      let made := all[n.getPrefix]?.any fun p => p.range.pos == d.range.pos && p.range.endPos == d.range.endPos
      unless made do written := written.insert n (r.path, d.range.pos.line)
  return written

def Project.load (root : String) : IO Project := do
  let list ← run root "git" #["ls-files", "-z", "--cached", "--others", "--exclude-standard", "*.lean", "lakefile.toml", "*/lakefile.toml"]
  let files := ((list.splitOn "\x00").filter (· != "")).eraseDups
  let isLake (f : String) := f == "lakefile.toml" || f == "lakefile.lean" || f.endsWith "/lakefile.toml" || f.endsWith "/lakefile.lean"
  let folder (f : String) := "/".intercalate (f.splitOn "/").dropLast
  -- The nearest package comes first.
  let packages := ((files.filter isLake).map folder).eraseDups.mergeSort fun a b => a.length ≥ b.length
  let mut reads := #[]
  let mut bad := #[]
  for f in files do
    unless isLake f do
      match ← (_root_.load root packages f : IO _) with
      | .ok r => reads := reads.push r
      | .error e => bad := bad.push (f, e)
  let header (f : String) := headerOf s!"{root}/{f}"
  let package (f : String) := (packageOf packages f).getD ""
  let nodes := (← reads.mapM fun r => do
      let now ← if r.old.isNone then pure (some (r.mod.imports.map (·.module))) else header r.path
      return (r.path, r.package, some r.index.module, now)) ++
    (← bad.mapM fun (f, _) => return (f, package f, none, ← header f))
  let needs ← neededBy root packages
  let compiledImports := importsOf needs (reads.map fun r => (r.path, r.package, some r.index.module, some (r.mod.imports.map (·.module))))
  let mut own : Std.HashSet Name := {}
  let mut homes : Std.HashMap Name (Array Nat) := {}
  for (r, i) in reads.zipIdx do
    own := own.insertMany r.mod.constNames
    for n in r.mod.constNames do homes := homes.insert n ((homes.getD n #[]).push i)
  let shared := reads.foldl (init := (∅ : Std.HashMap Name (List Name))) fun m r => r.mod.constants.foldl (init := m) fun m c =>
    if !isShared c.name then m else
      m.insert c.name (c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]).toList
  let known := writtenIn reads
  let byLast := known.fold (init := (∅ : Std.HashMap String (List Name))) fun m n _ =>
    let x := ((n.components.getLast?.map toString).getD "")
    m.insert x (n :: m.getD x [])
  -- `wordsOf` cannot find a name in `«»`.
  let mut registered := Std.HashSet.ofList (known.toList.filterMap fun (n, _) => if (toString n).contains '«' then some n else none)
  for (r, i) in reads.zipIdx do
    let (names, words) := registeredIn r (ranges r.mod)
    registered := registered.insertMany names
    -- A command can only write what its file can import.
    let below := reachOf compiledImports i
    for w in Std.HashSet.ofList words do
      for n in byLast.getD w [] do
        if (homes.getD n #[]).any below.contains then registered := registered.insert n
  let texts ← bad.foldlM (init := (∅ : Std.HashMap String String)) fun m (f, _) => do
    match ← (IO.FS.readFile s!"{root}/{f}").toBaseIO with
    | .ok t => return m.insert f t
    | .error _ => return m
  let alike := homes.fold (init := (∅ : Std.HashMap Name Nat)) fun m n _ =>
    let u := (privateToUserName? n).getD n
    m.insert u (m.getD u 0 + 1)
  return { reads, bad, texts, nodes, compiledImports, own, homes, alike, shared, byLast, registered, known
           imports := importsOf needs nodes, old := oldOf reads compiledImports }

/-- Every file after what it imports. -/
def Project.ordered (p : Project) : Array (Read × Nat) := Id.run do
  let mut order := #[]
  let mut done : Std.HashSet Nat := {}
  let mut waiting := p.reads.zipIdx
  while !waiting.isEmpty do
    let (now, later) := waiting.partition fun (_, i) => p.compiledImports[i]!.all done.contains
    -- Imports cannot go in a circle. If they seem to, two packages have a module with one name.
    let (now, later) := if now.isEmpty then (later, #[]) else (now, later)
    order := order ++ now
    done := done.insertMany (now.map (·.2))
    waiting := later
  return order
