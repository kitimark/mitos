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
  /-- The text without its comments. -/
  code : String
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

/-- A source without its comments, with everything that is left at its place. Each `"` that is left starts or ends a text. A name
in `«»` can have any of these signs in it. The code in `s!"{x}"` is read as code. Without the `!` nothing says whether a text has code
in it. If a comment starts in a line behind such a text, it could be a part of a text, so its words stay. -/
def bare (text : String) : String := Id.run do
  let cs := text.toList.toArray
  let at_ (i : Nat) := cs.getD i ' '
  let mut out : Array Char := #[]
  let mut depth := 0
  -- In a text: the number of `#` that end it, or none if a backslash can hide its end. The second part says whether it has code.
  let mut quoted : Option (Option Nat × Bool) := none
  -- The texts around the code that is read, each with the brackets that are open in it.
  let mut around : List Nat := []
  let mut doubt := false
  let mut keep := false
  let mut i := 0
  while i < cs.size do
    let c := at_ i
    let next := at_ (i + 1)
    let mut step := 1
    -- What is left of the signs from `i` on. The rest of `step` is space.
    let mut left : Array Char := #[]
    if c == '\n' then
      left := #[c]
      if depth == 0 then (doubt, keep) := (false, false)
    else if depth > 0 then
      if c == '-' && next == '/' then (depth, step) := (depth - 1, 2)
      else if c == '/' && next == '-' then (depth, step) := (depth + 1, 2)
      else if keep && c != '"' then left := #[c]
    else match quoted with
      | some (none, code) =>
        if c == '\\' && next != '\n' then step := 2
        else if code && c == '{' then
          left := #[c]
          around := 0 :: around
          quoted := none
        else
          left := #[c]
          if c == '{' then doubt := true
          if c == '"' then quoted := none
      | some (some n, _) =>
        if c == '"' then
          if (List.range n).all fun k => at_ (i + 1 + k) == '#' then
            left := #[c]
            quoted := none
            step := n + 1
        else left := #[c]
      | none =>
        if c == '«' then
          while i + step < cs.size && at_ (i + step) != '»' && at_ (i + step) != '\n' do step := step + 1
          left := (cs.extract i (i + step)).map fun c => if c == '"' then ' ' else c
        else if c == '/' && next == '-' then
          (depth, step, keep) := (1, 2, doubt)
        else if c == '-' && next == '-' then
          while i + step < cs.size && at_ (i + step) != '\n' do step := step + 1
          if doubt then left := (cs.extract i (i + step)).map fun c => if c == '"' || c == '-' then ' ' else c
        else if c == '\'' && !(i > 0 && isIdRest (at_ (i - 1))) && (next == '\\' || at_ (i + 2) == '\'') then
          -- A letter such as `'{'` or `'\u{41}'`. In `f'` the sign is a part of the name.
          step := 3
          while i + step ≤ cs.size && step < 12 && at_ (i + step - 1) != '\'' do step := step + 1
        else
          left := #[c]
          match around with
          | open_ :: more =>
            if c == '{' then around := (open_ + 1) :: more
            if c == '}' then
              if open_ == 0 then
                around := more
                quoted := some (none, true)
              else around := (open_ - 1) :: more
          | [] => pure ()
          if c == '"' then
            let mut n := 0
            while n < i && at_ (i - 1 - n) == '#' do n := n + 1
            let raw := i > n && at_ (i - 1 - n) == 'r' && !(i > n + 1 && ((at_ (i - 2 - n)).isAlphanum || at_ (i - 2 - n) == '_'))
            quoted := some (if raw then some n else none, i > 1 && at_ (i - 1) == '!' && (at_ (i - 2)).isAlphanum)
    for c in left do out := out.push c
    for _ in [left.size:step] do out := out.push ' '
    i := i + step
  return String.ofList out.toList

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
    return .ok ⟨path, package, mod.1, index, if textHash text == h then none else some "changed since it was built", text, bare text, h⟩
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

/-- A command without its texts. If one of them has a `{`, all count, because it can have code in it, as in `s!"{x}"`. -/
def codeOf (command : String) : String :=
  let parts := (command.splitOn "\"").zipIdx
  let code := parts.any fun (t, i) => i % 2 == 1 && t.contains '{'
  " ".intercalate ((parts.filter fun (_, i) => code || i % 2 == 0).map (·.1))

/-- The parts of each name in a command, without the dots. -/
def wordsOf (command : String) : List String :=
  let text := codeOf command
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

/-- What a declaration quotes: a name such as `` `f ``, or each word of a syntax, which can be anything. -/
def quotedIn (command : String) : List String := Id.run do
  if !command.contains '`' && (command.splitOn "q(").length == 1 then return []
  -- With code in a text, all of it counts, and the quotes say where a text ends.
  let texts := (command.splitOn "\"").zipIdx.filter (·.2 % 2 == 1)
  let cs := ((if texts.any (·.1.contains '{') then command else codeOf command).replace "q(" "`(").toList.toArray
  let mut out := []
  for i in [0:cs.size] do
    if cs[i]! == '`' then
      let mut inside := ""
      if cs[i + 1]? == some '(' then
        -- Up to the bracket that ends it. One in a text does not count.
        let mut depth := 0
        let mut inText := false
        for j in [i + 1:cs.size] do
          let c := cs[j]!
          if c == '"' then inText := !inText
          if !inText then depth := if c == '(' then depth + 1 else if c == ')' then depth - 1 else depth
          inside := inside.push c
          if depth == 0 then break
      else
        for j in [i + 1:cs.size] do
          unless isIdRest cs[j]! || cs[j]! == '.' do break
          inside := inside.push cs[j]!
      out := wordsOf inside ++ out
  return out

/-- The words of the commands of a source. -/
def wordsIn (text : String) (which : String → Bool := fun _ => true) : List String :=
  (((commandsOf ((bare text).splitOn "\n").toArray).toList.map (·.2)).filter which).flatMap wordsOf

/-- The first word of a declaration behind its attributes and modifiers, such as `theorem`. -/
def keywordOf (text : String) : String := Id.run do
  let mut out := ""
  let mut depth := 0
  let mut before := ' '
  for c in text.toList do
    if depth > 0 then depth := if c == '[' then depth + 1 else if c == ']' then depth - 1 else depth
    else if c == '[' && before == '@' then (depth, out) := (1, (out.dropEnd 1).copy)
    else out := out.push c
    before := c
  let words := (out.split Char.isWhitespace).toList.map (·.copy)
  return (words.dropWhile ["", "private", "protected", "public", "meta", "noncomputable", "partial", "unsafe", "nonrec"].contains).headD ""

/-- The attributes in a list such as `simp, scoped grind =`, each with whether it is only for its own file. The ones in
`to_additive (attr := simp)` count too. -/
partial def attributesIn (list : String) : List (String × Bool) := Id.run do
  let mut items := []
  let mut item := ""
  let mut depth := 0
  for c in list.toList do
    if "([{".contains c then depth := depth + 1
    if ")]}".contains c then
      if depth == 0 then break
      depth := depth - 1
    if c == ',' && depth == 0 then (items, item) := (item :: items, "") else item := item.push c
  return (item :: items).flatMap fun a =>
    let inner := ((a.splitOn "attr").drop 1).flatMap fun t =>
      let t := t.trimAsciiStart.copy
      if t.startsWith ":=" then attributesIn (t.drop 2).copy else []
    let words := ((a.split Char.isWhitespace).toList.map (·.copy)).filter (· != "")
    let name := (words.dropWhile ["local", "scoped"].contains).headD ""
    -- `simp↓` and `grind!` are `simp` and `grind`.
    let short := String.ofList (name.toList.takeWhile fun c => !['!', '?', '↓', '↑', '←'].contains c)
    -- `grind norm` and others are kept elsewhere, and there can be new ones.
    let kind := ((words.dropWhile ["local", "scoped"].contains).drop 1).headD ""
    let short := if short == "grind" && (kind.take 1).copy.any Char.isAlpha && !["cases", "intro", "ext", "inj", "usr", "funCC"].contains kind
      then s!"grind {kind}" else short
    if name == "" then inner else (short, words.head? == some "local") :: inner

/-- Attributes for which the compiled files say when they act. `Project.patterns` reads that. -/
def recorded : List String := ["simp", "grind", "instance", "ext", "refl", "csimp"]

/-- Attributes that do nothing for a source that does not name the declaration. What `simps` and others make has a place inside
of the declaration, and an entry of its own if it is a `simp` theorem. -/
def idle : List String := ["inline", "always_inline", "macro_inline", "noinline", "specialize", "nospecialize", "inherit_doc", "deprecated",
  "expose", "no_expose", "reducible", "irreducible", "semireducible", "implicit_reducible", "instance_reducible", "nolint", "extern",
  "implemented_by", "never_extract", "pp_nodot", "coe", "simps", "to_additive", "mk_iff", "wikidata", "stacks"]

/-- Attributes of `idle` that make other declarations. -/
def makes : List String := ["simps", "to_additive"]

/-- The first words of commands that register no name. -/
def quietWords : List String := ["", "attribute", "example", "instance", "open", "namespace", "section", "end", "variable", "universe", "import",
  "module", "public", "noncomputable", "set_option", "omit", "include", "mutual", "termination_by", "decreasing_by", "grind_pattern", "#guard", "#eval",
  "#check", "#print", "#reduce", "#synth", "#guard_msgs", "#lint", "#lint-", "#grind_lint", "#adaptation_note"]

/-- What is left of the lines without the declarations at the `places`, everything at its place. It is what the other commands write. -/
def withoutDeclarations (lines : Array String) (places : List DeclarationRange) : Array String := Id.run do
  let mut out := lines
  for d in places do
    for l in [d.pos.line:d.endPos.line + 1] do
      if let some t := out[l - 1]? then
        if !(l > d.pos.line && l < d.endPos.line) || t != "" then
          let cs := t.toList
          let from_ := if l == d.pos.line then d.pos.column else 0
          let to := if l == d.endPos.line then d.endPos.column else cs.length
          out := out.set! (l - 1) (String.ofList (cs.take from_ ++ List.replicate (min to cs.length - from_) ' ' ++ cs.drop (max from_ to)))
  return out

/-- The commands that are no declaration, by the first line of each: those at the margin, and what is left next to a declaration or in its
lines. -/
def otherCommands (lines : Array String) (places : List DeclarationRange) : List (Nat × String) :=
  let rest := withoutDeclarations lines places
  let isBlank (t : String) : Bool := t.trimAscii.isEmpty
  (commandsOf lines).toList.flatMap fun (start, text) =>
    let left := (List.range (text.splitOn "\n").length).map fun k => (start + k, rest.getD (start + k - 1) "")
    match left with
    | [] => []
    | (l, first) :: more =>
      -- If a declaration starts the block, each line behind it can be another command.
      if isBlank first || first.startsWith " " then left.filter (!isBlank ·.2)
      else [(l, "\n".intercalate (first :: more.map (·.2)))]

/-- The parts of a command that can start another one: its lines, and what stands behind `open A in`. -/
def startsIn (command : String) : List String :=
  (command.splitOn "\n").flatMap fun l => l :: (l.splitOn " in ").drop 1

def firstWord (text : String) : String := (text.trimAscii.copy.split Char.isWhitespace).toList.head?.elim "" (·.copy)

/-- Commands that others can stand in. -/
def containers : List String := ["namespace", "section", "end", "public", "noncomputable", "mutual", "open", "set_option", "omit", "include"]

/-- The words of commands that can register a name for Lean, such as `attribute` or `notation`. -/
def loudWords (lines : Array String) (places : List DeclarationRange) : List String :=
  let loud (text : String) : List String := if quietWords.contains (firstWord text) then [] else wordsOf text
  -- An `attribute` can stand below a declaration too.
  let attributes := (commandsOf lines).toList.flatMap fun (_, text) => ((text.splitOn "attribute").drop 1).flatMap fun t =>
    let silent := ((t.trimAsciiStart.dropPrefix? "[").map fun t => attributesIn t.copy).all (·.all fun (a, own) =>
      own || a.startsWith "-" || recorded.contains a || idle.contains a && !makes.contains a)
    if silent then [] else wordsOf t
  attributes ++ (otherCommands lines places).flatMap fun (_, text) =>
    if containers.contains (firstWord text) then (startsIn text).flatMap loud else loud text

/-- Whether something in a command is checked by Lean and leaves nothing behind. A name in one of the quiet words other than these is
all that it uses. -/
def forgets (command : String) : Bool :=
  let words (l : String) : List String := ((l.split Char.isWhitespace).toList.map (·.copy)).filter (· != "")
  let benign := ["", "open", "attribute", "export", "universe", "namespace", "section", "end", "deriving", "include", "omit",
    "import", "public", "private", "meta", "noncomputable", "module", "set_option", "mutual"]
  let first := firstWord command
  -- `universe u variable (x : Nat)` is two commands.
  let starts (w : String) : Bool := ["variable", "example", "run_cmd", "run_meta", "run_elab", "initialize"].contains w || w.startsWith "#"
  !benign.contains first || (words command).any starts || containers.contains first && Id.run do
    -- A line with more space in front belongs to the command above it, but not to a container such as `namespace A`.
    let mut above : Option Nat := none
    for l in command.splitOn "\n" do
      let indent := (l.toList.takeWhile (· == ' ')).length
      let l := l.trimAscii.copy
      if l == "" then continue
      let own := firstWord l
      let isOwn := above.all (indent ≤ ·)
      if isOwn then
        if !benign.contains own then return true
        above := if containers.contains own then none else some indent
      if (l.splitOn " in ").length > 1 then return true
      -- `section variable (x : Nat)`, and `open A run_meta f`. A namespace starts with a big letter, as a rule.
      if own == "open" && ((words l).drop 1).any fun w => (w.take 1).copy.any Char.isLower && !["in", "scoped", "hiding", "renaming", "only"].contains w then return true
    return false

/-- Tactics that try each theorem, also one that nothing registered. -/
def searches (text : String) : Bool :=
  (wordsOf text).any ["exact?", "apply?", "rw?", "rewrites?", "try?", "hint", "suggestions", "observe?", "rw_search", "propose"].contains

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
  /-- Names that a command which is no declaration writes, so that it could register them. -/
  loud : Std.HashSet Name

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

def Project.load (root : String) : IO Project := do
  let list ← run root "git" #["ls-files", "-z", "--cached", "--others", "--exclude-standard", "*.lean", "lakefile.toml", "*/lakefile.toml"]
  let files := ((list.splitOn "\x00").filter (· != "")).eraseDups
  let files := files ++ (← ignored root files)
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
  let mut loud := Std.HashSet.ofList (known.toList.filterMap fun (n, _) => if (toString n).contains '«' then some n else none)
  for (r, i) in reads.zipIdx do
    let lines := (r.code.splitOn "\n").toArray
    let words := loudWords lines ((ranges r.mod).toList.map (·.2.range))
    -- A command can only write what its file can import.
    let below := reachOf compiledImports i
    for w in Std.HashSet.ofList words do
      for n in byLast.getD w [] do
        if (homes.getD n #[]).any below.contains then loud := loud.insert n
  let texts ← bad.foldlM (init := (∅ : Std.HashMap String String)) fun m (f, _) => do
    match ← (IO.FS.readFile s!"{root}/{f}").toBaseIO with
    | .ok t => return m.insert f t
    | .error _ => return m
  let alike := homes.fold (init := (∅ : Std.HashMap Name Nat)) fun m n _ =>
    let u := (privateToUserName? n).getD n
    m.insert u (m.getD u 0 + 1)
  return { reads, bad, texts, nodes, compiledImports, own, homes, alike, shared, byLast, loud, known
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

/-! ## When a name acts in a source that does not write it

The elaborator finds a name in three ways: the source writes it, it is in the type or the value of a name that it has already
found, or something was registered for it. The links have the first two. This is about the third. An instance `BEq Foo` can act
only in a source that gets to `Foo`, and a `simp` theorem about `f` only in one that gets to `f`. Each doubt counts as "it can
always act". -/

unsafe def entriesUnsafe {α β σ : Type} (ext : PersistentEnvExtension α β σ) (mod : ModuleData) : Array α :=
  match mod.entries.find? (·.1 == ext.name) with
  | some (_, xs) => unsafeCast xs
  | none => #[]

/-- What a file has registered with `ext`. The type of the entries is the one of the extension. -/
@[implemented_by entriesUnsafe] opaque entries {α β σ : Type} (ext : PersistentEnvExtension α β σ) (mod : ModuleData) : Array α

def scopedEntries {α β σ : Type} (ext : ScopedEnvExtension α β σ) (mod : ModuleData) : Array α :=
  (entries ext.ext mod).map fun | .global e | .scoped _ e => e

/-- The arguments of a class that a goal has to give. Lean looks for an instance also if another one is not known. -/
def inputsOf (type : Expr) (outs : Array Nat) : List Nat := Id.run do
  let mut t := type
  let mut i := 0
  let mut out := []
  while t.isForall do
    unless outs.contains i || t.bindingDomain!.isOutParam || t.bindingDomain!.isSemiOutParam || t.bindingInfo!.isInstImplicit do out := i :: out
    (t, i) := (t.bindingBody!, i + 1)
  return out

/-- The classes of Lean itself with these arguments, taken from the Lean that builds the reader. -/
elab "classesOfLean" : term => do
  let env ← getEnv
  let lines := env.constants.fold (init := []) fun out n c =>
    if isClass env n then s!"{n} {" ".intercalate ((inputsOf c.type ((getOutParamPositions? env n).getD #[])).map toString)}" :: out else out
  return mkStrLit ("\n".intercalate lines)

def classesOfLeanText : String := classesOfLean

/-- The constants in a key of Lean's search tree, one list for each argument at its top, and what stands behind it. -/
partial def argumentsIn (keys : List Meta.DiscrTree.Key) : Option (List (List Name) × List Meta.DiscrTree.Key) := do
  let k :: rest := keys | none
  let mut rest := rest
  let mut out := #[]
  for _ in [0:k.arity] do
    let (args, more) ← argumentsIn rest
    out := out.push (constantsIn (rest.take (rest.length - more.length)) ++ args.flatten)
    rest := more
  return (out.toList, rest)
where
  constantsIn (keys : List Meta.DiscrTree.Key) : List Name := keys.filterMap fun
    | .const n _ | .proj n _ _ => some n
    | _ => none

structure Acts where
  /-- What a source has to get to before the name acts. One of the lists is enough. -/
  needs : Std.HashMap Name (List (List Name)) := {}
  /-- Those that can always act, and the others by the first name that they need. This is `needs` in another order. -/
  always : List Name := []
  first : Std.HashMap Name (List (Name × List Name)) := {}
  /-- Those that only act in their own file. -/
  local_ : Std.HashSet Name := {}
  /-- What a name has in its type and its value. -/
  has : Std.HashMap Name (List Name) := {}
  /-- The names that it quotes. If Lean runs it, a source can get these. -/
  quotes : Std.HashMap Name (List Name) := {}
  /-- The names that it only writes, such as the right side of a `notation`. This works as `quotes` does. -/
  writes : Std.HashMap Name (List Name) := {}
  /-- The theorems for `grind`. -/
  grind : List Name := []
  /-- Those that have an attribute or are an instance. -/
  noted : Std.HashSet Name := {}
  /-- What Lean runs and never puts into a term, such as a macro. -/
  runs : Std.HashSet Name := {}

/-- What the compiled files say of `simp` theorems, instances and others: the kind of each entry, and the names of this project in the
pattern that has to be there before Lean takes one. -/
def Project.patterns (p : Project) : Std.HashMap Name (List (String × List Name)) := Id.run do
  let mine (ns : List Name) : List Name := ((ns.filter p.own.contains).map p.known.owner).eraseDups
  let names := argumentsIn.constantsIn
  let heads (hs : List HeadIndex) : List Name := hs.filterMap fun | .const n | .proj n _ => some n | _ => none
  let mut inputs := Std.HashMap.ofList ((classesOfLeanText.splitOn "\n").map fun l =>
    let words := l.splitOn " "
    ((words.headD "").toName, words.tail.filterMap (·.toNat?)))
  for r in p.reads do
    for c in entries classExtension r.mod do
      if let some x := r.mod.constants.find? (·.name == c.name) then inputs := inputs.insert c.name (inputsOf x.type c.outParams)
  let mut found := #[]
  -- Without this check of Lean, an instance can ask for another one before its type is known.
  let anyOrder := p.reads.any fun r => (r.code.splitOn "checkSynthOrder").length > 1
  for r in p.reads do
    for e in scopedEntries Meta.instanceExtension r.mod do
      if let some n := e.globalName? then
        let key := e.keys.toList
        found := if anyOrder then found.push (n, "instance", []) else found ++ match (argumentsIn.constantsIn (key.take 1)).head?, argumentsIn key with
          | some c, some (args, []) => match inputs[c]? with
            | some is => #[(n, "instance", c :: is.flatMap fun i => args.getD i [])]
            -- The class is of a library. One of its arguments is an input, and this does not know which.
            | none => if args.isEmpty then #[(n, "instance", [])] else (args.map fun ns => (n, "instance", ns)).toArray
          | _, _ => #[(n, "instance", [])]
    -- It can give a type to a number or another term that has none.
    for e in entries Meta.defaultInstanceExtension r.mod do found := found.push (e.instanceName, "default_instance", [])
    for e in scopedEntries Meta.simpExtension r.mod do
      match e with
      | .thm t => if let .decl n .. := t.origin then found := found.push (n, "simp", names t.keys.toList)
      | .toUnfold n | .toUnfoldThms n _ => found := found.push (n, "simp", [n])
    for e in scopedEntries Meta.Grind.grindExt r.mod do
      match e with
      | .ematch t => if let .decl n := t.origin then found := found.push (n, "grind", heads t.symbols)
      | .inj t => if let .decl n := t.origin then found := found.push (n, "grind", heads t.symbols)
      | .cases n _ => found := found.push (n, "grind", [n])
      | .ext n | .funCC n => found := found.push (n, "grind", [])
    for e in scopedEntries Compiler.CSimp.ext r.mod do found := found.push (e.thmName, "csimp", [e.fromDeclName])
    for e in scopedEntries Meta.Ext.extExtension r.mod do found := found.push (e.declName, "ext", names e.keys.toList)
    for (n, keys) in scopedEntries Meta.Rfl.reflExt r.mod do found := found.push (n, "refl", names keys.toList)
  return found.foldl (init := {}) fun m (n, kind, ns) => let n := p.known.owner n; m.insert n ((kind, mine ns) :: m.getD n [])

/-- A name that Lean makes for itself, such as `f.match_1`. Nobody writes one. -/
def isInternal (n : Name) : Bool :=
  n.hasMacroScopes || ((toString n).splitOn "_@").length > 1 || up n
where
  up : Name → Bool
    | .str p s => (Name.str p s).isInternalDetail || up p
    | .num p i => (Name.num p i).isInternalDetail || up p
    | .anonymous => false

/-- What a name is under: `a.b` and `a` for `a.b.c`. -/
def above : Name → List Name
  | .str p _ | .num p _ => if p == .anonymous then [] else p :: above p
  | .anonymous => []

/-- What Lean runs. A value of one of these types is in a term only if something names it. -/
def isRun (type : Expr) : Bool := Id.run do
  let mut t := type
  while t.isForall do t := t.bindingBody!
  let .const n _ := t.getAppFn | return false
  return [``Macro, ``MacroM, ``ParserDescr, ``TrailingParserDescr, ``Parser.Parser, ``Parser.TrailingParser, ``Elab.Command.CommandElab,
    ``Elab.Command.CommandElabM, ``Elab.Term.TermElab, ``Elab.Term.TermElabM, ``Elab.Tactic.Tactic, ``Elab.Tactic.TacticM, ``MetaM, ``CoreM,
    ``AttrM, ``IO, ``EIO, ``BaseIO].contains n

/-- The tactic of a default, such as `f._auto_1`. -/
def isDefault : Name → Bool
  | .str p x => x.startsWith "_auto" || isDefault p
  | .num p _ => isDefault p
  | .anonymous => false

/-- An instance of `ToExpr` or `Quote`. -/
def gives (type : Expr) : Bool := Id.run do
  let mut t := type
  while t.isForall do t := t.bindingBody!
  return t.getAppFn.isConstOf ``ToExpr || t.getAppFn.isConstOf ``Quote

def Project.acts (p : Project) : Acts := Id.run do
  let patterns := p.patterns
  let plain (n : Name) : Name := (privateToUserName? n).getD n
  let mut a : Acts := { needs := patterns.map fun _ ps => ps.map (·.2) }
  for r in p.reads do
    for e in scopedEntries Meta.Grind.grindExt r.mod do
      match e with
      | .ematch t => if let .decl n := t.origin then a := { a with grind := p.known.owner n :: a.grind }
      | .inj t => if let .decl n := t.origin then a := { a with grind := p.known.owner n :: a.grind }
      | .cases n _ | .ext n | .funCC n => a := { a with grind := p.known.owner n :: a.grind }
  for (r, i) in p.reads.zipIdx do
    let below := reachOf p.compiledImports i
    let lines := (r.code.splitOn "\n").toArray
    let spans := (ranges r.mod).filter fun (n, _) => p.known.contains n
    let types := r.mod.constants.foldl (init := (∅ : Std.HashSet Name)) fun s c => if c matches .inductInfo _ then s.insert c.name else s
    let mut defaults : Std.HashSet Name := {}
    -- An argument with a default can stand there too.
    let variables := ((commandsOf lines).toList.map (·.2)).filter fun t => (t.splitOn "variable").length > 1
    for c in r.mod.constants do
      let n := p.known.owner c.name
      let value := match c with
        -- Nothing looks into a proof.
        | .thmInfo _ => #[]
        | .inductInfo v => v.ctors.toArray
        | c => ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      a := { a with has := a.has.insert n ((((c.type.getUsedConstants ++ value).toList.filter p.own.contains).map p.known.owner).foldl (fun l x => if x == n || l.contains x then l else x :: l) (a.has.getD n [])) }
      if isRun c.type then a := { a with runs := a.runs.insert c.name }
      -- `toExpr` of a value gives a term with its type, and `quote` a syntax.
      if gives c.type then a := { a with quotes := a.quotes.insert n (((c.type.getUsedConstants.toList.filter p.own.contains).map p.known.owner) ++ a.quotes.getD n []) }
      -- The tactic in `(h : a = b := by simp [f])` runs where the argument is left out.
      if (c.name :: c.type.getUsedConstants.toList).any isDefault then defaults := defaults.insert n
      -- It has no place, so nothing says what it is. What Lean makes for itself, such as `f.match_1`, acts only with `f`, but the
      -- first file that needs `f.eq_1` of a library has it for all.
      unless p.known.contains n || isInternal c.name && (above n).any p.own.contains do a := { a with needs := a.needs.insert n [[]] }
    let texts := spans.map fun (n, d) =>
      let ls := lines.extract (d.range.pos.line - 1) d.range.endPos.line
      -- Two commands can stand in one line. What an attribute or a `deriving` makes has only a few signs of its own, and then the
      -- whole line says more.
      let own := if ls.size == 0 then "" else
        let ls := ls.set! (ls.size - 1) (String.ofList (ls[ls.size - 1]!.toList.take d.range.endPos.column))
        "\n".intercalate (ls.set! 0 (String.ofList (ls[0]!.toList.drop d.range.pos.column))).toList
      let isInside := spans.any fun (m, outer) => outer.range.pos.lt d.range.pos && !outer.range.endPos.lt d.range.endPos && m != n
      let text := if isInside then "\n".intercalate ls.toList else own
      (n, d.range, text, (text.splitOn "@[").tail.flatMap attributesIn)
    for (n, range, text, attributes) in texts do
      let isPart := types.contains n.getPrefix && texts.any fun (m, outer, _) => m == n.getPrefix && !range.pos.lt outer.pos && !outer.endPos.lt range.endPos
      let around := (texts.filter fun (m, outer, _) => outer.pos.lt range.pos && !outer.endPos.lt range.endPos && m != n).toList
      let outer := if isPart then [n.getPrefix] else around.filterMap fun (m, _, _, as) =>
        if (plain m).isPrefixOf (plain n) || as.any fun (x, _) => makes.contains x then some m else none
      -- What `to_additive (attr := simp)` makes has these attributes too, and its place has only a part of the text.
      let written := attributes.length
      let attributes := attributes ++ around.flatMap fun (_, _, _, as) => if as.any fun (x, _) => makes.contains x then as else []
      let unknown := attributes.any fun (x, _) => !recorded.contains x && !idle.contains x
      let isPlain := ["def", "abbrev", "theorem", "lemma", "structure", "class", "inductive", "coinductive", "axiom", "opaque", "alias", "deriving", "let"].contains (keywordOf text) ||
        -- An attribute has made it, and its place is the one of the attribute.
        !attributes.isEmpty && keywordOf text == ""
      let always := p.loud.contains n || unknown ||
        -- An attribute that should have an entry, and one that is only for its own file has none.
        (attributes.zipIdx.any fun ((x, own), k) => recorded.contains x && x != "ext" && if own || k ≥ written then !patterns.contains n && !isPart
          else !(patterns.getD n []).any (·.1 == x) && !(isPart && !patterns.contains n)) ||
        !patterns.contains n && outer.isEmpty && !isPlain
      if attributes.any (fun (x, _) => !idle.contains x) || patterns.contains n && !isPart && !types.contains n || keywordOf text == "instance" then
        a := { a with noted := a.noted.insert n }
      -- Nothing but what stands behind `local` makes it act.
      if !patterns.contains n && !p.loud.contains n && outer.isEmpty && (p.homes.getD n #[]).size == 1 && (attributes.any (·.2) || text.startsWith "local ") &&
        attributes.all fun (x, own) => own || idle.contains x then a := { a with local_ := a.local_.insert n }
      -- A field, a constructor and a helper such as `f.go` act where the declaration around them is.
      let more := if always then [[]] else outer.map ([·])
      unless more.isEmpty do a := { a with needs := a.needs.insert n (more ++ a.needs.getD n []) }
      let words := if defaults.contains n then wordsOf text ++ variables.flatMap wordsOf else quotedIn text ++ (if attributes.any (·.1 == "to_additive") then (text.splitOn "@[").tail.flatMap fun t => wordsOf (t.takeWhile (· != ']')).copy else [])
      let quotes := (Std.HashSet.ofList words).toList.flatMap fun w => (p.byLast.getD w []).filter fun m => (p.homes.getD m #[]).any below.contains
      unless quotes.isEmpty do a := { a with quotes := a.quotes.insert n (quotes ++ a.quotes.getD n []) }
    -- What a declaration only writes, such as the right side of a `notation`, is in the index and not in the compiled files.
    let strings := r.mod.constNames.foldl (init := (∅ : Std.HashMap String Name)) fun m n => m.insert (toString n) n
    for (c, info) in r.index.references do
      if let .const _ x := c then
        let x := x.toName
        if p.own.contains x then for use in info.usages do
          if let some d := use.parentDecl?.bind (strings[·]?) then
            let (n, x) := (p.known.owner d, p.known.owner x)
            unless n == x || (a.has.getD n []).contains x || (a.writes.getD n []).contains x do
              a := { a with writes := a.writes.insert n (x :: a.writes.getD n []) }
  for n in p.loud do a := { a with needs := a.needs.insert n [[]] }
  for (n, needs) in a.needs do
    if needs.contains [] then a := { a with always := n :: a.always }
    else for need in needs.eraseDups do if let x :: xs := need then a := { a with first := a.first.insert x ((n, xs) :: a.first.getD x []) }
  return a

/-- Names that some source can use without writing them. -/
def Acts.registered (a : Acts) : Std.HashSet Name :=
  let s := a.quotes.fold (init := .ofList (a.needs.toList.map (·.1))) fun s _ ns => s.insertMany ns
  a.writes.fold (init := s) fun s n ns => if a.runs.contains n then s.insertMany ns else s

/-- What a command uses that looks at many declarations: `#grind_lint` tries each theorem for `grind`, and `#lint` looks at its
own file, or at more with `in`. The second part says that it can be each registered name. -/
def Project.lints (p : Project) (a : Acts) (i : Nat) (commands : List String) : List Name × Bool := Id.run do
  let mut names := []
  let mut all := false
  for c in commands do
    let words := wordsOf c
    if words.contains "grind_lint" then names := a.grind ++ names
    if words.contains "lint" then
      if words.contains "in" then all := true
      names := (a.needs.toList.map (·.1)).filter (fun n => (p.homes.getD n #[]).contains i) ++ names
  return (names, all)

/-- The names that act in a source which writes the names `start` and uses `more`, in the file `i`. It `can` only use what it imports. -/
def Project.acting (p : Project) (a : Acts) (i : Nat) (can : Name → Bool) (start : List Name) (more : List Name := []) : List Name := Id.run do
  let here (n : Name) : Bool := can n && (!a.local_.contains n || (p.homes.getD n #[]).contains i)
  let mut acting : Std.HashSet Name := .ofList (more.filter can)
  -- What can be in a term of the source, and what can run while Lean reads it.
  let mut terms : Std.HashSet Name := {}
  let mut ran : Std.HashSet Name := {}
  -- Those that have one of their names, by the next one that they need.
  let mut later : Std.HashMap Name (List (Name × List Name)) := {}
  let mut todo := (start ++ more).map (·, true)
  for n in a.always do
    if here n then
      acting := acting.insert n
      todo := (n, !a.runs.contains n) :: todo
  while !todo.isEmpty do
    let (n, isTerm) :: rest := todo | break
    todo := rest
    if ran.contains n && (!isTerm || terms.contains n) || !can n then continue
    unless ran.contains n do
      ran := ran.insert n
      for q in a.quotes.getD n [] ++ a.writes.getD n [] do
        if can q then
          acting := acting.insert q
          todo := (q, true) :: todo
      unless isTerm do todo := (a.has.getD n []).foldl (fun t x => (x, false) :: t) todo
    if isTerm then
      terms := terms.insert n
      todo := (a.has.getD n []).foldl (fun t x => (x, true) :: t) todo
      for (m, others) in later.getD n [] ++ a.first.getD n [] do
        match others.dropWhile terms.contains with
        | [] =>
          if !acting.contains m && here m then
            acting := acting.insert m
            todo := (m, true) :: todo
        | x :: xs => later := later.insert x ((m, xs) :: later.getD x [])
  return acting.toList

/-! ## What Lean unfolds in a declaration

Lean takes an instance and then unfolds it, so nothing in the compiled declaration names it. That is so for a coercion, and for an
instance that is copied to another type. But for its command `shake`, Lean writes down the module of each one that it unfolds. -/

unsafe def unfoldedFromUnsafe (mod : ModuleData) : Array Name :=
  match mod.entries.find? fun e => e.1.components.getLast? == some `extraModUses with
  | some (_, xs) => (unsafeCast xs : Array ExtraModUse).map (·.module)
  | none => #[]

/-- The other modules that a file has taken something from that can be missing in it. -/
@[implemented_by unfoldedFromUnsafe] opaque unfoldedFrom (mod : ModuleData) : Array Name

/-- The classes whose instances Lean always unfolds. -/
def coercions : List Name := [``Coe, ``CoeTC, ``CoeOut, ``CoeOTC, ``CoeHead, ``CoeHTC, ``CoeTail, ``CoeHTCT, ``CoeDep, ``CoeT, ``CoeFun, ``CoeSort,
  ``MonadLift, ``MonadLiftT]

/-- The names of a project that Lean can take without a trace in the term. -/
structure Unfolds where
  /-- Coercions, also those of a class that has one as its parent. -/
  coercions : Std.HashSet Name := {}
  /-- All instances. `deriving` and `inferInstanceAs` can copy each of them. -/
  instances : Std.HashSet Name := {}
  /-- For a coercion, the names that are left of it in a term, also those of a library. -/
  left : Std.HashMap Name (List Name) := {}
  /-- Those that a coercion can ask for and not use, as in `instance [Tag α] : Coe α String := ⟨fun _ => "a"⟩`. -/
  asked : Std.HashSet Name := {}
  /-- Each `unif_hint`. Lean does not write down that it took one. -/
  hints : List Name := []
  /-- Instances for one file or section. No compiled file has them. By the file, each with whether it is a coercion. -/
  locals : Std.HashMap Nat (List (Name × Bool)) := {}

/-- What a type says at its end, such as the class of an instance. -/
def endOf (type : Expr) : Option Name := Id.run do
  let mut t := type
  while t.isForall do t := t.bindingBody!
  return t.getAppFn.constName?

/-- What is left of a coercion in a term: the constants in the function that it is, or nothing if that is not known. The types of its
arguments are gone, as `Foo` in `⟨fun (x : Foo) => x.n⟩`. -/
def leftOf (value : Expr) : List Name := Id.run do
  let mut v := value
  while v.isLambda do v := v.bindingBody!
  unless v.getAppFn.isConst && v.getAppNumArgs > 0 do return []
  let .str _ "mk" := v.getAppFn.constName! | return []
  let mut f := v.appArg!
  while f.isLambda do f := f.bindingBody!
  if (f.find? (·.isProj)).isSome then return []
  return f.getUsedConstants.toList

/-- The classes that an instance asks for and that its value does not use. -/
def unusedIn (type value : Expr) : List Name := Id.run do
  let mut t := type
  let mut v := value
  let mut out := []
  while t.isForall do
    let .lam _ _ body _ := v | break
    if t.bindingInfo!.isInstImplicit && !body.hasLooseBVar 0 then out := (endOf t.bindingDomain!).toList ++ out
    (t, v) := (t.bindingBody!, body)
  return out

def Project.unfolds (p : Project) : Unfolds := Id.run do
  let mut classes : Std.HashSet Name := .ofList _root_.coercions
  let mut all : Array (Name × Name) := #[]
  for r in p.reads do
    for e in scopedEntries Meta.instanceExtension r.mod do
      if let some n := e.globalName? then
        if let some c := (argumentsIn.constantsIn (e.keys.toList.take 1)).head? then all := all.push (n, c)
        else all := all.push (n, .anonymous)
  -- `class A extends Coe B C` has the coercion in its instances.
  let mut more := true
  while more do
    more := false
    for (n, c) in all do
      if classes.contains c && !classes.contains n.getPrefix && all.any (·.2 == n.getPrefix) then
        classes := classes.insert n.getPrefix
        more := true
  -- Lean makes some for each type, such as `Foo._sizeOf_inst`. Those are a part of the type.
  let own := all.filter fun (n, _) => p.known.owner n == n
  let isCoercion (c : Name) : Bool := classes.contains c || c == .anonymous
  let mut out : Unfolds := { coercions := .ofArray ((own.filter fun (_, c) => isCoercion c).map (·.1)), instances := .ofArray (own.map (·.1)) }
  let mut asked : Std.HashSet Name := {}
  let mut premises : Std.HashMap Name (List Name) := {}
  for (r, i) in p.reads.zipIdx do
    let lines := (r.code.splitOn "\n").toArray
    let ends := Std.HashMap.ofList (r.mod.constants.toList.map fun c => (c.name, (endOf c.type).getD .anonymous))
    for c in r.mod.constants do
      if out.instances.contains c.name then
        let value := (c.value? (allowOpaque := true)).getD c.type
        if out.coercions.contains c.name then
          asked := asked.insertMany (unusedIn c.type value)
          out := { out with left := out.left.insert c.name (leftOf value) }
        premises := premises.insert (ends.getD c.name .anonymous) (unusedIn c.type value ++ premises.getD (ends.getD c.name .anonymous) [])
    let mut here := []
    if (r.code.splitOn "local").length > 1 || (r.code.splitOn "unif").length > 1 then
      for (n, d) in ranges r.mod do
        let text := "\n".intercalate (lines.extract (d.range.pos.line - 1) d.range.endPos.line).toList
        if (text.splitOn "unif_hint").length > 1 || (text.splitOn "unification_hint").length > 1 then out := { out with hints := n :: out.hints }
        let attributes := (text.splitOn "@[").tail.flatMap attributesIn
        if attributes.contains ("instance", true) || (text.splitOn "local instance").length > 1 then
          if p.known.contains n then here := (n, isCoercion (ends.getD n .anonymous)) :: here
      -- `attribute [local instance] f`, for a name of any file.
      let below := reachOf p.compiledImports i
      for t in (r.code.splitOn "attribute").tail do
        let t := t.trimAsciiStart.copy
        if t.startsWith "[" && (attributesIn (t.drop 1).copy).contains ("instance", true) then
          -- Up to `in`, or to the next line at the margin.
          let ls := ("]".intercalate ((t.splitOn "]").tail)).splitOn "\n"
          let own := "\n".intercalate (ls.headD "" :: ls.tail.takeWhile (·.startsWith " "))
          for w in wordsOf ((own.splitOn " in").headD "") do
            for n in p.byLast.getD w [] do
              for h in p.homes.getD n #[] do
                if below.contains h then
                  let c := (p.reads[h]?).bind fun r => (r.mod.constants.find? (·.name == n)).bind fun c => endOf c.type
                  if c.isSome then here := (n, isCoercion (c.getD .anonymous)) :: here
    unless here.isEmpty do out := { out with locals := out.locals.insert i here.eraseDups }
  -- What is asked for can ask for more.
  let mut todo := asked.toList
  while !todo.isEmpty do
    let c :: rest := todo | break
    todo := rest
    for q in premises.getD c [] do
      unless asked.contains q do
        asked := asked.insert q
        todo := q :: todo
  return { out with asked := .ofArray ((own.filter fun (_, c) => asked.contains c).map (·.1)) }
