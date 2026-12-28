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

/-- Which files each file imports, by their numbers. Two packages can have a module with one name, so its own package
comes first. If that does not settle it, each of them counts. `known` is the module of a file that was read. The module
of another file is some end of its path. -/
def importsOf (files : Array (String × String × Option Name × Option (Array Name))) : Array (Array Nat) := Id.run do
  let mut byModule : Std.HashMap String (Array Nat) := {}
  for ((path, _, known, _), i) in files.zipIdx do
    match known with
    | some m => byModule := byModule.insert (toString m) ((byModule.getD (toString m) #[]).push i)
    | none =>
      let mut parts := ((path.dropEnd 5).copy).splitOn "/"
      while !parts.isEmpty do
        let m := ".".intercalate parts
        byModule := byModule.insert m ((byModule.getD m #[]).push i)
        parts := parts.tail
  return files.map fun (_, package, _, imports) => (imports.getD #[]).flatMap fun m =>
    let all := byModule.getD (toString m) #[]
    let near := all.filter fun i => files[i]!.2.1 == package
    if near.any fun i => files[i]!.2.2.1.isSome then near else all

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
  /-- What each part that declarations share uses itself. -/
  shared : Std.HashMap Name (List Name)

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
  let compiledImports := importsOf (reads.map fun r => (r.path, r.package, some r.index.module, some (r.mod.imports.map (·.module))))
  let mut own : Std.HashSet Name := {}
  let mut homes : Std.HashMap Name (Array Nat) := {}
  for (r, i) in reads.zipIdx do
    own := own.insertMany r.mod.constNames
    for n in r.mod.constNames do homes := homes.insert n ((homes.getD n #[]).push i)
  let shared := reads.foldl (init := (∅ : Std.HashMap Name (List Name))) fun m r => r.mod.constants.foldl (init := m) fun m c =>
    if !isShared c.name then m else
      m.insert c.name (c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]).toList
  return { reads, bad, nodes, compiledImports, own, homes, shared
           imports := importsOf nodes, old := oldOf reads compiledImports, known := writtenIn reads }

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
