import Lean

/-!
# What the compiled files of a Lean project say about who uses what

The compiled files (`.olean`) have every name in every type, value and proof, also those that a tactic put there. The
index (`.ilean`) has the names that the source writes, also those that the compiled files do not keep. A file without a
fresh build of either is a hole.

`mitos` builds this with the Lean of the project, because another Lean cannot read its compiled files.

This prints one line of JSON for each link, hole and name, as every reader does.
-/

open Lean

/-- One Lean file of the project. `base` is its compiled files without their last extension. -/
structure Source where
  path : String
  base : Option String

structure Read where
  path : String
  mod : ModuleData
  index : Server.Ilean
  /-- Why it is not to be trusted. -/
  old : Option String
  text : String
  /-- The hash of the text that it was built from. -/
  of : String

def rels : List String := ["states", "computes", "proves", "names"]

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

def load (root : String) (packages : List String) (path : String) : IO (Except String Read) := do
  let some package := packages.find? fun p => p == "" || path.startsWith (p ++ "/") | return .error "is not built"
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
    return .ok ⟨path, mod.1, index, if textHash text == h then none else some "changed since it was built", text, h⟩
  catch e => return .error s!"cannot be read: {((toString e).take 200).copy}"

/-- A command that Lean checks and forgets, such as `example` or `#guard`, by the line that it starts at. A name in
one of the others is all that it uses, or it makes a declaration that is kept. -/
def forgets (line : String) : Bool :=
  let word := ((line.splitOn " ").headD "")
  (line.splitOn " in").length > 1 ||
    !["open", "variable", "attribute", "export", "universe", "namespace", "section", "end", "deriving", "include", "omit",
      "import", "public", "private", "meta", "noncomputable", "module", "set_option"].contains word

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

/-- A private name is only unique together with its module. -/
def shown (n : Name) : String :=
  match privateToUserName? n, privatePrefix? n with
  | some u, some p => s!"{(privateModule p)}/{u}"
  | _, _ => toString n
where
  privateModule : Name → Name
    | .num p _ => privateModule p
    | .str (.str .anonymous "_private") s => .mkSimple s
    | .str p s => if p == .anonymous then (if s == "_private" then .anonymous else .mkSimple s) else .str (privateModule p) s
    | .anonymous => .anonymous

def say (fields : List (String × Json)) : IO Unit := do
  (← IO.getStdout).putStrLn (Json.mkObj (("unit", "lean") :: fields)).compress

def main (args : List String) : IO Unit := do
  let root := args.headD "."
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
      match ← (load root packages f : IO _) with
      | .ok r => reads := reads.push r
      | .error e => bad := bad.push (f, e)
  -- A build is as old as the oldest one that it rests on.
  let mut old : Std.HashMap Name String := {}
  for r in reads do if r.old.isSome then old := old.insert r.index.module r.path
  let mut more := true
  while more do
    more := false
    for r in reads do
      unless old.contains r.index.module do
        if let some i := r.mod.imports.find? (old.contains ·.module) then
          old := old.insert r.index.module old[i.module]!
          more := true
  let mut written : Written := {}
  let mut own : Std.HashSet Name := {}
  for r in reads do
    own := own.insertMany r.mod.constNames
    let all := Std.HashMap.ofList (ranges r.mod).toList
    for (n, d) in all do
      -- What Lean makes for a type, such as `casesOn`, has the place of the type.
      let made := all[n.getPrefix]?.any fun p => p.range.pos == d.range.pos && p.range.endPos == d.range.endPos
      unless made do written := written.insert n (r.path, d.range.pos.line)
  let known := written
  for rel in rels do say [("rel", rel), ("read", true)]
  -- A file that imports nothing of what was read cannot use it. Its own names are still not known.
  let modules := reads.foldl (init := (∅ : Std.HashSet Name)) fun s r => s.insert r.index.module
  let headers ← bad.mapM fun (f, _) => do
    try return some ((← parseImports' (← IO.FS.readFile s!"{root}/{f}") f).imports.map (·.module)) catch _ => return none
  let mut near : Std.HashSet String := {}
  more := true
  while more do
    more := false
    for ((f, _), header) in bad.zip headers do
      unless near.contains f do
        let reaches (m : Name) := modules.contains m ||
          near.any fun g => ("/" ++ g).endsWith ("/" ++ "/".intercalate ((toString m).splitOn ".") ++ ".lean")
        if header.all (·.any reaches) then
          near := near.insert f
          more := true
  for (f, e) in bad do
    for rel in rels do
      say ([("rel", (rel : Json)), ("from", (f : Json)), ("hole", s!"{f} {e}")] ++ if near.contains f then [] else [("to", (f : Json))])
  -- Every module comes after what it imports.
  let mut order := #[]
  let mut done : Std.HashSet Name := {}
  let mut waiting := reads
  while !waiting.isEmpty do
    let (now, later) := waiting.partition fun r => r.mod.imports.all fun i => !modules.contains i.module || done.contains i.module
    -- Imports cannot go in a circle. If they seem to, two packages have a module with one name.
    let (now, later) := if now.isEmpty then (later, #[]) else (now, later)
    order := order ++ now
    done := now.foldl (fun s r => s.insert r.index.module) done
    waiting := later
  let mut byRfl : Std.HashSet Name := {}
  let mut hushed : Array (Name × Array Name) := #[]
  let mut reach : Std.HashMap Name (Std.HashSet Name) := {}
  for r in order do
    let place (src : Name) (line : Option Nat) : String :=
      match line, written[src]? with
      | some l, _ => s!"{r.path}:{l}"
      | none, some (p, l) => s!"{p}:{l}"
      | none, none => r.path
    let named := r.mod.constNames.foldl (init := (∅ : Std.HashSet Name)) fun s n => s.insert (known.owner n)
    let spans := Std.HashMap.ofList (ranges r.mod).toList
    for n in named do
      say ([("rel", ("states" : Json)), ("name", (shown n : Json))] ++ match spans[n]? with
        | some d => [("file", (r.path : Json)), ("of", (r.of : Json)), ("first", (d.range.pos.line : Json)), ("last", (d.range.endPos.line : Json))]
        | none => [])
    if let some o := old[r.index.module]? then
      let why := if o == r.path then s!"{o} changed since it was built" else s!"{r.path} was built before {o} changed"
      for rel in rels do
        say [("rel", rel), ("from", r.path), ("hole", why)]
        for n in named do say [("rel", rel), ("from", shown n), ("hole", why)]
    -- Where the source writes a name, by the declaration that it is in.
    let strings := r.mod.constNames.foldl (init := (∅ : Std.HashMap String Name)) fun m n => m.insert (toString n) n
    let mut at_ : Std.HashMap (Name × String) Nat := {}
    let mut loose := #[]
    let lines := (r.text.splitOn "\n").toArray
    let mut hidden := lines.any fun l => l.startsWith "example" || l.startsWith "#"
    let whole := (ranges r.mod).map fun (_, d) => (d.range.pos.line, d.range.endPos.line)
    for (i, info) in r.index.references do
      if let .const _ n := i then
        for u in info.usages do
          match u.parentDecl?.bind (strings[·]?) with
          | some p =>
            let k := (known.owner p, n)
            unless at_.contains k do at_ := at_.insert k (u.startPosLine + 1)
          | none =>
            let line := u.startPosLine + 1
            unless hidden || whole.any fun (a, b) => a ≤ line && line ≤ b do
              let mut i := u.startPosLine
              while i > 0 && (lines[i]!.isEmpty || lines[i]!.startsWith " ") do i := i - 1
              hidden := forgets lines[i]!
            loose := loose.push (n, u.startPosLine + 1)
    -- `simp` leaves no trace of a theorem that holds by `rfl`. Who can use one is known: whoever has a proof and imports it.
    let all := Std.HashMap.ofList (ranges r.mod).toList
    let textOf (n : Name) : String := match all[n]? with
      | some d => "\n".intercalate (lines.extract (d.range.pos.line - 1) d.range.endPos.line).toList
      | none => ""
    let has (s part : String) := (s.splitOn part).length > 1
    let mine := silent r.mod
    byRfl := byRfl.insertMany mine
    -- `attribute [simp]` can also name one from another file.
    let quiet := (mine.filter fun n => written.contains n && has (textOf n) "simp") ++
      ((loose.map (·.1.toName)).filter fun n => written.contains n && byRfl.contains n)
    if !quiet.isEmpty then hushed := hushed.push (r.index.module, quiet)
    let proofs := r.mod.constants.foldl (init := (∅ : Std.HashSet Name)) fun s c =>
      -- Lean makes equations such as `f.eq_1` without a tactic, and `f._proof_1` from a proof inside of `f`.
      if c matches .thmInfo _ && (known.owner c.name == c.name || has (toString c.name) "._proof_") then s.insert (known.owner c.name) else s
    let provers := (named.filter fun n => proofs.contains n || has (textOf n) "by").toList
    let below := r.mod.imports.foldl (init := (∅ : Std.HashSet Name).insert r.index.module) fun s i =>
      (reach.getD i.module ∅).fold (·.insert ·) s
    reach := reach.insert r.index.module below
    for (m, quiet) in hushed do
      if below.contains m then
        for n in quiet do for x in provers do
          if x != n then say [("rel", "proves"), ("from", shown x), ("to", shown n),
            ("hole", s!"{shown n} is a simp theorem that holds by rfl, and simp leaves no trace of it")]
    if hidden then
      for rel in rels do
        say [("rel", rel), ("from", r.path), ("hole", s!"{r.path} has an example or a command, and what it uses without a name is not kept")]
    let mut seen : Std.HashSet (Name × Name) := {}
    let mut linked : Std.HashSet (Name × Name × String) := {}
    for c in r.mod.constants do
      let src := known.owner c.name
      let uses := (c.type.getUsedConstants.toList.map ("states", ·)) ++ match c with
        | .thmInfo v => v.value.getUsedConstants.toList.map ("proves", ·)
        | .defnInfo v => v.value.getUsedConstants.toList.map ("computes", ·)
        | .opaqueInfo v => v.value.getUsedConstants.toList.map ("computes", ·)
        | .inductInfo v => v.ctors.map ("states", ·)
        | _ => []
      for (rel, d) in uses do
        if own.contains d then
          let dst := known.owner d
          if dst != src && !linked.contains (src, dst, rel) then
            linked := linked.insert (src, dst, rel)
            seen := seen.insert (src, dst)
            let l := at_[(src, toString d)]?.orElse fun _ => at_[(src, toString dst)]?
            say [("rel", rel), ("from", shown src), ("to", shown dst), ("at", place src l)]
    -- What the source names and the compiled files do not keep.
    for ((src, d), l) in at_ do
      let dn := d.toName
      if own.contains dn then
        let dst := known.owner dn
        if dst != src && !seen.contains (src, dst) then
          seen := seen.insert (src, dst)
          say [("rel", "names"), ("from", shown src), ("to", shown dst), ("at", s!"{r.path}:{l}")]
    let mut once : Std.HashSet Name := {}
    for (d, l) in loose do
      let dst := known.owner d.toName
      if own.contains d.toName && !once.contains dst then
        once := once.insert dst
        say [("rel", "names"), ("from", r.path), ("to", shown dst), ("at", s!"{r.path}:{l}")]
