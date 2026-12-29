import Files

/-!
# What the compiled files of a Lean project say about who uses what

The compiled files (`.olean`) have every name in every type, value and proof, also those that a tactic put there. The
index (`.ilean`) has the names that the source writes, also those that the compiled files do not keep. A file without a
fresh build of either is a hole.

`mitos` builds this with the Lean of the project, because another Lean cannot read its compiled files.

This prints one line of JSON for each link, hole and name, as every reader does.
-/

set_option autoImplicit false

open Lean

def rels : List String := ["states", "computes", "proves", "names"]

/-- A command that Lean checks and forgets, such as `example` or `#guard`, by the line that it starts at. A name in
one of the others is all that it uses, or it makes a declaration that is kept. `variable` is not one of them: a type in it
can use an instance. -/
def forgets (line : String) : Bool :=
  let word := ((line.splitOn " ").headD "")
  (line.splitOn " in").length > 1 ||
    !["open", "attribute", "export", "universe", "namespace", "section", "end", "deriving", "include", "omit",
      "import", "public", "private", "meta", "noncomputable", "module", "set_option"].contains word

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

/-- A file can use no more than it can import, so what is not known of it matters to no other name. This gives the field
that says so, and prints each group of files once. -/
def Project.among (p : Project) (groups : IO.Ref (Std.HashMap (List Nat × Bool) String)) (i : Nat) (registered := false) : IO (List (String × Json)) := do
  let reached := (reachOf p.imports i).toList
  if reached.any fun j => p.nodes[j]!.2.2.2.isNone then return []
  let key := ((reached.filter (· < p.reads.size)).mergeSort, registered)
  if let some g := (← groups.get)[key]? then return [("among", g)]
  let g := s!"imports {(← groups.get).size}"
  groups.modify (·.insert key g)
  say [("group", g), ("in", .arr (key.1.map fun j => (p.nodes[j]!.1 : Json)).toArray), ("registered", registered)]
  return [("among", g)]

/-- One file that was read, with what the steps below need of it. -/
structure File where
  r : Read
  i : Nat
  /-- The files that it could import when it was built. -/
  below : Std.HashSet Nat
  spans : Std.HashMap Name DeclarationRanges
  /-- The written declarations of the file. -/
  named : Std.HashSet Name
  lines : Array String

def Project.file (p : Project) (r : Read) (i : Nat) : File where
  r := r
  i := i
  below := reachOf p.compiledImports i
  spans := .ofList (ranges r.mod).toList
  named := r.mod.constNames.foldl (init := ∅) fun s n => s.insert (p.known.owner n)
  lines := (r.text.splitOn "\n").toArray

/-- A name that several files have is told apart by its file, and a private name by its module if another name looks like it. -/
def Project.shown (p : Project) (u : File) (n : Name) : String :=
  match p.homes[n]? with
  | some hs => if hs.size < 2 then
      match privateToUserName? n with
      | some u => if p.alike[u]? == some 1 then toString u else _root_.shown n
      | none => toString n
    else
    let h := if hs.contains u.i then u.i else (hs.find? u.below.contains).getD hs[0]!
    s!"{p.nodes[h]!.1}/{(privateToUserName? n).getD n}"
  | none => _root_.shown n

def Project.place (p : Project) (u : File) (src : Name) (line : Option Nat) : String :=
  match line, u.spans[src]?, p.known[src]? with
  | some l, _, _ => s!"{u.r.path}:{l}"
  | none, some d, _ => s!"{u.r.path}:{d.range.pos.line}"
  | none, none, some (f, l) => s!"{f}:{l}"
  | none, none, none => u.r.path

def File.textOf (u : File) (n : Name) : String :=
  match u.spans[n]? with
  | some d => "\n".intercalate (u.lines.extract (d.range.pos.line - 1) d.range.endPos.line).toList
  | none => ""

def has (s part : String) : Bool := (s.splitOn part).length > 1

/-- The names of a file, and that none of them can be trusted if its build is old. -/
def Project.sayNames (p : Project) (u : File) : IO Unit := do
  let r := u.r
  for n in u.named do
    -- Lean can put a part of `f`, such as `f.match_1`, into another file than `f`.
    let home := if (p.homes[n]?.any (·.contains u.i)) then [("in", (r.path : Json))] else []
    say ([("rel", ("states" : Json)), ("name", (p.shown u n : Json)), ("registered", (p.registered.contains n || !u.spans.contains n : Bool))] ++ home ++ match u.spans[n]? with
      | some d => [("file", (r.path : Json)), ("of", (r.of : Json)), ("first", (d.range.pos.line : Json)), ("last", (d.range.endPos.line : Json))]
      | none => [])
  -- What the source names outside of a declaration is used by the file itself.
  say [("rel", "states"), ("name", r.path), ("in", r.path)]
  if let some o := p.old[u.i]? then
    let why := if o == r.path then s!"{o} changed since it was built" else s!"{r.path} was built before {o} changed"
    -- It can also have a name that it did not have when it was built.
    let g := s!"names of {r.path}"
    say [("group", g), ("in", .arr #[(r.path : Json)])]
    for rel in rels do
      say [("rel", rel), ("from-among", g), ("hole", why)]
      say [("rel", rel), ("from", r.path), ("hole", why)]
      for n in u.named do say [("rel", rel), ("from", p.shown u n), ("hole", why)]

/-- Where a source writes names. -/
structure Usages where
  /-- By the declaration that it is in, the first line of each name. -/
  inside : Std.HashMap (Name × String) Nat := {}
  /-- Outside of every declaration that is kept. -/
  loose : Array (String × Nat) := #[]
  /-- The file has something that Lean checks and forgets. -/
  hidden : Bool

def Project.usages (p : Project) (u : File) : Usages := Id.run do
  let strings := u.r.mod.constNames.foldl (init := (∅ : Std.HashMap String Name)) fun m n => m.insert (toString n) n
  let mut inside : Std.HashMap (Name × String) Nat := {}
  let mut loose := #[]
  let whole := (ranges u.r.mod).map fun (_, d) => (d.range.pos.line, d.range.endPos.line)
  let mut hidden := checksOnly (bare u.r.text)
  for (i, info) in u.r.index.references do
    if let .const _ n := i then
      for use in info.usages do
        let line := use.startPosLine + 1
        match use.parentDecl?.bind (strings[·]?) with
        | some d =>
          let k := (p.known.owner d, n)
          unless inside.contains k do inside := inside.insert k line
        | none =>
          unless hidden || whole.any fun (a, b) => a ≤ line && line ≤ b do
            let mut i := use.startPosLine
            while i > 0 && (u.lines[i]!.isEmpty || u.lines[i]!.startsWith " ") do i := i - 1
            -- These end with their line, so what stands below one is another command.
            if ["namespace", "section", "end"].any (u.lines[i]!.startsWith ·) then i := use.startPosLine
            hidden := forgets u.lines[i]!.trimAsciiStart.copy
          loose := loose.push (n, line)
  return { inside, loose, hidden }

/-- Known names in a command that Lean forgets, if the index does not have them there. A tactic of a project can take a
name that it does not tell to the index. -/
def Project.untold (p : Project) (u : File) (w : Usages) : List Name := Id.run do
  let told := Std.HashSet.ofList (w.loose.toList.filterMap fun (n, _) => n.toName.components.getLast?.map toString)
  let words := wordsIn u.r.text checksOnly
  let mut out := []
  for x in Std.HashSet.ofList words do
    unless told.contains x do
      out := (p.byLast.getD x []).filter (fun n => (p.homes.getD n #[]).any u.below.contains) ++ out
  return out

/-- Theorems that hold by `rfl`, and those of them that `simp` can use, by the file that says so. -/
structure Quiet where
  byRfl : Std.HashSet Name := {}
  hushed : Array (Nat × Array Name) := #[]

/-- `simp` leaves no trace of a theorem that holds by `rfl`. Who can use one is known: whoever has a proof and imports it. -/
def Project.sayQuiet (p : Project) (u : File) (loose : Array (String × Nat)) (q : Quiet) : IO Quiet := do
  let mine := silent u.r.mod
  let byRfl := q.byRfl.insertMany mine
  -- `attribute [simp]` can also name one from another file.
  let quiet := (mine.filter fun n => p.known.contains n && has (u.textOf n) "simp") ++
    ((loose.map (·.1.toName)).filter fun n => p.known.contains n && byRfl.contains n)
  let hushed := if quiet.isEmpty then q.hushed else q.hushed.push (u.i, quiet)
  let proofs := u.r.mod.constants.foldl (init := (∅ : Std.HashSet Name)) fun s c =>
    -- Lean makes equations such as `f.eq_1` without a tactic, and `f._proof_1` from a proof inside of `f`.
    if c matches .thmInfo _ && (p.known.owner c.name == c.name || has (toString c.name) "._proof_") then s.insert (p.known.owner c.name) else s
  let provers := (u.named.filter fun n => proofs.contains n || has (u.textOf n) "by").toList
  for (m, quiet) in hushed do
    if u.below.contains m then
      for n in quiet do for x in provers do
        if x != n then say [("rel", "proves"), ("from", p.shown u x), ("to", p.shown u n),
          ("hole", s!"{p.shown u n} is a simp theorem that holds by rfl, and simp leaves no trace of it")]
  return { byRfl, hushed }

/-- What `c` uses, by relation. For a shared part of another declaration it is what that part uses. -/
def Project.usesOf (p : Project) (c : ConstantInfo) : List (String × Name) := Id.run do
  let value := match c with
    | .thmInfo v => v.value.getUsedConstants.toList.map ("proves", ·)
    | .defnInfo v => v.value.getUsedConstants.toList.map ("computes", ·)
    | .opaqueInfo v => v.value.getUsedConstants.toList.map ("computes", ·)
    | .inductInfo v => v.ctors.map ("states", ·)
    | _ => []
  let src := p.known.owner c.name
  let mut out := #[]
  let mut seen : Std.HashSet (String × Name) := {}
  let mut todo := c.type.getUsedConstants.toList.map ("states", ·) ++ value
  while !todo.isEmpty do
    let (rel, d) :: rest := todo | break
    todo := rest
    if seen.contains (rel, d) then continue
    seen := seen.insert (rel, d)
    match p.shared[d]? with
    | some parts => if p.known.owner d == src then out := out.push (rel, d) else todo := parts.map (rel, ·) ++ todo
    | none => out := out.push (rel, d)
  return out.toList

/-- Who uses what: first what the compiled files say, then what only the source names. -/
def Project.sayLinks (p : Project) (u : File) (w : Usages) : IO Unit := do
  let mut seen : Std.HashSet (Name × Name) := {}
  let mut linked : Std.HashSet (Name × Name × String) := {}
  for c in u.r.mod.constants do
    let src := p.known.owner c.name
    for (rel, d) in p.usesOf c do
      if p.own.contains d then
        let dst := p.known.owner d
        if dst != src && !linked.contains (src, dst, rel) then
          linked := linked.insert (src, dst, rel)
          seen := seen.insert (src, dst)
          let l := w.inside[(src, toString d)]?.orElse fun _ => w.inside[(src, toString dst)]?
          say [("rel", rel), ("from", p.shown u src), ("to", p.shown u dst), ("at", p.place u src l)]
  -- What the source names and the compiled files do not keep.
  for ((src, d), l) in w.inside do
    let dn := d.toName
    if p.own.contains dn then
      let dst := p.known.owner dn
      if dst != src && !seen.contains (src, dst) then
        seen := seen.insert (src, dst)
        say [("rel", "names"), ("from", p.shown u src), ("to", p.shown u dst), ("at", s!"{u.r.path}:{l}")]
  let mut once : Std.HashSet Name := {}
  for (d, l) in w.loose do
    let dst := p.known.owner d.toName
    if p.own.contains d.toName && !once.contains dst then
      once := once.insert dst
      say [("rel", "names"), ("from", u.r.path), ("to", p.shown u dst), ("at", s!"{u.r.path}:{l}")]

def main (args : List String) : IO Unit := do
  let p ← Project.load (args.headD ".")
  for rel in rels do say [("rel", rel), ("read", true)]
  let groups ← IO.mkRef ∅
  for ((f, e), i) in p.bad.zipIdx p.reads.size do
    let near ← p.among groups i
    -- It can use the names that its text has, and the registered ones. A file without a text can use every name.
    let near ← match p.texts[f]? with
      | some text =>
        let g := s!"text of {f}"
        let words := (Std.HashSet.ofList (wordsIn text)).toList.filter p.byLast.contains
        say ([("group", (g : Json)), ("registered", true), ("words", .arr (words.map Json.str).toArray)] ++ near.map fun (_, of) => ("of", of))
        pure [("among", (g : Json))]
      | none => pure near
    for rel in rels do say ([("rel", (rel : Json)), ("from", (f : Json)), ("hole", s!"{f} {e}")] ++ near)
  let mut quiet : Quiet := {}
  for (r, i) in p.ordered do
    let u := p.file r i
    p.sayNames u
    let w := p.usages u
    quiet ← p.sayQuiet u w.loose quiet
    if w.hidden then
      let near ← p.among groups i (registered := true)
      for rel in rels do
        say ([("rel", (rel : Json)), ("from", (r.path : Json)),
          ("hole", s!"{r.path} has an example or a command, and it can use this without a name")] ++ near)
      for n in p.untold u w do
        say [("rel", "names"), ("from", r.path), ("to", p.shown u n), ("hole", s!"{r.path} has the word {(n.components.getLast?.map toString).getD ""} in an example or a command, and Lean does not say what it is")]
    p.sayLinks u w
