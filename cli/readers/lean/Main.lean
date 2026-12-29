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
def Project.among (p : Project) (groups : IO.Ref (Std.HashMap (List Nat) String)) (i : Nat) : IO (List (String × Json)) := do
  let reached := (reachOf p.imports i).toList
  if reached.any fun j => p.nodes[j]!.2.2.2.isNone then return []
  let key := (reached.filter (· < p.reads.size)).mergeSort
  if let some g := (← groups.get)[key]? then return [("among", g)]
  let g := s!"imports {(← groups.get).size}"
  groups.modify (·.insert key g)
  say [("group", g), ("in", .arr (key.map fun j => (p.nodes[j]!.1 : Json)).toArray)]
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

/-- The same for a name without the file that uses it. If several files have it, this gives the one for each. -/
def Project.called (p : Project) (n : Name) : List String :=
  (p.homes.getD n #[]).toList.filterMap fun i => p.reads[i]?.map fun r => p.shown { r, i, below := {}, spans := {}, named := {}, lines := #[] } n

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
def Project.sayNames (p : Project) (u : File) (registered : Std.HashSet Name) : IO Unit := do
  let r := u.r
  for n in u.named do
    -- Lean can put a part of `f`, such as `f.match_1`, into another file than `f`.
    let home := if (p.homes[n]?.any (·.contains u.i)) then [("in", (r.path : Json))] else []
    say ([("rel", ("states" : Json)), ("name", (p.shown u n : Json)), ("registered", (registered.contains n || !u.spans.contains n : Bool))] ++ home ++ match u.spans[n]? with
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
  let mut hidden := checksOnly u.r.code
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

/-- The known names of some words that the index does not have in a command that Lean forgets. A tactic of a project can take a
name that it does not tell to the index. -/
def Project.untold (p : Project) (u : File) (w : Usages) (words : List String) : List Name := Id.run do
  let told := Std.HashSet.ofList (w.loose.toList.filterMap fun (n, _) => n.toName.components.getLast?.map toString)
  let mut out := []
  for x in Std.HashSet.ofList words do
    unless told.contains x do
      out := (p.byLast.getD x []).filter (fun n => (p.homes.getD n #[]).any u.below.contains) ++ out
  return out

/-- The commands of a file that are no part of a declaration. -/
def File.commands (u : File) : List String :=
  let inDeclaration := Std.HashSet.ofList (u.spans.toList.flatMap fun (_, d) => List.range' d.range.pos.line (d.range.endPos.line + 1 - d.range.pos.line))
  (commandsOf (u.r.code.splitOn "\n").toArray).toList.flatMap fun (l, text) =>
    if inDeclaration.contains l && !checksOnly text then [] else [text]

/-- The group of the names that can act in the file `i` without being written there, by the names that it writes. If an import of it
is not known, or one of its `commands` goes through all declarations, each registered name can. -/
def Project.acted (p : Project) (a : Acts) (groups : IO.Ref (Std.HashMap (List Nat) String)) (i : Nat) (start : List Name) (commands : List String) (words : Option (List String) := none) : IO (List (String × Json)) := do
  let path := p.nodes[i]!.1
  let g := s!"acting in {path}"
  let words := (words.map fun ws => [("words", Json.arr (ws.map Json.str).toArray)]).getD []
  let near ← p.among groups i
  let (more, all) := p.lints a i commands
  if near.isEmpty || all then
    say ([("group", (g : Json)), ("registered", true)] ++ words ++ near.map fun (_, of) => ("of", of))
  else
    let below := reachOf p.imports i
    let can (n : Name) : Bool := (p.homes[n]?).all (·.any below.contains)
    let names := (p.acting a i can start more).flatMap fun n => (p.called n).map Json.str
    say ([("group", (g : Json)), ("names", .arr names.toArray)] ++ words ++ near.map fun (_, of) => ("of", of))
  return [("among", g)]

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

/-- Who uses what: first what the compiled files say, then what only the source names. This gives the pairs that it said. -/
def Project.sayLinks (p : Project) (u : File) (w : Usages) : IO (Std.HashSet (Name × Name)) := do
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
  return seen

/-- An attribute such as `@[to_additive b]` on `a` makes `b` a copy of `a`, and nothing in `b` says so. But Lean gives `b` the
place of the attribute. So a declaration that is written inside of another one depends on it, and one that is written in an
`attribute` command depends on what that command names. One that says nothing of its origin could come from each one of its file. -/
def Project.sayCopies (p : Project) (u : File) (w : Usages) (seen : Std.HashSet (Name × Name)) : IO Unit := do
  let link (n d : Name) : IO Unit := unless seen.contains (n, d) do say [("rel", "states"), ("from", p.shown u n), ("to", p.shown u d), ("at", p.place u n none)]
  let placed := u.spans.toList.filterMap fun (n, d) => if p.known.contains n then some (n, d.range.pos, d.range.endPos) else none
  let sorted := (placed.toArray.qsort fun (_, a, b) (_, c, d) => a.lt c || (a == c && d.lt b)).toList
  -- The ones that are around the next one, from the inside out.
  let mut around : List (Name × Position × Position) := []
  for (n, a, b) in sorted do
    around := around.dropWhile fun (_, _, e) => e.lt b
    for (m, c, e) in around do
      -- The parts of a type say themselves what they need. They are written inside of it, and a copy only has a name below it.
      let isPart := around.any fun (t, c, e) => t == n.getPrefix && t != m && !(c == a && e == b)
      -- A helper such as `m.go` is one too, but it stands behind the name of `m`, and an attribute stands before it.
      let isHelper := (plain m).isPrefixOf (plain n) && (u.spans[m]?.all fun s => s.selectionRange.pos.lt a)
      unless (c == a && e == b) || isHelper || isPart do link n m
    around := (n, a, b) :: around
  -- A command of the project can make a copy too. Its place is the whole command, and Lean does not say who names what in it.
  for (d, l) in w.loose do
    let dst := p.known.owner d.toName
    if p.own.contains d.toName then
      for (n, a, b) in placed do if a.line ≤ l && l ≤ b.line && dst != n && !(plain n).isPrefixOf (plain dst) then link n dst
  let lines := u.r.code.splitOn "\n"
  let indent (l : String) : Nat := l.length - l.trimAsciiStart.copy.length
  for (line, i) in lines.zipIdx do
    if (line.splitOn "attribute").length > 1 then
      let first := i + 1
      -- What stands below it with more space in front belongs to it.
      let last := first + ((lines.drop first).takeWhile fun l => l.trimAscii.isEmpty || indent l > indent line).length
      let within (l : Nat) : Bool := first ≤ l && l ≤ last
      for (n, a, _) in placed do if within a.line then
        for (d, l) in w.loose do
          let dst := p.known.owner d.toName
          if within l && p.own.contains d.toName && dst != n then link n dst
  -- A public part of a private declaration has the name without the module.
  let users := Std.HashSet.ofList (u.spans.toList.map fun (n, _) => plain n)
  let mut first := true
  for c in u.r.mod.constants do
    -- Nobody writes a name with `_@` in it, or one that Lean makes for itself, such as `_proof_1`.
    if p.known.contains (p.known.owner c.name) || u.spans.contains c.name || c.name.hasMacroScopes || has (toString c.name) "_@" ||
      c.name.isInternalDetail || (prefixes c.name).any (·.isInternalDetail) then continue
    let uses := (p.usesOf c).map fun (_, d) => plain d
    let origin (n : Name) : Bool := uses.contains n || users.contains n
    unless (prefixes (plain c.name)).any origin do
      let g := s!"declarations of {u.r.path}"
      if first then say [("group", g), ("in", .arr #[(u.r.path : Json)])]
      first := false
      say [("rel", "states"), ("from", p.shown u c.name), ("among", g), ("hole", s!"{p.shown u c.name} was made from something in {u.r.path}, and Lean does not say from what")]
where
  plain (n : Name) : Name := (privateToUserName? n).getD n
  prefixes : Name → List Name
    | .str p _ | .num p _ => p :: prefixes p
    | .anonymous => []

def main (args : List String) : IO Unit := do
  let p ← Project.load (args.headD ".")
  for rel in rels do say [("rel", rel), ("read", true)]
  let groups ← IO.mkRef ∅
  let acts := p.acts
  for ((f, e), i) in p.bad.zipIdx p.reads.size do
    -- It can use the names that its text has, and those that act there. A file without a text can use every name.
    let near ← match p.texts[f]? with
      | some text =>
        let words := (Std.HashSet.ofList (wordsIn text)).toList.filter p.byLast.contains
        -- It also gets to what the other files write that are not built, and it can import some of them.
        let others := (reachOf p.imports i).toList.filterMap fun j => (p.nodes[j]?).bind fun n => p.texts[n.1]?
        let start := (Std.HashSet.ofList (words ++ others.flatMap wordsIn)).toList.flatMap fun w => p.byLast.getD w []
        p.acted acts groups i start ((commandsOf ((bare text).splitOn "\n").toArray).toList.map (·.2)) words
      | none => p.among groups i
    for rel in rels do say ([("rel", (rel : Json)), ("from", (f : Json)), ("hole", s!"{f} {e}")] ++ near)
  let registered := acts.registered
  let mut quiet : Quiet := {}
  for (r, i) in p.ordered do
    let u := p.file r i
    p.sayNames u registered
    let w := p.usages u
    quiet ← p.sayQuiet u w.loose quiet
    if w.hidden then
      let commands := u.commands
      let near ← p.acted acts groups i (w.loose.toList.map (fun (n, _) => p.known.owner n.toName) ++ p.untold u w (commands.flatMap wordsOf)) commands
      for rel in rels do
        say ([("rel", (rel : Json)), ("from", (r.path : Json)),
          ("hole", s!"{r.path} has an example or a command, and it can use this without a name")] ++ near)
      for n in p.untold u w (wordsIn r.text checksOnly) do
        say [("rel", "names"), ("from", r.path), ("to", p.shown u n), ("hole", s!"{r.path} has the word {(n.components.getLast?.map toString).getD ""} in an example or a command, and Lean does not say what it is")]
    p.sayCopies u w (← p.sayLinks u w)
