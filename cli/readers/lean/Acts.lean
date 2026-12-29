import Patterns

/-! ## When a name acts in a source that does not write it

The elaborator finds a name in three ways: the source writes it, it is in the type or the value of a name that it has already
found, or something was registered for it. The links have the first two. This is about the third. An instance `BEq Foo` can act
only in a source that gets to `Foo`, and a `simp` theorem about `f` only in one that gets to `f`. Each doubt counts as "it can
always act". -/

set_option autoImplicit false

open Lean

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
