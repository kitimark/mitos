import Links

/-! # What the syntax of a project runs, and what that computes with

An elaborator or a macro is a program. `elab "size" : term => return mkStrLit (toString n)` puts the value of `n` into each
declaration that writes `size`, and Lean writes down neither `n` nor the elaborator. So such a declaration has a hole to each
elaborator that it can run. What an elaborator computes with has a link from it already. A macro that only writes other code, as
`notation` makes one, computes with nothing: what it writes is in the declaration. -/

set_option autoImplicit false

open Lean

/-- The signs and words that each use of a syntax has. What is optional, one of two, or not known is left out. The first form is
what `syntax` makes, and the second one is a parser that is written by hand. -/
partial def tokensOf (parser : Expr) : List String :=
  let trimmed (s : String) := [s.trimAscii.copy].filter (· != "")
  let around := ["group", "withPosition", "withoutPosition", "atomic", "many1", "ppGroup", "ppIndent", "ppDedent", "withForbidden", "leadingNode", "trailingNode",
    "withAntiquot", "withCache", "node", "nodeWithAntiquot", "sepBy1"]
  match parser with
  | .lam _ _ b _ | .mdata _ b => tokensOf b
  | _ => match parser.getAppFn.constName?, parser.getAppArgs with
    | some ``ParserDescr.unary, #[name, p] => if name.name?.any fun n => around.contains (toString n) then tokensOf p else []
    | some ``ParserDescr.binary, #[name, a, b] => if name.name? == some `andthen then tokensOf a ++ tokensOf b else []
    | some ``HAndThen.hAndThen, #[_, _, _, _, a, b] => tokensOf a ++ tokensOf b
    | some n, args =>
      if [``ParserDescr.symbol, ``ParserDescr.nonReservedSymbol, ``Parser.symbol, ``Parser.nonReservedSymbol].contains n then
        match args[0]?.map (·.cleanupAnnotations) with
        | some (Expr.lit (Literal.strVal s)) => trimmed s
        | _ => []
      else if [``ParserDescr.node, ``ParserDescr.trailingNode, ``ParserDescr.nodeWithAntiquot].contains n ||
          n.getPrefix == `Lean.Parser && around.contains (n.getString!) then (args.back?.map tokensOf).getD []
      else []
    | none, _ => []

/-- Something that Lean runs for a syntax, with what a source has to have for it. -/
structure Runner where
  name : Name
  syntax_ : Name
  tokens : List String

/-- Each syntax of the project, with what a source has to have for it. -/
def Project.parsers (p : Project) : Std.HashMap Name (List String) := Id.run do
  let mut parsers : Std.HashMap Name (List String) := {}
  for r in p.reads do for c in r.mod.constants do
    if [``ParserDescr, ``TrailingParserDescr, ``Parser.Parser, ``Parser.TrailingParser].any c.type.isConstOf then
      if let some v := c.value? (allowOpaque := true) then parsers := parsers.insert c.name (tokensOf v)
  return parsers

/-- The elaborators and the macros of the project. -/
def Project.runners (p : Project) (parsers : Std.HashMap Name (List String)) : Array Runner := Id.run do
  -- An attribute of the project has the name of its declaration too.
  let own := p.reads.toList.flatMap fun r => (r.mod.constants.toList.filter (·.type.getAppFn.isConstOf ``KeyedDeclsAttribute)).map (·.name)
  let mut out := #[]
  for r in p.reads do
    for (key, d) in keyedEntries (keyed ++ own) r.mod do out := out.push ⟨p.known.owner d, key, parsers.getD key []⟩
  return out

/-- Whether a text has all of the signs. A word has to be there as a word. -/
def Runner.fits (r : Runner) (text : String) (words : Std.HashSet String) : Bool :=
  r.tokens.all fun t => if t.all isIdRest then words.contains t else has text t

/-- Whether a file can have used a syntax of the project: one of its own, or one of a file of which Lean says that something was used. Lean keeps the
module of each syntax in a file, and an older Lean says nothing. -/
def Project.usedIn (p : Project) (u : File) : Name → Bool :=
  let took := (tookFrom u.r.mod).map fun ms => ms.foldl (init := (∅ : Std.HashSet String)) fun s m => s.insert (toString m)
  fun n => (p.homes.getD n #[]).any fun i => i == u.i || u.below.contains i && took.all fun t => ((p.nodes[i]?).bind (·.2.2.1)).any fun m => t.contains (toString m)

/-- The lines of a declaration without its comments. -/
def File.codeOf (u : File) (code : Array String) (n : Name) : String :=
  match u.spans[n]? with
  | some d => "\n".intercalate (code.extract (d.range.pos.line - 1) d.range.endPos.line).toList
  | none => ""

/-- What the elaborators and macros of a project can do. -/
structure Running where
  /-- For each of them, the ones that it can run, itself included. It can write a syntax too. -/
  runs : Std.HashMap Name (List Name) := {}
  /-- Those that compute with something of the project. -/
  computes : Std.HashSet Name := {}
  /-- Those that look a declaration up by a name that they get. -/
  looks : Std.HashSet Name := {}
  /-- Those that look through all declarations. -/
  searches : Std.HashSet Name := {}
  /-- Those that read what the project keeps in an extension of its own. -/
  recalls : Std.HashSet Name := {}

/-- The functions of Lean that take a name and get to its declaration, each with the places of its names, taken from the Lean that builds the reader: those whose
type says so, `evalConst`, and what takes a name and calls one of them. -/
elab "lookupsOfLean" : term => do
  let env ← getEnv
  let declarations := [``ConstantInfo, ``ConstantVal, ``AsyncConstantInfo, ``DefinitionVal, ``InductiveVal, ``ConstructorVal]
  let mut users : Std.HashMap Name (List Name) := {}
  let mut named : Std.HashMap Name (List Nat) := {}
  let mut todo := [``Environment.evalConst]
  for (n, c) in env.constants.fold (init := []) fun out n c => if (`Lean).isPrefixOf n || (`_private.Lean).isPrefixOf n then (n, c) :: out else out do
    if c matches .thmInfo _ | .ctorInfo _ then continue
    let mut (t, i, at_) := (c.type, 0, [])
    while t.isForall do
      if t.bindingDomain!.isConstOf ``Name then at_ := i :: at_
      (t, i) := (t.bindingBody!, i + 1)
    if at_.isEmpty then continue
    named := named.insert n at_
    if declarations.any t.getUsedConstants.contains then todo := n :: todo
    if let some v := c.value? (allowOpaque := true) then for u in v.getUsedConstants do users := users.insert u (n :: users.getD u [])
  let mut found : NameSet := {}
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    unless found.contains n do
      found := found.insert n
      todo := users.getD n [] ++ todo
  return mkStrLit ("\n".intercalate (found.toList.map fun n => s!"{n} {" ".intercalate ((named.getD n []).map toString)}"))

def lookupsOfLeanText : String := lookupsOfLean

/-- By the name as a text. -/
def lookups : Std.HashMap String (List Nat) := .ofList ((lookupsOfLeanText.splitOn "\n").map fun l =>
  let words := l.splitOn " "
  (words.headD "", words.tail.filterMap (·.toNat?)))

#guard ["Lean.getConstInfo", "Lean.Environment.find?", "Lean.evalConst", "Lean.Meta.getUnfoldEqnFor?"].all lookups.contains && !lookups.contains "Lean.Meta.inferType" &&
  !lookups.contains "Lean.Elab.Term.elabTerm" && lookups["Lean.Environment.find?"]? == some [1]

/-- The names that a value looks up: those that it writes out, also as a text if it looks something up by one, and whether there is one that it gets from
elsewhere. -/
def looksUp (value : Expr) : List Name × Bool := Id.run do
  unless value.getUsedConstants.any fun n => lookups.contains (toString n) do return ([], false)
  let mut seen : Std.HashSet Expr := {}
  let mut todo := [value]
  let mut out := []
  let mut texts := []
  let mut other := false
  while !todo.isEmpty do
    let e :: rest := todo | break
    todo := rest
    if seen.contains e then continue
    seen := seen.insert e
    match e with
    | .app .. | .const .. =>
      let args := e.getAppArgs
      if let some at_ := e.getAppFn.constName?.bind fun n => lookups[toString n]? then
        for i in at_ do match args[i]?.bind (·.cleanupAnnotations.name?) with
          | some n => out := n :: out
          | none => other := true
      todo := args.toList ++ (if e.isApp && !e.getAppFn.isConst then [e.getAppFn] else []) ++ todo
    | .lam _ t b _ | .forallE _ t b _ => todo := t :: b :: todo
    | .letE _ t v b _ => todo := t :: v :: b :: todo
    | .mdata _ b | .proj _ _ b => todo := b :: todo
    | .lit (.strVal s) => texts := s.toName :: texts
    | _ => pure ()
  return (if other then texts ++ out else out, other)

#guard let look (n : Expr) := looksUp (.lam `n (mkConst ``Name) (mkApp2 (mkConst ``Environment.find?) (mkConst `env) n) .default); look (toExpr `f) == ([`f], false) && look (.bvar 0) == ([], true) &&
  look (mkApp (mkConst ``Name.mkSimple) (mkStrLit "f")) == ([`f], true)

/-- What gives all declarations, and what of Lean looks through them for its caller. -/
def goesThrough (n : Name) : Bool := [``Environment.constants, ``EnvironmentHeader.moduleData].contains n ||
  [`Lean.LibrarySuggestions, `Lean.Meta.LibrarySearch, `Lean.Meta.LazyDiscrTree, `Lean.Linter.EnvLinter].any (·.isPrefixOf n)

def isExtension (type : Expr) : Bool := type.getAppFn.constName?.any fun n => let s := (n.components.getLast?.map toString).getD ""; ["Extension", "Attribute", "Ext"].any fun e => s.endsWith e

def Project.running (p : Project) (runners : Array Runner) : Running := Id.run do
  let mut texts : Std.HashMap Name (String × Std.HashSet String) := {}
  let mut computes : Std.HashSet Name := {}
  let mut uses : Std.HashMap Name (List Name) := {}
  let mut looks : Std.HashSet Name := {}
  let mut searches : Std.HashSet Name := {}
  let mut extensions : Std.HashSet Name := {}
  let all := Std.HashSet.ofList (runners.toList.map (·.name))
  for (r, i) in p.reads.zipIdx do
    let u := p.file r i
    let code := (r.code.splitOn "\n").toArray
    for n in u.named do if all.contains n then
      let t := u.codeOf code n
      texts := texts.insert n (t, .ofList (wordsOf t))
    for c in r.mod.constants do
      let n := p.known.owner c.name
      if isExtension c.type then extensions := extensions.insert n
      if c matches .thmInfo _ then continue
      let some value := c.value? (allowOpaque := true) | continue
      let ds := value.getUsedConstants.toList
      if ds.any goesThrough then searches := searches.insert n
      let (names, other) := looksUp value
      if other then looks := looks.insert n
      -- A name that is written out counts as what the elaborator computes with.
      let ds := (((ds ++ names).filter p.own.contains).map p.known.owner).filter (· != n)
      unless ds.isEmpty do
        uses := uses.insert n (ds ++ uses.getD n [])
        if all.contains n then computes := computes.insert n
  let reach (next : Name → List Name) (n : Name) : Std.HashSet Name := Id.run do
    let mut seen := (∅ : Std.HashSet Name).insert n
    let mut todo := [n]
    while !todo.isEmpty do
      let m :: rest := todo | break
      todo := rest
      for x in next m do
        unless seen.contains x do
          seen := seen.insert x
          todo := x :: todo
    return seen
  let next := texts.map fun _ (t, ws) => (runners.toList.filter (·.fits t ws)).map (·.name)
  let mut out : Running := { computes }
  for n in all do
    out := { out with runs := out.runs.insert n (reach (next.getD · []) n).toList }
    let inside := reach (uses.getD · []) n
    if inside.any searches.contains then out := { out with searches := out.searches.insert n }
    if inside.any looks.contains then out := { out with looks := out.looks.insert n }
    if inside.any extensions.contains then out := { out with recalls := out.recalls.insert n }
  return out

/-- An elaborator of the project ran in a declaration, and Lean does not say with what: what it computes with, what the declaration writes if it looks
something up by a name, and what a command of the project can have kept if it reads an extension of the project. -/
def Project.sayRan (p : Project) (a : Registered.Acts) (runners : Array Runner) (running : Running) (u : File) : IO Unit := do
  let isOne (n : Name) : Bool := running.computes.contains n || running.looks.contains n || running.searches.contains n || running.recalls.contains n
  let used := p.usedIn u
  let can := runners.filter fun r => ((running.runs.getD r.name []).any isOne) && (p.homes.getD r.name #[]).any u.below.contains &&
    -- The syntax can be one of a library.
    (!p.own.contains r.syntax_ || used r.syntax_)
  if can.isEmpty then return
  let code := (u.r.code.splitOn "\n").toArray
  let said ← IO.mkRef ∅
  let near ← IO.mkRef false
  let here (n : Name) : Bool := (p.homes.getD n #[]).any u.below.contains
  let hole (d : Name) (g why : String) : IO Unit := do
    for rel in ["states", "computes", "proves"] do say [("rel", rel), ("from", p.shown u d), ("among", g), ("hole", s!"{p.shown u d} can run an elaborator or a macro of the project, and Lean does not say {why}")]
  for d in u.named do
    unless u.spans.contains d do continue
    let text := u.codeOf code d
    let words := Std.HashSet.ofList (wordsOf text)
    let ran := (Std.HashSet.ofList ((can.toList.filter (·.fits text words)).flatMap fun r => running.runs.getD r.name [])).toList.filter (· != d)
    let with_ := ran.filter running.computes.contains
    unless with_.isEmpty do
      hole d (← sayOnce said s!"run in {p.shown u d}" (with_.map (p.shown u))) "what that computed with"
    if ran.any running.looks.contains then
      -- A name can stand in a text too.
      let words := Std.HashSet.ofList ((text.split fun c => !isIdRest c).toList.map (·.copy))
      let names := (words.toList.flatMap fun w => p.byLast.getD w []).filter fun n => n != d && here n
      unless names.isEmpty do
        hole d (← sayOnce said s!"written in {p.shown u d}" (names.map (p.shown u))) "which name that looked up"
    if ran.any running.searches.contains then
      let g := s!"in reach of {u.r.path}"
      unless ← near.get do
        near.set true
        say [("group", g), ("in", .arr (u.below.toList.filterMap fun i => (p.reads[i]?).map fun r => (r.path : Json)).toArray)]
      hole d g "which declarations that looked through"
    if ran.any running.recalls.contains then
      hole d (← sayOnce said s!"registered for {u.r.path}" ((a.always.filter here).map (p.shown u))) "what that found in an extension"

/-! ## A syntax of the project that a declaration is written with

A `notation` is a syntax and a macro, and the finished declaration has only what the macro wrote. If Lean unfolds that too, as in a pattern or behind
`show`, nothing is left. A sign that Lean does not have itself says that a source uses the syntax. Without one it can be another syntax. -/

/-- The signs and words that Lean itself has, taken from the Lean that builds the reader. The first word of a tactic, such as `exact`, is no token,
so the ones of each syntax count too. -/
elab "tokensOfLean" : term => do
  let env ← getEnv
  let words := env.constants.map₁.fold (init := (∅ : Std.HashSet String)) fun s _ c =>
    if [``ParserDescr, ``TrailingParserDescr, ``Parser.Parser, ``Parser.TrailingParser].any c.type.isConstOf then
      ((c.value? (allowOpaque := true)).map tokensOf).elim s s.insertMany else s
  return mkStrLit ("\n".intercalate (words.insertMany (Parser.getTokenTable env).values).toList)

def tokensOfLeanText : String := tokensOfLean

#guard ["exact", "+", "simp", "rw"].all (tokensOfLeanText.splitOn "\n").contains

/-- Signs and words, by their first letter and the longest first. -/
def byStart (signs : List String) : Std.HashMap Char (List (List Char)) :=
  let sorted := ((signs.map (·.toList)).filter (!·.isEmpty)).mergeSort fun a b => a.length ≤ b.length
  sorted.foldl (fun m t => let c := t.headD ' '; m.insert c (t :: m.getD c [])) ∅

/-- The signs and words in a code, as Lean reads them: the longest one at each place, and none inside of a name such as `x.size`. -/
partial def signsIn (signs : Std.HashMap Char (List (List Char))) (code : String) : Std.HashSet String := go ∅ code.toList
where
  go (out : Std.HashSet String) : List Char → Std.HashSet String
    | [] => out
    | c :: cs =>
      let name := if c == '«' || isIdFirst c || c.isDigit then nameLength (c :: cs) else 0
      match (signs.getD c []).find? (·.isPrefixOf (c :: cs)) with
      | some t => if t.length ≥ name then go (out.insert (String.ofList t)) ((c :: cs).drop t.length) else go out ((c :: cs).drop name)
      | none => go out ((c :: cs).drop (max name 1))
  nameLength (cs : List Char) : Nat :=
    let n := if cs.head? == some '«' then (cs.takeWhile (· != '»')).length + 1 else (cs.takeWhile isIdRest).length
    match cs.drop n with
    | '.' :: c :: more => if isIdFirst c || c == '«' then n + 1 + nameLength (c :: more) else n
    | _ => n

#guard let there := signsIn (byStart ["+", "++++", "+++", "plain", "size", "trace[", ".."])
  let is (code : String) (ts : List String) : Bool := let s := there code; s.size == ts.length && ts.all s.contains
  is "1 +++ 2" ["+++"] && is "1 ++++ 2" ["++++"] && is "x.size + size.1" ["+", "size"] && is "plainly" [] && is "[0..size]" ["..", "size"] && is "trace[a]" ["trace["] && is "trace" []

/-- The names in the quotes of a macro, as Lean resolved them. Those in a tactic are in no index. -/
def quotedNames (value : Expr) : List Name := Id.run do
  unless value.getUsedConstants.contains ``Syntax.Preresolved.decl do return []
  let mut out := []
  let mut todo := [value]
  while !todo.isEmpty do
    let e :: rest := todo | break
    todo := rest
    match e with
    | .app f a =>
      if e.isAppOfArity ``Syntax.Preresolved.decl 2 then out := (e.getArg! 0).name?.toList ++ out else todo := f :: a :: todo
    | .lam _ t b _ | .forallE _ t b _ => todo := t :: b :: todo
    | .letE _ t v b _ => todo := t :: v :: b :: todo
    | .mdata _ b | .proj _ _ b => todo := b :: todo
    | _ => pure ()
  return out

/-- A declaration `names` each syntax that it is written with, a syntax `runs` its macros, and a macro `names` what it writes. A macro that computes
is left to `sayRan`, because nobody sees what it computed. -/
def Project.sayWritten (p : Project) (parsers : Std.HashMap Name (List String)) (runners : Array Runner) (running : Running) (signs : Std.HashMap Char (List (List Char)))
    (u : File) (seen : Std.HashSet (Name × Name)) : IO Unit := do
  let said ← IO.mkRef seen
  let link (rel : String) (n d : Name) (line : Option Nat) : IO Unit := do
    let (n, d) := (p.known.owner n, p.known.owner d)
    if n == d || !p.own.contains d || (← said.get).contains (n, d) then return
    said.modify (·.insert (n, d))
    say [("rel", rel), ("from", p.shown u n), ("to", p.shown u d), ("at", p.place u n line)]
  for c in u.r.mod.constants do
    if let some v := c.value? then for d in quotedNames v ++ (looksUp v).1 do link "names" c.name d none
  for r in runners do
    if parsers.contains r.syntax_ && (p.homes.getD r.syntax_ #[]).contains u.i && !running.computes.contains r.name then link "runs" r.syntax_ r.name none
  let ofLean := Std.HashSet.ofList (tokensOfLeanText.splitOn "\n")
  let used := p.usedIn u
  let can := parsers.toList.filterMap fun (n, ts) =>
    if used n && !ts.isEmpty then some (n, ts, ts.any (!ofLean.contains ·)) else none
  if can.isEmpty then return
  let code := (u.r.code.splitOn "\n").toArray
  let mut maybe : Std.HashMap Name (List String) := {}
  for d in u.named do
    let some place := u.spans[d]? | continue
    if parsers.contains d then continue
    let text := codeOf (u.codeOf code d)
    let there := signsIn signs text
    for (n, ts, sure) in can do
      let below := (u.spans[n]?).any fun s => !s.range.pos.lt place.range.pos
      if !below && ts.all there.contains then
        if sure then link "names" d n none else maybe := maybe.insert n (p.shown u d :: maybe.getD n [])
  let groups ← IO.mkRef ∅
  for (n, ds) in maybe do
    let g ← sayOnce groups s!"signs of {p.shown u n} in {u.r.path}" ds
    say [("rel", "names"), ("from-among", g), ("to", p.shown u n), ("hole", s!"{u.r.path} has the signs of the syntax {p.shown u n}, and Lean has a syntax with them too")]

/-! ## A name that a command gives to something written with a syntax of the project

`register_sym_simp fast where post := mine` keeps the syntax `mine` under the name `fast`, and that is no declaration. Who writes `fast` runs what is behind
`mine`, and does not write it. -/

/-- The attributes of a syntax that a command keeps under a name. -/
def keptByName : List Name := [`Lean.Elab.Tactic.Grind.symSimprocElabAttribute, `Lean.Elab.Tactic.Grind.symDSimprocElabAttribute, `Lean.Elab.Tactic.Grind.symDischargerElabAttribute]

/-- A command that is no declaration, with the syntaxes of the project in it and its words that no syntax has: one of them can be a name that it gives. -/
structure Given where
  file : Nat
  line : Nat
  words : List String
  syntaxes : List Name

def Project.given (p : Project) (parsers : Std.HashMap Name (List String)) (signs : Std.HashMap Char (List (List Char))) (files : Array File) : List Given := Id.run do
  let kept := Std.HashSet.ofList (p.reads.toList.flatMap fun r => (keyedEntries keptByName r.mod).toList.map (·.1))
  let parsers := parsers.filter fun n _ => kept.contains n
  let mut out := []
  if parsers.isEmpty then return out
  for u in files do
    let used := p.usedIn u
    let can := parsers.toList.filter fun (n, ts) => used n && !ts.isEmpty
    if can.isEmpty then continue
    for (line, text) in u.commands do
      if quietWords.contains (firstWord text) then continue
      let text := codeOf text
      let there := signsIn signs text
      let ns := (can.filter fun (_, ts) => ts.all there.contains).map (·.1)
      let words := (wordsOf text).filter fun w => !there.contains w
      unless ns.isEmpty || words.isEmpty do out := ⟨u.i, line, words.eraseDups, ns⟩ :: out
  return out

def Project.sayGiven (p : Project) (gifts : List Given) (u : File) : IO Unit := do
  let near := gifts.filter fun g => u.below.contains g.file
  if near.isEmpty then return
  let code := (u.r.code.splitOn "\n").toArray
  let texts := u.named.toList.filterMap fun d => (u.spans[d]?).map fun s => (d, s.range.pos.line, Std.HashSet.ofList (wordsOf (u.codeOf code d)))
  for g in near do
    let ns := (texts.filter fun (_, line, words) => (g.file != u.i || g.line < line) && g.words.any words.contains).map (p.shown u ·.1)
    unless ns.isEmpty do
      let at_ := s!"{p.nodes[g.file]!.1}:{g.line}"
      let group := s!"words of {at_} in {u.r.path}"
      say [("group", group), ("names", .arr (ns.map Json.str).toArray)]
      for n in g.syntaxes do
        say [("rel", "names"), ("from-among", group), ("to", p.shown u n), ("hole", s!"a command at {at_} can have given a name to what it writes with the syntax {p.shown u n}, and {u.r.path} has a word of it")]
