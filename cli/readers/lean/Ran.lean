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
  let mut out := #[]
  for r in p.reads do
    for e in scopedEntries Elab.Term.termElabAttribute.ext r.mod ++ scopedEntries Elab.Tactic.tacticElabAttribute.ext r.mod ++
        scopedEntries Elab.Command.commandElabAttribute.ext r.mod ++ scopedEntries Elab.macroAttribute.ext r.mod do
      out := out.push ⟨p.known.owner e.declName, e.key, parsers.getD e.key []⟩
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
  /-- Those that read what the project keeps in an extension of its own. -/
  recalls : Std.HashSet Name := {}

/-- What Lean has to get to a declaration by its name. -/
def lookups : List String := ["getConstInfo", "getConstVal", "getAsyncConstInfo", "getUnfoldEqnFor?", "getEqnsFor?", "evalConst", "evalConstCheck", "evalDecl", "evalExpr", "find?", "findAsync?",
  "findConstVal?", "contains", "mkConstWithFreshMVarLevels", "mkConstWithLevelParams", "realizeGlobalConst", "realizeGlobalConstNoOverload", "resolveGlobalConst", "resolveGlobalConstNoOverload",
  "realizeGlobalConstNoOverloadCore", "resolveGlobalConstNoOverloadCore", "realizeGlobalConstNoOverloadWithInfo", "realizeGlobalConstWithInfos"]

def isLookup (n : Name) : Bool :=
  lookups.contains ((n.components.getLast?.map toString).getD "") && [`Lean, `Lean.Meta, `Lean.Environment, `Lean.Elab, `Lean.Core, `Lean.Elab.Term, `Lean.Elab.Command].contains n.getPrefix

def isExtension (type : Expr) : Bool := type.getAppFn.constName?.any fun n => let s := (n.components.getLast?.map toString).getD ""; ["Extension", "Attribute", "Ext"].any fun e => s.endsWith e

def Project.running (p : Project) (runners : Array Runner) : Running := Id.run do
  let mut texts : Std.HashMap Name (String × Std.HashSet String) := {}
  let mut computes : Std.HashSet Name := {}
  let mut uses : Std.HashMap Name (List Name) := {}
  let mut looks : Std.HashSet Name := {}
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
      let ds := (((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]).toList
      if ds.any isLookup then looks := looks.insert n
      let ds := ((ds.filter p.own.contains).map p.known.owner).filter (· != n)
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
    if inside.any looks.contains then out := { out with looks := out.looks.insert n }
    if inside.any extensions.contains then out := { out with recalls := out.recalls.insert n }
  return out

/-- An elaborator of the project ran in a declaration, and Lean does not say with what: what it computes with, what the declaration writes if it looks
something up by a name, and what a command of the project can have kept if it reads an extension of the project. -/
def Project.sayRan (p : Project) (a : Registered.Acts) (runners : Array Runner) (running : Running) (u : File) : IO Unit := do
  let isOne (n : Name) : Bool := running.computes.contains n || running.looks.contains n || running.recalls.contains n
  let used := p.usedIn u
  let can := runners.filter fun r => ((running.runs.getD r.name []).any isOne) && (p.homes.getD r.name #[]).any u.below.contains &&
    -- The syntax can be one of a library.
    (!p.own.contains r.syntax_ || used r.syntax_)
  if can.isEmpty then return
  let code := (u.r.code.splitOn "\n").toArray
  let said ← IO.mkRef ∅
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
    if let some v := c.value? then for d in quotedNames v do link "names" c.name d none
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
