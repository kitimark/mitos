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

/-- The lines of a declaration without its comments. -/
def File.codeOf (u : File) (code : Array String) (n : Name) : String :=
  match u.spans[n]? with
  | some d => "\n".intercalate (code.extract (d.range.pos.line - 1) d.range.endPos.line).toList
  | none => ""

/-- For each elaborator and macro, the ones that it can run and that compute with something of the project. It can write a syntax too. -/
def Project.running (p : Project) (runners : Array Runner) : Std.HashMap Name (List Name) := Id.run do
  let mut texts : Std.HashMap Name (String × Std.HashSet String) := {}
  let mut computes : Std.HashSet Name := {}
  let all := Std.HashSet.ofList (runners.toList.map (·.name))
  for (r, i) in p.reads.zipIdx do
    let u := p.file r i
    let code := (r.code.splitOn "\n").toArray
    for n in u.named do if all.contains n then
      let t := u.codeOf code n
      texts := texts.insert n (t, .ofList (wordsOf t))
    for c in r.mod.constants do
      let n := p.known.owner c.name
      if all.contains n && (p.usesOf c).any fun (_, d) => p.own.contains d && p.known.owner d != n then computes := computes.insert n
  let next := texts.map fun _ (t, ws) => (runners.toList.filter (·.fits t ws)).map (·.name)
  let mut out := {}
  for n in all do
    let mut seen := (∅ : Std.HashSet Name).insert n
    let mut todo := [n]
    while !todo.isEmpty do
      let m :: rest := todo | break
      todo := rest
      for x in next.getD m [] do
        unless seen.contains x do
          seen := seen.insert x
          todo := x :: todo
    out := out.insert n (seen.toList.filter computes.contains)
  return out

def Project.sayRan (p : Project) (runners : Array Runner) (running : Std.HashMap Name (List Name)) (u : File) : IO Unit := do
  let can := runners.filter fun r => !(running.getD r.name []).isEmpty && (p.homes.getD r.name #[]).any u.below.contains
  if can.isEmpty then return
  let code := (u.r.code.splitOn "\n").toArray
  for d in u.named do
    unless u.spans.contains d do continue
    let text := u.codeOf code d
    let words := Std.HashSet.ofList (wordsOf text)
    let ran := (Std.HashSet.ofList ((can.toList.filter (·.fits text words)).flatMap fun r => running.getD r.name [])).toList.filter (· != d)
    unless ran.isEmpty do
      let g := s!"run in {p.shown u d}"
      say [("group", g), ("names", .arr (ran.map fun n => (p.shown u n : Json)).toArray)]
      for rel in ["states", "computes", "proves"] do
        say [("rel", rel), ("from", p.shown u d), ("among", g), ("hole", s!"{p.shown u d} can run an elaborator or a macro of the project, and Lean does not say what that computed with")]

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

/-- The words of a code that stand alone or start a longer name: `x` and not `size` of `x.size`. -/
def startsOfNames (code : String) : Std.HashSet String :=
  .ofList (((code.replace ".." " ").split fun c => !isIdRest c && c != '.').toList.map fun w => (w.takeWhile (· != '.')).copy)

/-- Whether a code has this sign, and not only as a part of one of the `longer` ones. -/
def hasToken (code : String) (words : Std.HashSet String) (longer : List String) (t : String) : Bool :=
  if t.all isIdRest then words.contains t else has (longer.foldl (fun c l => c.replace l " ") code) t

#guard let ws := startsOfNames "f x.size a..b"; ["f", "x", "a", "b"].all ws.contains && !ws.contains "size"
#guard hasToken "1 +++ 2" {} ["++++"] "+++" && !hasToken "1 ++++ 2" {} ["++++"] "+++" && !hasToken "plainly" (.ofList ["plainly"]) [] "plain"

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
def Project.sayWritten (p : Project) (parsers : Std.HashMap Name (List String)) (runners : Array Runner) (running : Std.HashMap Name (List Name)) (u : File)
    (seen : Std.HashSet (Name × Name)) : IO Unit := do
  let said ← IO.mkRef seen
  let link (rel : String) (n d : Name) (line : Option Nat) : IO Unit := do
    let (n, d) := (p.known.owner n, p.known.owner d)
    if n == d || !p.own.contains d || (← said.get).contains (n, d) then return
    said.modify (·.insert (n, d))
    say [("rel", rel), ("from", p.shown u n), ("to", p.shown u d), ("at", p.place u n line)]
  for c in u.r.mod.constants do
    if let some v := c.value? then for d in quotedNames v do link "names" c.name d none
  for r in runners do
    if parsers.contains r.syntax_ && (p.homes.getD r.syntax_ #[]).contains u.i && !(running.getD r.name []).contains r.name then link "runs" r.syntax_ r.name none
  let ofLean := Std.HashSet.ofList (tokensOfLeanText.splitOn "\n")
  let took := (tookFrom u.r.mod).map fun ms => ms.foldl (init := (∅ : Std.HashSet String)) fun s m => s.insert (toString m)
  let can := parsers.toList.filterMap fun (n, ts) =>
    let isNear := (p.homes.getD n #[]).any fun i => i == u.i || u.below.contains i && took.all fun t => ((p.nodes[i]?).bind (·.2.2.1)).any fun m => t.contains (toString m)
    if isNear && !ts.isEmpty then some (n, ts, ts.any (!ofLean.contains ·)) else none
  if can.isEmpty then return
  let others := (parsers.toList.flatMap (·.2) ++ ofLean.toList).filter fun t => !t.all isIdRest
  let can := can.map fun (n, ts, sure) => (n, sure, ts.map fun t => (t, others.filter fun l => l != t && has l t))
  let code := (u.r.code.splitOn "\n").toArray
  for d in u.named do
    let some place := u.spans[d]? | continue
    if parsers.contains d then continue
    let text := codeOf (u.codeOf code d)
    let words := startsOfNames text
    for (n, sure, ts) in can do
      let below := (u.spans[n]?).any fun s => !s.range.pos.lt place.range.pos
      if !below && ts.all fun (t, longer) => hasToken text words longer t then
        if sure then link "names" d n none
        else say [("rel", "names"), ("from", p.shown u d), ("to", p.shown u n), ("hole", s!"{p.shown u d} has the signs of the syntax {p.shown u n}, and Lean has a syntax with them too")]
