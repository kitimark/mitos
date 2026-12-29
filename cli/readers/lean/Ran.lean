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
  tokens : List String

/-- The elaborators and the macros of the project. -/
def Project.runners (p : Project) : Array Runner := Id.run do
  let mut parsers : Std.HashMap Name (List String) := {}
  for r in p.reads do for c in r.mod.constants do
    if [``ParserDescr, ``TrailingParserDescr, ``Parser.Parser, ``Parser.TrailingParser].any c.type.isConstOf then
      if let some v := c.value? (allowOpaque := true) then parsers := parsers.insert c.name (tokensOf v)
  let mut out := #[]
  for r in p.reads do
    for e in scopedEntries Elab.Term.termElabAttribute.ext r.mod ++ scopedEntries Elab.Tactic.tacticElabAttribute.ext r.mod ++
        scopedEntries Elab.Command.commandElabAttribute.ext r.mod ++ scopedEntries Elab.macroAttribute.ext r.mod do
      out := out.push ⟨p.known.owner e.declName, parsers.getD e.key []⟩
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
