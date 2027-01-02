import Lean

/-!
# A source as Lean reads it

Lean parses each source again with the syntax of the modules that it has built. So it is known which syntax a declaration is written with, and nothing is guessed
from the text. No declaration is elaborated again, and no
`initialize` of the project runs.
-/

set_option autoImplicit false

open Lean Parser Elab

/-- A command of a source. -/
structure Cmd where
  stx : Syntax
  first : Position
  last : Position
  /-- What `set_option` says there. -/
  options : Options
  /-- Lean found an error in it, so a part can be missing here. -/
  broken : Bool
  deriving Inhabited

def Cmd.holds (c : Cmd) (p : Position) : Bool := !p.lt c.first && p.lt c.last

/-- The name of a command: what it starts with if it is a declaration, such as `example`, and what stands behind `open A in`. -/
partial def Cmd.inner (stx : Syntax) : Syntax :=
  if stx.isOfKind ``Command.in then Cmd.inner stx[2] else stx

/-- Commands that say what is around the next ones. Lean itself runs these. -/
def scoping : List Name := [``Command.namespace, ``Command.section, ``Command.end, ``Command.open]

def isParserType (type : Lean.Expr) : Bool := [``ParserDescr, ``TrailingParserDescr, ``Parser, ``TrailingParser].any type.isConstOf

/-- The first place with an error and what stands there, if it is a word that can be a name. A file can use a word as a name that only a later line, or a module that the file does
not import, makes a sign of Lean. -/
private def wordAt (ictx : InputContext) (env : Environment) (pos : String.Pos.Raw) : Option String := Id.run do
  let s := (tokenFn []).run ictx { env, options := {} } (getTokenTable env) { cache := initCacheForInput ictx.inputString, pos }
  if s.errorMsg.isSome || s.stxStack.isEmpty then return none
  let .atom _ a := s.stxStack.back | return none
  return if (a.take 1).copy.any isIdFirst then some a else none

private def withoutWord (env : Environment) (word : String) : Environment :=
  parserExtension.modifyState env fun s => { s with tokens := (s.tokens.values.filter (· != word)).foldl (fun t w => t.insert w w) {} }

/-- The description of a parser that `syntax`, `notation`, `macro` or `elab` made. -/
private partial def descriptionOf (e : Lean.Expr) : Option ParserDescr := do
  let args := e.getAppArgs
  let sub (i : Nat) : Option ParserDescr := args[i]?.bind descriptionOf
  let name (i : Nat) : Option Name := args[i]?.bind (·.name?)
  let num (i : Nat) : Option Nat := args[i]?.bind fun x => x.rawNatLit?.orElse fun _ => x.nat?
  let text (i : Nat) : Option String := args[i]?.bind fun | .lit (.strVal s) => some s | _ => none
  let is (i : Nat) : Bool := args[i]?.any (·.isConstOf ``true)
  match e.getAppFn.constName? with
  | some ``ParserDescr.const => return .const (← name 0)
  | some ``ParserDescr.unary => return .unary (← name 0) (← sub 1)
  | some ``ParserDescr.binary => return .binary (← name 0) (← sub 1) (← sub 2)
  | some ``ParserDescr.node => return .node (← name 0) (← num 1) (← sub 2)
  | some ``ParserDescr.trailingNode => return .trailingNode (← name 0) (← num 1) (← num 2) (← sub 3)
  | some ``ParserDescr.symbol => return .symbol (← text 0)
  | some ``ParserDescr.nonReservedSymbol => return .nonReservedSymbol (← text 0) (is 1)
  | some ``ParserDescr.unicodeSymbol => return .unicodeSymbol (← text 0) (← text 1) (is 2)
  | some ``ParserDescr.cat => return .cat (← name 0) (← num 1)
  | some ``ParserDescr.parser => return .parser (← name 0)
  | some ``ParserDescr.nodeWithAntiquot => return .nodeWithAntiquot (← text 0) (← name 1) (← sub 2)
  | some ``ParserDescr.sepBy => return .sepBy (← sub 0) (← text 1) (← sub 2) (is 3)
  | some ``ParserDescr.sepBy1 => return .sepBy1 (← sub 0) (← text 1) (← sub 2) (is 3)
  | _ => none

/-- A syntax that only its own file or section has is in no environment here. So its parser is put back when its command has passed. `own` are the parsers of the file, with
their places. -/
private def withLocal (env : Environment) (opts : Options) (c : Cmd) (own : Array (ConstantInfo × Position)) : IO Environment := do
  let mine := own.filter fun (_, p) => c.holds p
  let isLocal := (c.stx.find? (·.isOfKind ``Term.local)).isSome
  -- A parser that is written by hand counts only with its attribute. Any other one is a part of a syntax.
  if mine.isEmpty || (Cmd.inner c.stx).isOfKind ``Command.declaration && !isLocal then return env
  let state := parserExtension.getState env
  let mut category := `term
  let mut before := false
  for x in c.stx.topDown do
    match x with
    | .atom _ a => before := a == ":"
    | .ident _ _ n _ => do
      if before && state.categories.contains n then category := n
      before := false
    | _ => pure ()
  let mut env := env
  for (d, _) in mine do
    if state.kinds.contains d.name && !isLocal then continue
    let known ← ((mkParserOfConstant state.categories d.name).run { env, opts }).toBaseIO
    let .ok (leading, parser) ← (match known, (d.value? (allowOpaque := true)).bind descriptionOf with
      | .error _, some x => ((fun p => (d.type.isConstOf ``ParserDescr, p)) <$> (compileParserDescr state.categories x).run { env, opts } : IO _).toBaseIO
      | r, _ => pure r) | continue
    for t in parser.info.collectTokens [] do env := parserExtension.addLocalEntry env (.token t)
    env := parserExtension.addLocalEntry env (.kind d.name)
    env := parserExtension.addLocalEntry env (.parser category d.name leading parser 1000)
  return env

/-- The commands of a source. `own` are the parsers that it declares. -/
partial def commandsIn (env : Environment) (file text : String) (own : Array (ConstantInfo × Position)) : IO (Array Cmd) := do
  let ictx := mkInputContext text file
  let (_, start, messages) ← parseHeader ictx
  let ctx : Command.Context := { fileName := file, fileMap := ictx.fileMap, snap? := none, cancelTk? := none }
  let mut state := Command.mkState env messages {}
  let mut ps := start
  let mut out := #[]
  repeat
    let scope := state.scopes.head!
    let parse (env : Environment) := parseCommand ictx { env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls } ps {}
    let firstError (log : MessageLog) : Option Position := log.toList.findSome? fun m => if m.severity == .error then some m.pos else none
    let mut (stx, next, log) := parse state.env
    let mut env := state.env
    -- Each word that is taken out moves the error on, or it was not the word.
    for _ in [0:6] do
      let some p := firstError log | break
      let some w := wordAt ictx env (ictx.fileMap.ofPosition p) | break
      env := withoutWord env w
      let (stx', next', log') := parse env
      unless (firstError log').all p.lt do break
      (stx, next, log) := (stx', next', log')
    ps := next
    let at_ (p : Option String.Pos.Raw) : Position := ictx.fileMap.toPosition (p.getD ps.pos)
    let c : Cmd := { stx, first := at_ stx.getPos?, last := at_ stx.getTailPos?, options := scope.opts, broken := (firstError log).isSome }
    if isTerminalCommand stx then break
    out := out.push c
    -- Lean does not know an option of the project here, because no `initialize` of it runs.
    if stx.isOfKind ``Command.set_option then
      state := { state with scopes := state.scopes.modifyHead fun s => { s with opts := s.opts.insert stx[1].getId (.ofBool true) } }
    else if scoping.contains stx.getKind then
      if let .ok (_, s) ← (((Command.elabCommand stx).run ctx).run { state with messages := {} }).toBaseIO then state := s
    else state := { state with env := ← withLocal state.env scope.opts c own }
  return out
