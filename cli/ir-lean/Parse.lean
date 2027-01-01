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

/-- A syntax that only its own file or section has is in no entry. So its parser is put back when its command has passed. `own` are the parsers of the file, with their places. -/
private def withLocal (env : Environment) (opts : Options) (c : Cmd) (own : Array (Name × Position)) : IO Environment := do
  if (c.stx.find? (·.isOfKind ``Term.local)).isNone then return env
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
  for (n, p) in own do if c.holds p then
    let .ok (leading, parser) ← ((mkParserOfConstant state.categories n).run { env, opts }).toBaseIO | continue
    for t in parser.info.collectTokens [] do env := parserExtension.addLocalEntry env (.token t)
    env := parserExtension.addLocalEntry env (.parser category n leading parser 1000)
  return env

/-- The commands of a source. `own` are the parsers that it declares. -/
partial def commandsIn (env : Environment) (file text : String) (own : Array (Name × Position)) : IO (Array Cmd) := do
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
