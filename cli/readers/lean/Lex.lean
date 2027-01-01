import Lean

/-! # The names in a source that Lean has not built

Nothing says which syntax such a file has, so only the tokens of Lean itself are read. Comments and plain texts are none. -/

set_option autoImplicit false

open Lean Parser

/-- A source without its comments, and the parts of each name in it. A plain text is no code, so it is left out too, unless `texts` keeps it. -/
partial def lex (env : Environment) (text : String) (texts : Bool := false) : String × Array String := Id.run do
  let ictx := mkInputContext text "<text>"
  let pmctx : ParserModuleContext := { env, options := {} }
  let table := getTokenTable env
  let run (p : ParserFn) (pos : String.Pos.Raw) : ParserState := p.run ictx pmctx table { cache := initCacheForInput text, pos }
  let mut pos : String.Pos.Raw := 0
  let mut out := ""
  let mut words := #[]
  while !ictx.atEnd pos do
    let start := (run whitespace pos).pos
    let start := if start ≤ pos && (run whitespace pos).errorMsg.isSome then text.rawEndPos else start
    if start != pos then
      out := out ++ (if (String.Pos.Raw.extract text pos start).contains '\n' then "\n" else " ")
      pos := start
      continue
    let c := pos.get text
    -- A text can have code in it, and only the code in front of it says so. What reads as such code counts.
    let coded := if c == '"' then run (interpolatedStrFn termParser.fn) pos else run (tokenFn []) pos
    let s := if coded.errorMsg.isSome && c == '"' then run (tokenFn []) pos else coded
    if s.errorMsg.isSome || s.pos ≤ pos then
      out := out.push c
      pos := pos.next text
      continue
    let stx := s.stxStack.back
    words := words ++ namesIn stx
    if c == '"' && coded.errorMsg.isSome && (stx.isStrLit?.getD "").contains '{' then words := words ++ (lex env (stx.isStrLit?.getD "")).2
    let raw := String.Pos.Raw.extract text pos s.pos
    out := out ++ if !texts && c == '"' && !raw.contains '{' then "\"\"" else raw
    pos := s.pos
  return (out, words)
where
  namesIn (stx : Syntax) : Array String := Id.run do
    let mut out := #[]
    for x in stx.topDown do
      match x with
      | .ident _ _ n _ => out := out ++ (n.components.map fun c => c.toString (escape := false)).toArray
      -- A word that only some syntax has can be a name for another one.
      | .atom _ a => if !a.startsWith "\"" && !a.startsWith "}" && a.any fun c => isIdFirst c then out := out.push (a.dropWhile (!isIdFirst ·)).copy
      | _ => pure ()
    return out

def withoutComments (env : Environment) (text : String) : String := (lex env text (texts := true)).1
