import Lean.Elab.Import
import Lean.Elab.ParseImportsFast

/-! `lean --run leanheader.lean <file>...` prints one JSON line for each Lean file, in order:
`{"observations":[{"type":"lean.import","fields":[["import","import"],["name","A"]]},...]}` or
`{"refused":"..."}`. README.md, "The truth of each oracle", is the contract.

Every word and place comes from Lean's `parseHeader` and from Lake's `parseImports'`. It shares no
code with the model `Models.LeanImport`. -/

open Lean Parser

namespace LeanHeader

/-- A field: its name, where it starts in the file's bytes, and its text. -/
abbrev Field := String × Nat × String

structure Found where
  type : String
  fields : List Field
  deriving BEq, Repr

/-- The byte offset in `src` of a place in `src.crlfToLf`, which is the text that Lean parses. -/
def rawOffset (src : String) (pos : String.Pos.Raw) : Nat := Id.run do
  let mut raw := 0
  let mut left := pos.byteIdx
  let mut cs := src.toList
  while left > 0 do
    match cs with
    | '\r' :: '\n' :: rest => raw := raw + 2; left := left - 1; cs := rest
    | c :: rest => raw := raw + c.utf8Size; left := left - c.utf8Size; cs := rest
    | [] => left := 0
  return raw

def slice (src : String) (first last : Nat) : String :=
  (String.fromUTF8? (src.toUTF8.extract first last)).getD ""

def field (src name : String) (first last : String.Pos.Raw) : Field :=
  let first := rawOffset src first
  (name, first, slice src first (rawOffset src last))

structure Setup where
  src : String
  input : InputContext
  env : Environment
  tokens : TokenTable

def Setup.run (s : Setup) (p : ParserFn) (pos : String.Pos.Raw := 0) : ParserState :=
  p.run s.input { env := s.env, options := {} } s.tokens
    { mkParserState s.input.inputString with pos }

/-- The name or keyword at `pos`, as Lean scans it, or else one character. -/
def Setup.pointer (s : Setup) (pos : String.Pos.Raw) : Field :=
  let word := s.run (rawIdentFn (includeWhitespace := false)) pos
  if !s.input.atEnd pos && !word.hasError then field s.src "at" pos word.pos
  else
    let first := min (rawOffset s.src pos) s.src.utf8ByteSize
    ("at", first, slice s.src first (first + (String.Pos.Raw.get s.src ⟨first⟩).utf8Size))

def Setup.token (s : Setup) (name : String) (stx : Syntax) : List Field :=
  match stx.getPos?, stx.getTailPos? with
  | some first, some last => [field s.src name first last]
  | _, _ => []

/-- The place where Lean stops: the first error of the parser, or else its first message, which is
about a modifier. An error in a comment is at the end of the file. -/
def Setup.stop? (s : Setup) (state : ParserState) (messages : MessageLog) :
    IO (Option String.Pos.Raw) := do
  if let some (pos, _, err) := state.allErrors[0]? then
    if err.unexpected == "unterminated comment" then return some s.input.endPos
    return some pos
  return messages.toList.head?.map fun m => s.input.fileMap.ofPosition m.pos

/-- The first place where Lake reads another header. `next` is the place after `module`. -/
def lakeDiffers? (src : String) (lean : ModuleHeader) (prelude : Bool) (next : String.Pos.Raw)
    (names : Array String.Pos.Raw) (last : String.Pos.Raw) : Option String.Pos.Raw := Id.run do
  let lake := ParseImports.main src (ParseImports.whitespace src {})
  if lake.isModule != lean.isModule then return some next
  let same := (lean.imports.toList.zip lake.imports.toList).takeWhile fun (a, b) => a == b
  if lake.error?.isNone && lean.imports.size == lake.imports.size
      && same.length == lean.imports.size then return none
  let implicit := if prelude then 0 else 2
  if same.length < implicit then return some next
  return some (names[same.length - implicit]?.getD last)

def read (src : String) : IO (Except String (List Found)) := do
  if src.startsWith "\uFEFF" then
    return .ok [⟨"lean.header-unsupported", [("at", 0, "\uFEFF")]⟩]
  let input := mkInputContext src "file.lean"
  let env ← mkEmptyEnvironment
  let s : Setup := { src, input, env, tokens := Module.updateTokens (getTokenTable env) }
  let state := s.run (andthenFn whitespace Module.header.fn)
  let (stx, parser, messages) ← parseHeader input
  if let some pos ← s.stop? state messages then
    return .ok [⟨"lean.header-invalid", [s.pointer pos]⟩]
  match stx with
  | `(Module.header| $[module%$moduleTk]? $[prelude%$preludeTk]? $importsStx*) =>
    let mut found := []
    let mut names := #[]
    for i in importsStx do
      match i with
      | `(Module.import| $[public%$p]? $[meta%$m]? import%$site $[all%$a]? $x) =>
        let optional name (tk : Option Syntax) := (tk.map (s.token name)).getD []
        found := ⟨"lean.import", optional "public" p ++ optional "meta" m ++ s.token "import" site ++
          optional "all" a ++ s.token "name" x⟩ :: found
        names := names.push (x.raw.getPos?.getD 0)
      | _ => return .error "an import of another form"
    let next := match moduleTk with
      | some tk => tk.getTrailingTailPos?.getD 0
      | none => (s.run whitespace).pos
    let lean : ModuleHeader := { imports := Elab.headerToImports stx, isModule := moduleTk.isSome }
    if let some pos := lakeDiffers? src lean preludeTk.isSome next names parser.pos then
      return .ok [⟨"lean.header-unsupported", [s.pointer pos]⟩]
    let end' := field src "end" parser.pos parser.pos
    return .ok (found.reverse ++ [⟨"lean.header", end' :: (moduleTk.map (s.token "module")).getD [] ++
      (preludeTk.map (s.token "prelude")).getD []⟩])
  | _ => return .error "a header of another form"

def Found.json (f : Found) : Json :=
  .mkObj [("type", f.type), ("fields", .arr (f.fields.map fun (name, _, text) =>
    .arr #[.str name, .str text]).toArray)]

end LeanHeader

def main (files : List String) : IO Unit := do
  for file in files do
    let answer ← match String.fromUTF8? (← IO.FS.readBinFile file) with
      | some src => LeanHeader.read src
      | none => pure (.error "the file is not UTF-8")
    let line := match answer with
      | .ok found => Json.mkObj [("observations", .arr (found.map LeanHeader.Found.json).toArray)]
      | .error why => Json.mkObj [("refused", why)]
    IO.println line.compress
