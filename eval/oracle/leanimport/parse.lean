import Lean.Elab.Import
import Lean.Elab.ParseImportsFast

/-! `lean --run parse.lean <file>...` prints what Lean's own header parsers read, for
`leanimport_test.go` to compare with the labels. Offsets are bytes of the original file, so a CRLF
that Lean normalizes is counted back in. README.md, "The comparison", is the contract. -/

open Lean Parser

/-- The raw offset of each offset in the text that Lean reads after it turns CRLF into LF. -/
def rawOffsets (raw : ByteArray) : Array Nat := Id.run do
  let mut out := #[]
  for i in [0:raw.size] do
    unless raw[i]! == 13 && i + 1 < raw.size && raw[i + 1]! == 10 do out := out.push i
  return out.push raw.size

def row (cells : List String) : IO Unit := IO.println ("\t".intercalate cells)

/-- A token as `byte:text`, the form of the label tables. -/
def cell (raw : ByteArray) (offs : Array Nat) (stx : Syntax) : String :=
  match stx.getPos?, stx.getTailPos? with
  | some a, some b =>
    let first := offs[a.byteIdx]!
    let last := offs[b.byteIdx - 1]!
    s!"{first}:{String.fromUTF8! (raw.extract first (last + 1))}"
  | _, _ => "-"

def components (n : Name) : String := "|".intercalate (n.components.map (·.getString!))

def flags (i : Import) : List String :=
  [if i.isMeta then "meta" else "-", if i.importAll then "all" else "-"]

def show1 (path : String) : IO Unit := do
  let raw ← IO.FS.readBinFile path
  let some text := String.fromUTF8? raw
    | row ["file", path, "invalid", "-", "-", "-"]
      row ["lake", path, "error"]
  let offs := rawOffsets raw
  let (header, state, log) ← parseHeader (mkInputContext text path)
  let state? := if log.hasErrors then "invalid" else "ok"
  let stx := header.raw
  row ["file", path, state?, cell raw offs stx[0], cell raw offs stx[1], toString offs[state.pos.byteIdx]!]
  unless log.hasErrors do
    for i in stx[2].getArgs do
      row (["import", path] ++ [i[0], i[1], i[2], i[3], i[4]].map (cell raw offs) ++ [components i[4].getId])
    for i in (Elab.HeaderSyntax.imports header).toList.take (if stx[1].isNone then 2 else 0) do
      row (["implicit", path] ++ flags i ++ [components i.module])
  try
    let h ← parseImports' text path
    row ["lake", path, "ok"]
    for i in h.imports do row (["lake-import", path] ++ flags i ++ [components i.module])
  catch _ => row ["lake", path, "error"]

def main (paths : List String) : IO Unit := paths.forM show1
