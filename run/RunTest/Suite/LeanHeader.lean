module

public import MitosRun.LeanPilot.Header
public import Lean

/-!
`MitosRun.LeanPilot.readHeader` against the two parsers of the pinned toolchain:
`Lean.Parser.parseHeader`, which builds a file, and `Lean.parseImports'`, which Lake plans the build
with. No theorem can state what those partial functions do, so the suite runs them.

* A header that the reader accepts is read the same way by both: the same imports in the same order
  with the same flags, and for Lean the same bytes for every token and for the end.
* The reader's list of reserved words is the one in the toolchain's token table.
* `cases` pins one file for each problem and for each form that once needed care.

The generated headers come from a fixed seed, so a failure repeats. A Lean bump that changes the
grammar fails here.
-/

public section

namespace RunTest.Suite.LeanHeader

open Lean MitosRun.LeanPilot

/-- One import as all three readers can say it. -/
structure Seen where
  module : Name
  isMeta : Bool
  isAll : Bool
  isExported : Bool
  deriving BEq, Repr

def ofImport (i : Lean.Import) : Seen := ⟨i.module, i.isMeta, i.importAll, i.isExported⟩

def nameOf (m : List String) : Name := m.foldl .str .anonymous

/-- What the reader says, the implicit imports first. Those are always exported. A written import is
exported when it is `public` or the file is not a `module`. -/
def ours (h : Header) : List Seen :=
  h.implicit.map (fun i => ⟨nameOf i.module, i.isMeta, false, true⟩) ++
    h.imports.map fun i => ⟨nameOf i.module, i.isMeta.isSome, i.isAll.isSome,
      i.isPublic.isSome || h.isModule.isNone⟩

/-- A byte of the file as Lean counts it, after it turned each CRLF into LF. -/
def normal (cs : List Char) (at_ : Nat) : Nat := Id.run do
  let mut pos := 0
  let mut dropped := 0
  let mut cs := cs
  while pos < at_ do
    match cs with
    | [] => return at_ - dropped
    | c :: rest =>
      if c == '\r' && rest.head? == some '\n' then dropped := dropped + 1
      pos := pos + c.utf8Size
      cs := rest
  return at_ - dropped

/-- Lean's reading: the imports, the bytes of each token and the end, or `none` for an error. -/
def lean (s : String) : IO (Option (List Seen × List (Nat × Nat) × Nat)) := do
  let (stx, state, log) ← Parser.parseHeader (Parser.mkInputContext s "<header>")
  if log.hasErrors then return none
  let raw := stx.raw
  let leaves := (raw[0].getArgs ++ raw[1].getArgs).toList ++
    raw[2].getArgs.toList.flatMap fun i =>
      (i[0].getArgs ++ i[1].getArgs ++ #[i[2]] ++ i[3].getArgs ++ #[i[4]]).toList
  let spans := leaves.filterMap fun t => do
    let a ← t.getPos?
    let b ← t.getTailPos?
    return (a.byteIdx, b.byteIdx)
  return some ((Elab.HeaderSyntax.imports stx).toList.map ofImport, spans, state.pos.byteIdx)

def lake (s : String) : IO (Option (List Seen)) := do
  try return some ((← parseImports' s "<header>").imports.toList.map ofImport)
  catch _ => return none

inductive Verdict where
  | agreed
  | refused
  /-- The gap that `Header` states: Lean refuses the token after a header with no import,
and Lake reads no import there either. -/
  | gap
  | wrong (why : String)

/-- Whether the file has no import and no `prelude`, and its first token after the header is not a
word. -/
def inGap (s : String) (h : Header) : Bool :=
  h.imports.isEmpty && h.isPrelude.isNone && match (s.toUTF8.extract h.stop s.utf8ByteSize) with
    | rest => match String.fromUTF8? rest with
      | some rest => (rest.toList.head?.any fun c => !startsPart c)
      | none => false

def judge (s : String) : IO Verdict := do
  match readHeader s.toUTF8 with
  | .error _ => return .refused
  | .ok h =>
    let some (imports, spans, stop) ← lean s
      | return if inGap s h && (← lake s) == some (ours h) then .gap else .wrong "Lean refuses it"
    let some fast ← lake s | return .wrong "Lake refuses it"
    let cs := s.toList
    if imports != ours h then return .wrong s!"Lean reads {repr imports}"
    if fast.length != (ours h).length || fast != ours h then return .wrong s!"Lake reads {repr fast}"
    if spans != h.tokens.map (fun t => (normal cs t.start, normal cs t.stop)) then
      return .wrong s!"Lean's tokens are at {spans}"
    if stop != normal cs h.stop then return .wrong s!"Lean stops at {stop}, not {normal cs h.stop}"
    return .agreed

/-! ## Generated headers -/

def words : Array String := #["module", "prelude", "public", "meta", "import", "all"]

def names : Array String := #["A", "B.C", "«A.B»", "A.«b c».D", "A.«..».M", "É.δ₁", "_x'", "A!", "«»", "a",
  "def", "Type", "importA", "allA", "metaimport", "public", "A.", "A..B", ".A", "1", "A.1", "«x", "λ", "A.import",
  "«import»", "binop%", "A«B»", "«a\r\nb»", "module.x"]

def gaps : Array String := #[" ", " ", " ", " ", " ", "\n", "\n", "\r\n", "  ", "-- c\n", " /- x -/ ", "/- /- -/ - / -/",
  "\n-- import No\n", "/-é-/", ""]

def rareGaps : Array String := #["\t", "\r", "/-- d -/", "/-! d -/", "/--/", "/-", "/", "-", "\uFEFF", "--", "/-/ -/", "/-\t-/"]

def tails : Array String := #["", "", "\n", "\ndef x := 1", "\npublic section", "\npublic def x := 1", "\nmeta def y := 1",
  "\n@[simp] theorem t : 1 = 1 := rfl", "\n/-- d -/ def x := 1", "\nnamespace A", "\nmetaFoo x", "\npublicmeta import A",
  "\nalloc x", "\n«x» y", "\n#eval 1"]

abbrev Gen := StateM Nat

def below (n : Nat) : Gen Nat := do
  let s := ((← get) * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  set s
  return s / 2 ^ 33 % n

def pick (xs : Array String) : Gen String := return xs[← below xs.size]?.getD ""

def often (n : Nat) (x : Gen String) : Gen String := do if (← below 100) < n then x else return ""

def gap : Gen String := do if (← below 60) == 0 then pick rareGaps else pick gaps

def name : Gen String := do if (← below 5) == 0 then pick names else return names[← below 10]?.getD "A"

def importText (isModule : Bool) : Gen String := do
  let odds := if isModule then 25 else 3
  let pub ← often odds (return "public" ++ (← gap))
  let isMeta ← often odds (return "meta" ++ (← gap))
  let isAll ← often (if pub.isEmpty then odds else 5) (return "all" ++ (← gap))
  return pub ++ isMeta ++ "import" ++ (← gap) ++ isAll ++ (← name) ++ (← gap)

/-- Mostly a well-formed header, and sometimes loose words. -/
def headerText : Gen String := do
  if (← below 8) == 0 then
    let mut s := ""
    for _ in [0:← below 9] do
      s := s ++ (← if (← below 3) == 0 then name else pick words) ++ (← gap)
    return s
  let isModule := (← below 2) == 0
  let mut s ← often 30 gap
  if isModule then s := s ++ "module" ++ (← gap)
  s := s ++ (← often 10 (return "prelude" ++ (← gap)))
  for _ in [0:← below 5] do s := s ++ (← importText isModule)
  return s ++ (← pick tails)

def generate (n : Nat) (seed : Nat) : List String :=
  ((List.range n).mapM (fun _ => headerText) : Gen _).run' seed |>.run

def pieces : Array String := #["import ", "import A", "import A", "A", "B", ".", "-", "-", "/", "/", "/-", "/-", "-/", "-/",
  "--", "!", " ", " ", "\n", "\n", "\t", "\r\n", "module\n", "public ", "é", "#eval", "0x", "'"]

/-- Loose pieces, so that comments start, nest and end in every way. -/
def looseText : Gen String := do
  let mut s ← often 50 (return "/-")
  for _ in [0:2 + (← below 9)] do s := s ++ (← pick pieces)
  return s ++ (← often 50 (return "\nimport B\n"))

def generateLoose (n : Nat) (seed : Nat) : List String :=
  ((List.range n).mapM (fun _ => looseText) : Gen _).run' seed |>.run

/-! ## The checks -/

/-- A text and what the reader says: its problem, or each module with the byte of its name. -/
def cases : List (String × Except (String × Nat) (List (List String × Nat))) :=
  [("import A.B\nimport A.B", .ok [(["A", "B"], 7), (["A", "B"], 18)]),
   ("/- /- import No -/ -/ import «A.B».C -- import No\ndef x := 1", .ok [(["A.B", "C"], 29)]),
   ("-- é\nimport B", .ok [(["B"], 13)]),
   ("/-- doc -/ import A", .ok []),
   ("public def x := 1", .ok []),
   ("import A\r\nimport B", .ok [(["A"], 7), (["B"], 17)]),
   ("/-/- x -/\nimport C\n\n/- y -/\n-- -/\nimport B", .ok [(["C"], 17), (["B"], 41)]),
   ("/-/- x -/ import A -/\nimport B", .ok [(["A"], 17)]),
   ("/-/-/ import B", .ok [(["B"], 13)]),
   ("/-/ import B", .error ("invalid:open-comment", 0)),
   ("import A--c\nimport B/-c-/import C", .ok [(["A"], 7), (["B"], 19), (["C"], 32)]),
   ("import A- /- x", .error ("unsupported:name-boundary", 8)),
   ("import A-\t", .error ("unsupported:name-boundary", 8)),
   ("import A/-- d -/ def x := 1", .error ("unsupported:name-boundary", 8)),
   ("#eval\t1", .ok []),
   ("importA.B", .error ("unsupported:glued-keyword", 0)),
   ("modules", .error ("unsupported:glued-keyword", 0)),
   ("module public metaimport A", .error ("unsupported:glued-keyword", 14)),
   ("\uFEFFimport A", .error ("unsupported:byte-order-mark", 0)),
   ("import «a\r\nb»", .error ("unsupported:line-break-in-name", 7)),
   ("import A%", .error ("unsupported:name-boundary", 8)),
   ("import A\npublic import B", .error ("invalid:modifier-without-module", 9)),
   ("module public import all B", .error ("invalid:public-import-all", 21)),
   ("import def", .error ("invalid:missing-name", 0)),
   ("import A.", .error ("invalid:trailing-dot", 8)),
   ("import A.«b", .error ("invalid:open-escape", 9)),
   ("import A /- /- -/", .error ("invalid:open-comment", 9)),
   ("def\tx := 1", .error ("invalid:tab", 3)),
   ("import\tA", .error ("invalid:tab", 6)),
   ("import A\rimport B", .error ("invalid:carriage-return", 8))]

def seen (b : ByteArray) : Except (String × Nat) (List (List String × Nat)) :=
  match readHeader b with
  | .error e => .error (e.kind.label, e.at_)
  | .ok h => .ok (h.imports.map fun i => (i.module, i.name.start))

def same : Except (String × Nat) (List (List String × Nat)) →
    Except (String × Nat) (List (List String × Nat)) → Bool
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

/-- The words of the toolchain's token table that the reader could read as a one-part name. -/
def tableWords : IO (List String) := do
  let table := Parser.Module.updateTokens (Parser.getTokenTable (← mkEmptyEnvironment))
  return table.values.toList.filter fun w => match w.toList with
    | c :: cs => isIdFirst c && cs.all isIdRest
    | [] => false

def checks : IO (List (String × Bool)) := do
  let mut results := cases.map fun (text, want) => (s!"reads {repr text}", same (seen text.toUTF8) want)
  results := results ++ [("a byte that is not UTF-8 is found",
    same (seen ("import A".toUTF8.push 0xff)) (.error ("invalid:not-utf8", 8)))]
  let table ← tableWords
  results := results ++
    [("the reserved words are those of Lean's token table",
      table.all reservedWords.contains && reservedWords.all table.contains)]
  let shaped := cases.map (·.1) ++ generate 20000 1390
  let texts := shaped ++ generateLoose 20000 1390
  let read := shaped.countP fun s => match readHeader s.toUTF8 with
    | .ok h => !h.imports.isEmpty
    | .error _ => false
  let mut agreed := 0
  let mut gaps := 0
  let mut wrong := []
  for text in texts do
    match ← judge text with
    | .agreed => agreed := agreed + 1
    | .refused => pure ()
    | .gap => gaps := gaps + 1
    | .wrong why => wrong := (s!"{repr text}: {why}", false) :: wrong
  return results ++ wrong.take 5 ++
    [(s!"Lean and Lake agree with the reader on every header it accepts, of {texts.length}, but for {gaps} in the stated gap",
      wrong.isEmpty),
     (s!"the reader accepts {agreed} of them, and at least a third", texts.length ≤ 3 * agreed),
     (s!"it reads an import in {read} of the {shaped.length} shaped ones, and at least a third",
       shaped.length ≤ 3 * read)]

end RunTest.Suite.LeanHeader
