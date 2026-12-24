module

public import RunTest.Suite.LeanHeader
public import Plugins.LeanImport
public import Mitos.Core.Spec.Rules.LeanImport

public section

/-!
`lean-imports differential` (#1390): the `LeanImport` plugin, which a scan runs, against the pilot's
reader `MitosRun.LeanPilot.readHeader` and the two parsers of the pinned toolchain,
`Lean.Parser.parseHeader` and Lake's `Lean.parseImports'`, on the texts of the runner's `LeanHeader`
suite: its pinned cases and 40,000 headers from its fixed seed.

What fails the run:

* the plugin reads a header with no gap, Lean reads it too, and the two differ in an import, a flag,
  the place of a token or the end;
* the plugin reads a header with no gap that Lean refuses and Lake reads other imports;
* the plugin calls a header invalid that Lean accepts;
* the plugin calls a header unsupported that Lean and Lake both accept with the same imports, that
  both take as a `module` or both do not, and that has no byte order mark;
* the plugin and the pilot both read a header and give other imports.

What is counted and does not fail: a header with no gap that Lean refuses, where Lake reads the same
imports or none, which is the model's stated gap (`Models.LeanImport`); and a header that one of the
plugin and the pilot refuses and the other reads, since their stated gaps differ (#1509).

The comparison is glue around partial functions of Lean and Lake, which no theorem reaches.
-/

namespace LeanImports.Differential

open Lean RunTest.Suite.LeanHeader

/-- What the plugin found in a file: a gap, by its type, or the header and its imports. -/
inductive Read where
  | gap (type : String)
  | ok (isModule : Bool) (isPrelude : Bool) (imports : List Mitos.Observation) (stop : Nat)
    (spans : List (Nat × Nat))

def fieldSpan (f : Mitos.Field) : Nat × Nat := (f.span.start, f.span.start + f.span.len)

def plugin (s : String) : Read :=
  let obs := LeanImport.extractor.run s
  match obs.find? fun o => o.type != "lean.import" && o.type != "lean.header" with
  | some g => .gap g.type
  | none =>
    let header := obs.find? (·.type == "lean.header")
    let has (n : String) := (header.bind (·.field? n)).isSome
    let imports := obs.filter (·.type == "lean.import")
    let stop := ((header.bind (·.field? "end")).map (·.span.start)).getD 0
    -- The tokens of the header in file order: `module`, `prelude`, then each import's fields.
    let headerTokens := ["module", "prelude"].filterMap fun n => (header.bind (·.field? n)).map fieldSpan
    let spans := headerTokens ++ imports.flatMap fun o => (o.fields.map fieldSpan).mergeSort (·.1 ≤ ·.1)
    .ok (has "module") (has "prelude") imports stop spans

/-- The plugin's imports as Lean says them, the implicit ones first. -/
def seen (isModule isPrelude : Bool) (imports : List Mitos.Observation) : List Seen :=
  (if isPrelude then [] else [⟨`Init, false, false, true⟩, ⟨`Init, true, false, true⟩]) ++
    imports.map fun o =>
      let has (n : String) := (o.field? n).isSome
      let m := ((o.field? "name").bind fun f => Mitos.Rules.LeanImport.decode f.text).getD []
      ⟨nameOf m, has "meta", has "all", has "public" || !isModule⟩

/-- The pilot's imports, as `RunTest.Suite.LeanHeader.ours` says them. -/
def pilot (s : String) : Option (List Seen) :=
  match MitosRun.LeanPilot.readHeader s.toUTF8 with
  | .ok h => some (ours h)
  | .error _ => none

/-- Whether Lean and Lake both take the text as a `module`, or both do not. A text such as `modules`
starts a module for Lake and not for Lean, which changes the flags of every import. -/
def sameModule (s : String) : IO Bool := do
  let (stx, _, _) ← Parser.parseHeader (Parser.mkInputContext s "<header>")
  let leanModule := stx.raw[0].getArgs.size > 0
  try return (← parseImports' s "<header>").isModule == leanModule
  catch _ => return false

inductive Verdict where
  | agreed
  | gap
  | invalid
  | unsupported
  | wrong (why : String)

def judge (s : String) : IO Verdict := do
  let lean? ← lean s
  let lake? ← lake s
  match plugin s with
  | .gap "lean.header-invalid" =>
    return if lean?.isSome then .wrong "the plugin calls it invalid and Lean reads it" else .invalid
  | .gap "lean.header-unsupported" =>
    let bom := s.toList.head? == some '\uFEFF'
    let same ← sameModule s
    return match lean?, lake? with
      | some (imports, _, _), some fast =>
        if imports == fast && same && !bom then
          .wrong "the plugin calls it unsupported and Lean and Lake agree"
        else .unsupported
      | _, _ => .unsupported
  | .gap t => return .wrong s!"the plugin gives the gap {t}"
  | .ok isModule isPrelude imports stop spans =>
    let ours := seen isModule isPrelude imports
    match lean? with
    | none =>
      return match lake? with
        | some fast => if fast == ours then .gap else .wrong s!"Lean refuses it and Lake reads {repr fast}"
        | none => .gap
    | some (lean, leanSpans, leanStop) =>
      let cs := s.toList
      if lean != ours then return .wrong s!"Lean reads {repr lean}"
      if leanSpans != spans.map fun (a, b) => (normal cs a, normal cs b) then
        return .wrong s!"Lean's tokens are at {leanSpans}, the plugin's at {spans}"
      if leanStop != normal cs stop then return .wrong s!"Lean stops at {leanStop}, the plugin at {stop}"
      return .agreed

def texts : List String := cases.map (·.1) ++ generate 20000 1390 ++ generateLoose 20000 1390

/-- Runs the comparison, prints what it found, and says whether nothing failed. -/
def run : IO Bool := do
  let mut agreed := 0
  let mut gaps := 0
  let mut invalid := 0
  let mut unsupported := 0
  let mut pilotSame := 0
  let mut pilotOther := 0
  let mut wrong : List String := []
  for s in texts do
    match ← judge s with
    | .agreed => agreed := agreed + 1
    | .gap => gaps := gaps + 1
    | .invalid => invalid := invalid + 1
    | .unsupported => unsupported := unsupported + 1
    | .wrong why => wrong := s!"{repr s}: {why}" :: wrong
    let mine := match plugin s with
      | .ok m p is _ _ => some (seen m p is)
      | .gap _ => none
    match mine, pilot s with
    | some a, some b => if a == b then pilotSame := pilotSame + 1 else
        wrong := s!"{repr s}: the pilot reads {repr b}, the plugin {repr a}" :: wrong
    | none, none => pilotSame := pilotSame + 1
    | _, _ => pilotOther := pilotOther + 1
  IO.println s!"Texts: {texts.length}. The plugin reads {agreed} as Lean does, calls {invalid} invalid and {unsupported} unsupported, and reads {gaps} that Lean refuses, in its stated gap."
  IO.println s!"The plugin and the pilot agree on {pilotSame}, and one of them refuses what the other reads in {pilotOther}."
  IO.println s!"Differences that fail: {wrong.length}."
  for w in wrong.reverse.take 20 do IO.println s!"- {w}"
  return wrong.isEmpty

end LeanImports.Differential
