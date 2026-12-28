module

import LeanImports
import LeanImports.Differential
import LeanImports.Impact

open LeanImports Mitos.LeanProvider MitosRun.LeanPilot

def usage : String := "usage: lean-imports compare <fixture-dir>...
       lean-imports admitted <fixture-dir>...
       lean-imports differential
       lean-imports impact <fixture-dir of eval/oracle/leanimpact/testdata>...
       lean-imports show <fixture-dir> <repository>/<path>
Run it from the repository root, on a fixture of eval/oracle/leanimport/testdata."

def compareFixture (dir : System.FilePath) : IO Bool := do
  let derived := (← (← Fixture.load dir).run).rows
  let labelled ← labelRows dir
  IO.println s!"### {dir}\n\n| Table | Labelled | Matched | Missed | Extra |\n|---|---|---|---|---|"
  let mut same := true
  let mut lines := []
  for (name, want) in labelled do
    let got := (derived.lookup name).getD []
    if want.isEmpty && got.isEmpty then continue
    let d := diff want got
    IO.println s!"| {name} | {want.length} | {d.matched.length} | {d.missed.length} | {d.extra.length} |"
    unless d.missed.isEmpty && d.extra.isEmpty do same := false
    lines := lines ++ d.missed.map (s!"missed {name}: {·}") ++ d.extra.map (s!"extra {name}: {·}")
  let table (t : List (String × List String)) := (t.lookup "outcomes").getD []
  let wrong := falseUnique (table labelled) (table derived)
  let unique := ((table derived).filterMap uniqueKey).length
  IO.println s!"\nUnique answers: {unique}. False unique answers: {wrong.length}.\n"
  for l in lines ++ wrong.map (s!"false unique: {" ".intercalate ·}") do IO.println s!"- {l}"
  return same && wrong.isEmpty

/-- The admitted relation against the labels of `imports`, `answers` and `outcomes`. -/
def admittedFixture (dir : System.FilePath) : IO Bool := do
  let derived ← match ← admittedRows (← Fixture.load dir) with
    | .ok rows => pure rows
    | .error why => throw <| .userError why
  let labelled := (← labelRows dir).filter fun (n, _) => ["imports", "answers", "outcomes"].contains n
  IO.println s!"### {dir}, admitted\n\n| Table | Labelled | Matched | Missed | Extra |\n|---|---|---|---|---|"
  let mut same := true
  let mut lines := []
  for (name, want) in labelled do
    let got := (derived.lookup name).getD []
    if want.isEmpty && got.isEmpty then continue
    let d := diff want got
    IO.println s!"| {name} | {want.length} | {d.matched.length} | {d.missed.length} | {d.extra.length} |"
    unless d.missed.isEmpty && d.extra.isEmpty do same := false
    lines := lines ++ d.missed.map (s!"missed {name}: {·}") ++ d.extra.map (s!"extra {name}: {·}")
  let table (t : List (String × List String)) := (t.lookup "outcomes").getD []
  let wrong := falseUnique (table labelled) (table derived)
  let unique := ((table derived).filterMap uniqueKey).length
  IO.println s!"\nConfirmed answers: {unique}. False unique answers: {wrong.length}.\n"
  for l in lines ++ wrong.map (s!"false unique: {" ".intercalate ·}") do IO.println s!"- {l}"
  return same && wrong.isEmpty

def showFile (dir : System.FilePath) (file : Loc) : IO UInt32 := do
  let result ← (← Fixture.load dir).run
  let some r := result.reads.find? (·.loc == file)
    | IO.eprintln s!"lean-imports: {Loc.show file} is not a Lean file of the fixture"; return 1
  match r.header with
  | .error e =>
    IO.println s!"{Loc.show file} ({r.role.label}): {e.kind.label} at byte {e.at_}, so it supports no import"
  | .ok h =>
    IO.println s!"{Loc.show file} ({r.role.label}): {h.imports.length} imports; implicit: {orDash (", ".intercalate (h.implicit.map Implicit.show))}"
    for (index, i) in importsOf [r] file do
      let words := " ".intercalate (i.tokens.map fun t => String.ofList t.text)
      IO.println s!"\n{index}. `{words}`, name at bytes {i.name.start}+{i.name.span.len}"
      for b in result.built do
        for a in b.asked.filter fun a => a.file == file && a.index == index do
          IO.println s!"   in context {b.name}: {outcomeCell a.answer.outcome}{if a.answer.unique then ", unique" else ""}"
          for (t, f) in a.answer.witnesses do IO.println s!"     {targetKey t} -> {Loc.show f}"
          for why in a.answer.reasons do IO.println s!"     missing: {reasonCell why}"
      for a in result.orphans.filter fun a => a.file == file && a.index == index do
        IO.println s!"   {", ".intercalate (a.answer.reasons.map reasonCell)}"
    for b in result.built.filter fun b => b.asked.any (·.file == file) do
      let gaps := b.packages.filter (·.package.mapping != .toml)
      unless b.context.complete do IO.println s!"\nContext {b.name} does not hold every file."
      if gaps.isEmpty && !linked b.context.packages then
        IO.println s!"\nContext {b.name}: the manifest does not list exactly the packages that Lake loads, so no answer is unique."
      for p in gaps do
        IO.println s!"Context {b.name}, package {p.package.name}: {p.problem.getD "its Lake file is a program; only reviewed declarations count"}"
  return 0

public def main : List String → IO UInt32
  | "compare" :: d :: ds => do
    try
      let same ← (d :: ds).mapM fun d => compareFixture d
      return if same.all id then 0 else 1
    catch e => IO.eprintln s!"lean-imports: {e}"; return 2
  | "admitted" :: d :: ds => do
    try
      let same ← (d :: ds).mapM fun d => admittedFixture d
      return if same.all id then 0 else 1
    catch e => IO.eprintln s!"lean-imports: {e}"; return 2
  | "impact" :: d :: ds => do
    try
      let same ← (d :: ds).mapM fun d => LeanImports.Impact.compareFixture d
      return if same.all id then 0 else 1
    catch e => IO.eprintln s!"lean-imports: {e}"; return 2
  | ["differential"] => do
    try return if ← LeanImports.Differential.run then 0 else 1
    catch e => IO.eprintln s!"lean-imports: {e}"; return 2
  | ["show", dir, file] => do
    match locOfText file with
    | some l => try showFile dir l catch e => IO.eprintln s!"lean-imports: {e}"; return 2
    | none => IO.eprintln usage; return 2
  | _ => do IO.eprintln usage; return 2
