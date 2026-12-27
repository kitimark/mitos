-- Append this to ../Sketch.lean, then: lean --run <file> <ledger.tsv> <questions.tsv>. A question is an id and changed files.
open Mitos in
def main (args : List String) : IO Unit := do
  let [led, asks] := args | throw (.userError "usage")
  let mut units := []; let mut links : List Link := []
  for l in (← IO.FS.lines led) do
    match l.splitOn "\t" with
    | "U" :: us => units := us
    | ["L", u, r, a, b] => links := ⟨u, r, [a], [b], ⟨"mitos", a, "", 0, 0, ""⟩, "trial"⟩ :: links
    | _ => pure ()
  let silent := ["names-path", "reads-file"]
  let steps := checks.steps.filter fun s => !silent.contains s.rel
  let rels := (steps.map (·.rel)).eraseDups
  let L : Ledger := ⟨units, units.flatMap fun u => rels.map fun r => ⟨u, r, ["trial"], .tool, "", []⟩, links⟩
  let I := index L.links
  for l in (← IO.FS.lines asks) do
    let id :: fs := l.splitOn "\t" | continue
    let mut out : List String := []
    let start := fs.map fun f => (⟨"file", [f]⟩ : State)
    let hs := search I steps 5000 start start
    if !grounded I steps start hs then throw (.userError "refused")
    out := ((hs.map (·.after)).filter (·.point == "runs")).eraseDups.map fun s => " @ ".intercalate s.vars
    let a : Answer := ⟨start.headD ⟨"", []⟩, hs, true, []⟩
    let stuck := ({ a with start := start.headD ⟨"", []⟩ }.stuck checks) ++ (start.drop 1).filter fun s => !hs.any (·.before == s)
    unless stuck.isEmpty do out := out ++ [s!"STUCK {stuck.length}: {" ".intercalate ((stuck.take 3).flatMap (·.vars))}"]
    IO.println s!"{id}\t{fs.length}\t{" | ".intercalate out}"
