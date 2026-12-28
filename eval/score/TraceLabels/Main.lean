module

import TraceLabels

open TraceLabels

def usage : String := "usage: trace-labels
Run it from the repository root, after eval/oracle/trace/fetch-pins.sh."

/-- Rows that the labels call unique and the rules do not confirm. In `production` a file binds the same
variable for the workload `billing`, and no file says which program `billing` runs. It could be the
caller's, so the target stays open (`Mitos.Rules.Binding.programDebt`). -/
def openTargets : List Difference :=
  (["base call-orders production", "base call-payments production", "two-connections call-live production",
      "duplicate-binding call-orders production", "one-support-withdrawn call-orders production"].flatMap
    fun t => [t ++ " destination", t ++ " source"]) ++
  ["unknown-operation invoke-dynamic production destination",
    "no-selected-registration call-orders production destination",
    "skipped-registration call-orders production destination"] |>.map (⟨.notConfirmed, ·⟩)

/-- The labels say that nothing maps the probe's address to a service. The rules look for that in one
environment, and these questions select none, so that is the reason that they give. -/
def noEnvironment : List Difference :=
  ["base call-probe - destination", "run-pins call-probe - destination"].map (⟨.reasons, ·⟩)

/-- What a file about `billing` would say. With it, no row may differ. -/
def billing : Source :=
  ⟨"deploy", "production/billing.yaml",
    "environment: production\nworkload: billing\nprogram: example.test/billing/cmd/billing\n"⟩

/-- Prints one comparison. It holds when the differences are exactly the `known` ones and no answer is
falsely unique. -/
def compare (title : String) (l : Labels) (more : List Source) (reading : Bool)
    (known : List Difference) : IO Bool := do
  let rows := (← l.cases.mapM (l.compareCase more)).flatten
  let found := rows.flatMap (·.found) ++ (← if reading then l.compareReading else pure [])
  IO.println s!"### {title}\n"
  IO.println "| Question | Asked | Labelled supports | Labelled unique | Confirmed | Rows that differ |"
  IO.println "|---|---|---|---|---|---|"
  for (q, _) in topics do
    let mine := rows.filter (·.question == q)
    let counts := [mine.length, (mine.map (·.answers)).sum, mine.countP (·.labelled),
      mine.countP (·.confirmed), mine.countP (!·.found.isEmpty)]
    IO.println s!"| {q} | {" | ".intercalate (counts.map toString)} |"
  let wrong := found.countP (·.1.kind == .falseUnique)
  IO.println s!"\nFalse unique answers: {wrong}.\n"
  let gone := known.filter fun d => !found.any (·.1 == d)
  for (d, why) in found do
    IO.println s!"- {if known.contains d then "known" else "NEW"}: {d.kind.show}: {d.where_}: {why}"
  for u in rows.flatMap (·.unseen) do IO.println s!"- outside the pins, so no scan can show it: {u}"
  for d in gone do IO.println s!"- GONE: {d.kind.show}: {d.where_}: listed as known, and not there"
  IO.println ""
  return wrong == 0 && gone.isEmpty && found.all fun (d, _) => known.contains d

public def main : List String → IO UInt32
  | [] => do
    try
      let dir : System.FilePath := "eval/oracle/trace/testdata"
      let status ← Labels.load (dir / "status")
      let probe ← Labels.load (dir / "kubernetes")
      let same ← [compare "status" status [] true openTargets,
        compare "status, with a file that gives the program of `billing`" status [billing] true [],
        -- Its labels name the places that bear on the probe, and not all that the plugins read.
        compare "kubernetes" probe [] false noEnvironment].mapM id
      return if same.all id then 0 else 1
    catch e => IO.eprintln s!"trace-labels: {e}"; return 2
  | _ => do IO.eprintln usage; return 2
