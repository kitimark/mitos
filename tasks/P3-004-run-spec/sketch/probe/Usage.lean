import Mitos.Proofs.Run
import Lean
open Mitos

example (rs : List Run.Reading) : ∀ x ∈ Run.graph Impl.resolve (Run.admit rs),
    ∀ l ∈ x.chain.requirement :: x.chain.via ++ [x.chain.provision],
      ∃ r, rs[l.id]? = some r ∧ l.fact.span.text r.text.toList = some l.fact.ident.key.toList :=
  Run.graph_chain_facts_read Proofs.resolve_sound

def refused (rs : List Run.Reading) : List (Run.Reading × Nat) :=
  let ids := (Run.admit rs).map (·.id)
  rs.zipIdx.filter fun (_, i) => i ∉ ids

structure Blob where
  repo : String
  commit : String
  path : String
  text : String

def readingsOf (b : Blob) (record : String) (ms : List Run.Mark) : List Run.Reading :=
  ms.map fun m =>
    { repo := b.repo, rev := b.commit, path := b.path, text := b.text,
      origin := .extractor record, mark := m }

def evidence (rs : List Run.Reading) :=
  (Run.graph Impl.resolve (Run.admit rs)).map fun x =>
    (repr x.edge.key, x.edge.requiringRepo, x.edge.providingRepo, x.edge.through,
     (x.chain.requirement :: x.chain.via ++ [x.chain.provision]).map fun l =>
       (l.id, l.repo, l.rev, l.path, l.fact.span.start, l.fact.span.len, l.fact.ident.key))

#eval (refused Run.Examples.readings).map (·.2)
#eval (Run.admit Run.Examples.readings).map (·.id)
#eval evidence Run.Examples.readings
#eval evidence Run.Examples.chainReadings
#eval (refused Run.Examples.chainReadings).map (·.2)

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for f in getStructureFields env ``Run.Mark do
    if let some d := getDefaultFnForField? env ``Run.Mark f then
      throwError "Run.Mark.{f} has a default {d}, so a parser that skips the printed field still compiles"
  IO.println "no field of Run.Mark has a default"
