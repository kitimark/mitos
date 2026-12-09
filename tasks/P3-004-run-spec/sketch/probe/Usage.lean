import Mitos.Proofs.Run
open Mitos

/-- What `run/check-evidence.sh` rests on: each fact of each chain reads its key in its reading. -/
example (rs : List Run.Reading) : ∀ x ∈ Run.graph Impl.resolve (Run.admit rs),
    ∀ l ∈ x.chain.requirement :: x.chain.via ++ [x.chain.provision],
      ∃ r, rs[l.id]? = some r ∧ l.fact.span.text r.text.toList = some l.fact.ident.key.toList :=
  fun x hx l hl =>
    let ⟨r, h, _, _, _, _, _, _, _, _, hk⟩ := (Proofs.graph_evidenced_impl rs x hx).2.2.2.2 l hl
    ⟨r, h, hk⟩

/-- The runner's refusals: the positions `admit` leaves out (`admit_accounts`). -/
def refused (rs : List Run.Reading) : List (Run.Reading × Nat) :=
  let ids := (Run.admit rs).map (·.id)
  rs.zipIdx.filter fun (_, i) => i ∉ ids

structure Blob where
  repo : String
  commit : String
  path : String
  text : String

/-- One reading per mark: the runner names the file and the extractor, the worker only the mark. -/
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
#eval evidence Proofs.chainReadings
#eval (refused Proofs.chainReadings).map (·.2)
