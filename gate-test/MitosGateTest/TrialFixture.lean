module

@[expose] public section

namespace MitosGateTest.TrialFixture

/-- A complete record from a synthetic acceptance run. Only the elapsed time varies. -/
def log (p ms : String) : String :=
  "GATE 0 provenance: PASS\nGATE 1 lint: PASS — 0 violation(s)\n" ++
  s!"GATE 2 sandbox build: PASS — built check: 5 module(s), 0 violation(s), {ms} ms\n" ++
  "GATE 3 statements: PASS\nGATE 4 axioms: PASS — propext, Quot.sound, Classical.choice\n" ++
  "GATE 5 kernels: PASS — lean4lean, nanoda, con-leche, con-ron, paranoid\n" ++
  s!"GATE 6 model adequacy: PASS — Models.{p}.model.adequate : Mitos.Model.Adequate Models.{p}.model Models.{p}.model.examples, examples from Models.{p}.Examples\n" ++
  "GATE 7 corpus: PASS — 1 case(s), 1 key(s) in expected.tsv, 0 triage line(s), at most 20 s per case\n" ++
  "  case example: 1 fact(s), 1 key(s)\n" ++
  s!"recorded examples/acme/accepted/{p}.json\nVERDICT: ACCEPTED\n"

end MitosGateTest.TrialFixture
