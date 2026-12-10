module

public import MitosGate.CheatsFixture
public import MitosGate.Land.Fifo.Fixtures
public import MitosGate.LandCloses.Fixtures

/-!
The fixture modules of `gate/`, imported so that `lake test` compiles them and so checks their
`decide` fixtures and `#guard`s. `mitos-gate` does not import every one of them, so `lake build`
alone would leave some uncompiled (#243, item 4). `Suite.Reachability` fails when a module under
`gate/MitosGate/` is compiled by neither.
-/
