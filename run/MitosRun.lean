module

public import MitosRun.Bytes
public import MitosRun.Tables
public import MitosRun.CatFile
public import MitosRun.Git
public import MitosRun.Extract
public import MitosRun.Admit
public import MitosRun.GraphFast
public import MitosRun.ResolveIndexed
public import MitosRun.Graph
public import MitosRun.Output
public import MitosRun.WorkerResponse
public import MitosRun.Execution
public import MitosRun.Pipeline
public import MitosRun.Cli

/-! ## The core modules the runner loads

The runner imports only the parts of the core it uses, not the whole spec (#595): not
`Mitos.Core.Spec` and none of the resolver examples. `Mitos.Core` is the vocabulary that
`Mitos.Core.Spec.Run` states admission in. This check is glue, one membership test per loaded
module: the build of `MitosRun` fails when its imports load a `Mitos.*` module outside
`coreModules`. A change that needs another core module adds it here, in its own diff. -/

/-- The `Mitos.*` modules that `MitosRun` may load. -/
def MitosRun.coreModules : List String :=
  ["Mitos.Core", "Mitos.Core.Fact", "Mitos.Core.Graph", "Mitos.Core.Lines", "Mitos.Core.ModelExamples",
    "Mitos.Core.Obligations", "Mitos.Core.Observation", "Mitos.Core.Role",
    "Mitos.Core.Spec.Derivations", "Mitos.Core.Spec.Observation", "Mitos.Core.Spec.Resolve", "Mitos.Core.Spec.Run", "Mitos.Impl.Resolve",
    "Mitos.Proofs.Resolve.Basic", "Mitos.Proofs.Resolve.Edges", "Mitos.Proofs.Run"]

open Lean Elab Command in
run_cmd do
  let extra := (← getEnv).header.moduleNames.filter fun m =>
    m.getRoot == `Mitos && !MitosRun.coreModules.contains m.toString
  unless extra.isEmpty do
    throwError "MitosRun loads core modules outside MitosRun.coreModules: {extra.toList}"
