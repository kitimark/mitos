module

public import MitosRun.Bytes
public import MitosRun.Tables
public import MitosRun.CatFile
public import MitosRun.Git
public import MitosRun.Extract
public import MitosRun.Admit
public import MitosRun.Evidence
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
    "Mitos.Core.Spec.Observation", "Mitos.Core.Spec.Rules", "Mitos.Core.Spec.Rules.Evidence",
    "Mitos.Core.Spec.Rules.Go", "Mitos.Core.Spec.Rules.Obligation", "Mitos.Core.Spec.Rules.Theorems",
    "Mitos.Core.Spec.Run", "Mitos.Impl.Rules.Impact", "Mitos.Impl.Rules.Index",
    "Mitos.Impl.Rules.Lookup", "Mitos.Impl.Rules.Resolve", "Mitos.Impl.Rules.Types", "Mitos.Proofs.Rules",
    "Mitos.Proofs.Rules.Impact", "Mitos.Proofs.Rules.Indexed", "Mitos.Proofs.Rules.Plain",
    "Mitos.Proofs.Rules.Resolve"]

open Lean Elab Command in
run_cmd do
  let extra := (← getEnv).header.moduleNames.filter fun m =>
    m.getRoot == `Mitos && !MitosRun.coreModules.contains m.toString
  unless extra.isEmpty do
    throwError "MitosRun loads core modules outside MitosRun.coreModules: {extra.toList}"
