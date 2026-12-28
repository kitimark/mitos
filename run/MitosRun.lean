module

public import MitosRun.Bytes
public import MitosRun.Tables
public import MitosRun.CatFile
public import MitosRun.Git
public import MitosRun.Builds
public import MitosRun.TestFiles
public import MitosRun.Releases
public import MitosRun.Extract
public import MitosRun.Admit
public import MitosRun.Evidence
public import MitosRun.Gathered
public import MitosRun.View
public import MitosRun.Report
public import MitosRun.Sha256
public import MitosRun.WorkerResponse
public import MitosRun.Execution
public import MitosRun.Pipeline
public import MitosRun.Imports
public import MitosRun.Impact
public import MitosRun.ImpactAnswer
public import MitosRun.ImpactText
public import MitosRun.TraceText
public import MitosRun.Answer
public import MitosRun.AnswerText
public import MitosRun.Arguments
public import MitosRun.Cli

/-! ## The core modules the runner loads

The runner imports only the parts of the core it uses, not the whole spec (#595): not
`Mitos.Core.Spec` and none of the resolver examples. The proofs of the snapshot codec bring its
examples along. `Mitos.Core` is the vocabulary that `Mitos.Core.Spec.Run` states admission in. This check is glue, one membership test per loaded
module: the build of `MitosRun` fails when its imports load a `Mitos.*` module outside
`coreModules`. A change that needs another core module adds it here, in its own diff. -/

/-- The `Mitos.*` modules that `MitosRun` may load. -/
def MitosRun.coreModules : List String :=
  ["Mitos.Core", "Mitos.Core.Fact", "Mitos.Core.Graph", "Mitos.Core.Lines",
    "Mitos.Core.ModelExamples", "Mitos.Core.Obligations", "Mitos.Core.Observation",
    "Mitos.Core.Query.Bound", "Mitos.Core.Query.Check", "Mitos.Core.Query.Codec",
    "Mitos.Core.Query.Diagnostic", "Mitos.Core.Query.Imports", "Mitos.Core.Query.Injective",
    "Mitos.Core.Query.Obligation", "Mitos.Core.Query.Request", "Mitos.Core.Query.Result",
    "Mitos.Core.Query.Schema", "Mitos.Core.Respond.Go", "Mitos.Core.Respond.Obligation",
    "Mitos.Core.Respond.Theorems", "Mitos.Core.Respond.Trace", "Mitos.Core.Respond.Unique",
    "Mitos.Core.Respond.View", "Mitos.Core.Role", "Mitos.Core.Snapshot.Bound",
    "Mitos.Core.Snapshot.Check", "Mitos.Core.Snapshot.Examples", "Mitos.Core.Snapshot.Injective",
    "Mitos.Core.Snapshot.Obligation", "Mitos.Core.Snapshot.ObligationExamples",
    "Mitos.Core.Snapshot.Record", "Mitos.Core.Snapshot.Scan", "Mitos.Core.Snapshot.Schema",
    "Mitos.Core.Snapshot.Version", "Mitos.Core.Spec.JsonText", "Mitos.Core.Spec.JsonText.Examples",
    "Mitos.Core.Spec.JsonText.Obligation", "Mitos.Core.Spec.LeanProvider",
    "Mitos.Core.Spec.Modules", "Mitos.Core.Spec.Modules.Obligation",
    "Mitos.Core.Spec.Modules.Theorems", "Mitos.Core.Spec.Observation", "Mitos.Core.Spec.Rules",
    "Mitos.Core.Spec.Rules.Binding", "Mitos.Core.Spec.Rules.Binding.Theorems",
    "Mitos.Core.Spec.Rules.Evidence", "Mitos.Core.Spec.Rules.Go", "Mitos.Core.Spec.Rules.Grpc",
    "Mitos.Core.Spec.Rules.Grpc.Theorems", "Mitos.Core.Spec.Rules.LeanImport",
    "Mitos.Core.Spec.Rules.LeanImport.Theorems", "Mitos.Core.Spec.Rules.Obligation",
    "Mitos.Core.Spec.Rules.Source", "Mitos.Core.Spec.Rules.Source.Theorems",
    "Mitos.Core.Spec.Rules.Theorems", "Mitos.Core.Spec.Rules.Version", "Mitos.Core.Spec.Run",
    "Mitos.Impl.JsonText", "Mitos.Impl.Modules", "Mitos.Impl.Modules.Coverage",
    "Mitos.Impl.Modules.Impact", "Mitos.Impl.Modules.Reach", "Mitos.Impl.Modules.Routes",
    "Mitos.Impl.Modules.Steps", "Mitos.Impl.Modules.Types", "Mitos.Impl.Query",
    "Mitos.Impl.Respond", "Mitos.Impl.Respond.Sort", "Mitos.Impl.Respond.Trace",
    "Mitos.Impl.Respond.Types", "Mitos.Impl.Rules.Grpc", "Mitos.Impl.Rules.Impact",
    "Mitos.Impl.Rules.Index", "Mitos.Impl.Rules.LeanImport", "Mitos.Impl.Rules.Lookup",
    "Mitos.Impl.Rules.Resolve", "Mitos.Impl.Rules.Types", "Mitos.Impl.Snapshot",
    "Mitos.Proofs.JsonText", "Mitos.Proofs.JsonText.Read", "Mitos.Proofs.JsonText.Write",
    "Mitos.Proofs.Modules", "Mitos.Proofs.Modules.Reach", "Mitos.Proofs.Modules.Routes",
    "Mitos.Proofs.Modules.Steps", "Mitos.Proofs.Modules.Ways", "Mitos.Proofs.Query",
    "Mitos.Proofs.Respond", "Mitos.Proofs.Respond.Body", "Mitos.Proofs.Respond.Depends",
    "Mitos.Proofs.Respond.Finding", "Mitos.Proofs.Respond.Fits", "Mitos.Proofs.Respond.Said",
    "Mitos.Proofs.Respond.Sort", "Mitos.Proofs.Respond.Trace", "Mitos.Proofs.Rules",
    "Mitos.Proofs.Rules.Grpc", "Mitos.Proofs.Rules.Impact", "Mitos.Proofs.Rules.Indexed",
    "Mitos.Proofs.Rules.LeanImport", "Mitos.Proofs.Rules.Plain", "Mitos.Proofs.Rules.Resolve",
    "Mitos.Proofs.Snapshot", "Mitos.Proofs.Snapshot.Check", "Mitos.Proofs.Snapshot.Lines",
    "Mitos.Proofs.Snapshot.Look", "Mitos.Proofs.Snapshot.Number", "Mitos.Proofs.Snapshot.Refusal"]

open Lean Elab Command in
run_cmd do
  let extra := (← getEnv).header.moduleNames.filter fun m =>
    m.getRoot == `Mitos && !MitosRun.coreModules.contains m.toString
  unless extra.isEmpty do
    throwError "MitosRun loads core modules outside MitosRun.coreModules: {extra.toList}"
