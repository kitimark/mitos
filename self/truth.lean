import Lean
import Cli.Accounted
import Cli.Apart
import Cli.Around
import Cli.Ask
import Cli.Asked
import Cli.Assemble
import Cli.Before
import Cli.Built
import Cli.Calls
import Cli.Case.Run
import Cli.Case.Steps
import Cli.Case.Text
import Cli.Case.Words
import Cli.Chains
import Cli.Ci
import Cli.CiCalls
import Cli.Claims
import Cli.Closure
import Cli.Code
import Cli.Codec
import Cli.Commands.Ask
import Cli.Commands.Checks
import Cli.Commands.Help
import Cli.Commands.Options
import Cli.Commands.Rules
import Cli.Commands.Run
import Cli.Commands.Show
import Cli.Commands.Trial
import Cli.Config
import Cli.Declared
import Cli.DeclaredIn
import Cli.Direct
import Cli.DirectText
import Cli.Extension
import Cli.Facts
import Cli.Found
import Cli.Found.Basic
import Cli.Found.Kept
import Cli.Found.Keys
import Cli.Found.Line
import Cli.GoText
import Cli.Graded
import Cli.Homes
import Cli.Imports
import Cli.Kept
import Cli.Lake
import Cli.Languages
import Cli.Lead
import Cli.LeanText
import Cli.Lex
import Cli.Links
import Cli.Look
import Cli.Named
import Cli.Names
import Cli.Near
import Cli.Package
import Cli.Passed
import Cli.Pieces
import Cli.Plan
import Cli.Programs
import Cli.Proofs.Apart
import Cli.Proofs.Assemble
import Cli.Proofs.CaseWords
import Cli.Proofs.Found
import Cli.Proofs.Homes
import Cli.Proofs.Lead
import Cli.Proofs.MayUse
import Cli.Proofs.Names
import Cli.Proofs.Programs
import Cli.Proofs.Route
import Cli.Proofs.Routes
import Cli.Proofs.Spelled
import Cli.Proofs.Unique
import Cli.Proofs.Uses
import Cli.Proofs.Walk
import Cli.Reader
import Cli.Registered.Derive
import Cli.Registered.DeriveProofs
import Cli.Registered.Needs
import Cli.Registered.NeedsProofs
import Cli.Registered.Quiet
import Cli.Registered.QuietProofs
import Cli.Registered.Runs
import Cli.Registered.RunsProofs
import Cli.Reply
import Cli.Repo
import Cli.Report
import Cli.Route
import Cli.Routes
import Cli.RuleBook
import Cli.Rules
import Cli.Run
import Cli.Run.Errors
import Cli.Run.Held
import Cli.Run.Job
import Cli.Run.Truth
import Cli.Run.Verdict
import Cli.Run.Watch
import Cli.Run.Worker
import Cli.Scripts
import Cli.Sealed
import Cli.Setup
import Cli.Shell
import Cli.Show
import Cli.Sorted
import Cli.Sorts
import Cli.Spelled
import Cli.Start
import Cli.Steps
import Cli.Store
import Cli.Strays
import Cli.Strict
import Cli.Table
import Cli.Targets
import Cli.Toml
import Cli.Tracked
import Cli.Tree
import Cli.Unread
import Cli.Uses
import Cli.Walked
import Cli.Wired
import Cli.Word
import Cli.Yaml
import Coverage.Case
import Coverage.Compiled
import Coverage.CompiledLean
import Coverage.Edit
import Coverage.Forms
import Coverage.Gaps
import Coverage.Grpc
import Coverage.Http
import Coverage.Judge
import Coverage.LeanCalls
import Coverage.LeanJudge
import Coverage.Main
import Coverage.Project
import Coverage.Ran
import Coverage.Random
import Coverage.RandomLean
import Coverage.Run
import Coverage.Stored
import Mitos.Accounted
import Mitos.Answer
import Mitos.Direct
import Mitos.Exact
import Mitos.Extension
import Mitos.Extension.Basic
import Mitos.Find
import Mitos.Graph
import Mitos.Leads
import Mitos.Ledger
import Mitos.Meet
import Mitos.Missing
import Mitos.Programs
import Mitos.Reach
import Mitos.Regions
import Mitos.Search
import Mitos.Sound
import Mitos.Verdict
import Mitos.Views
import Mitos.Walk
import Mitos.Ways
open Lean
/-- Which declaration a person wrote for this one: itself, or the one around it. -/
def ours (env : Environment) (n : Name) : Bool := match env.getModuleIdxFor? n with
  | some i => let r := env.header.moduleNames[i]!.getRoot; r == `Cli || r == `Mitos || r == `Coverage
  | none => false
run_cmd
  let env ← getEnv
  let mut named : NameSet := {}
  let mut all : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if ours env n then all := all.push n
  for n in all do
    let u := privateToUserName n
    if u.isInternalDetail || u.hasMacroScopes then continue
    if (← Elab.Command.liftCoreM (findDeclarationRanges? n)).isNone then continue
    if isAuxRecursor env n || isNoConfusion env n then continue
    named := named.insert n
  for n in all do
    let some i := env.find? n | continue
    let v := ((i.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    let cs := match i with | .inductInfo x => x.ctors.toArray | _ => #[]
    let us := (i.type.getUsedConstants ++ v ++ cs).filter (ours env ·)
    let kind := match i with | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .inductInfo _ => "type" | .ctorInfo _ => "ctor" | .opaqueInfo _ => "opaque" | _ => "other"
    let m := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i]!
    let proj := env.isProjectionFn n
    let inst ← Elab.Command.liftCoreM (Meta.isInstance n)
    IO.println s!"{n}\t{privateToUserName n}\t{if named.contains n then 1 else 0}\t{kind}{if proj then "-proj" else ""}{if inst then "-inst" else ""}\t{m.getD .anonymous}\t{" ".intercalate (us.toList.eraseDups.map toString)}"
