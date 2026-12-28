module

public import MitosGate

@[expose] public section

open MitosGate

def usage : String := s!"usage:
  mitos-gate workflow evidence plan|confirm <rules> <build> <matrix> <selection-json> --accept-shards N [verified-family ...]
                                                 check job results, complete lane groups and verified evidence
  mitos-gate workflow pins <repo-root>          check the decoded landing workflow authority pins
  mitos-gate workflow no-cache <repo-root>      check that every Lake step sets LAKE_NO_CACHE
  mitos-gate workflow cache-key <repo-root>     check that only main-cache.yml saves the Lean tree
  mitos-gate workflow ci-shape <repo-root>      check the job graph of ci.yml
  mitos-gate workflow parse <file>              refuse YAML outside the workflow subset
  mitos-gate workflow leaves <file>             print decoded workflow leaves as JSON lines
  mitos-gate workflow placement <file>          enforce needs placement and expression-free code
  mitos-gate workflow get <file> <selector>      print the sole matching leaf value
  mitos-gate workflow each <file> <selector>     print matching path<TAB>value lines
  mitos-gate lint <file.lean>...                 gate 1 on plugin sources, run from the Mitos root:
                                                 a core import is followed to the libraries it
                                                 loads, and so is an import of the plugin's
                                                 own or a shared module, a model import is not
  mitos-gate imports [--policy]                  check repository imports or print the policy
  mitos-gate vendor check                       verify the pinned vendor tree offline
  mitos-gate core [--paranoid]                   from the repository root: write what core must prove to
                                                 core/.lake/challenge/ and compare core's proofs with it
                                                 in the sandboxed lake comparator, with the external
                                                 kernels under --paranoid. Also fail when the spec
                                                 declares an Obligation that has no contract and is
                                                 not on the pending list
  mitos-gate manifests                           from the repository root: the root, examples/acme,
                                                 eval/score and eval/mutants have core's git
                                                 dependencies and this checkout's own folders, eval/diff
                                                 lists no package, no LEAN_PATH entry under
                                                 <packagesDir>/<name>/ resolves outside that package, and
                                                 Mitos.Core.Spec imports, directly or transitively,
                                                 core/Mitos/Core.lean and every module under
                                                 core/Mitos/Core/ from core's own build
  mitos-gate accept --workspace <dir> --plugin <Name> --model <Module.const>
                    [--plugin-file <f>] [--paranoid] [--keep] [--skip-lint] [--lint-only]
  mitos-gate accept-ci run [--skip <plugin file>]... --shard k/n --jobs N <out-dir>
  mitos-gate accept-ci verify [--skip <plugin file>]... --shards N <matrix-result> <artifact-dir>
                                                 run a PR shard or verify all acceptance shards
  mitos-gate accept --all --list | --lint-only | --judge [<Name>]
                                                 from the repository root: examples/acme/Plugins/ holds
                                                 only files <P>.lean, and folders <P>/ and
                                                 Shared/ of their modules; then lake exe mitos-gate accept
                                                 --paranoid on each against Models.<P>.model, or on
                                                 <Name>, with --lint-only or with every gate; --list
                                                 prints the names
  mitos-gate built-scan <module>                 gate 2's built check reader: import <module> from
                                                 LEAN_PATH and print what its build holds as one
                                                 JSON line (the gate runs it in a sandbox)
  mitos-gate run-boundary [--built]              from the root of the tree: run/ holds no link and no
                                                 lakefile.lean, keeps the root toolchain, Git tracks no
                                                 file under run/.lake, run/lakefile.toml (read as Lake
                                                 reads it) fits the closed schema and requires only
                                                 core, and run/lake-manifest.json lists only core and
                                                 core's git pins; with --built, after lake --dir run
                                                 build, each lean_exe root's C file defines _lean_main.
                                                 .github/scripts/run-boundary.sh runs both around the
                                                 build with examples/ moved aside
  mitos-gate sandbox author [--scratch <dir>] accept --workspace <dir> [accept options...]
                                                 run accept under the sandbox's author policy, as
                                                 lake exe mitos-gate sandbox author ... from the
                                                 repository; a new scratch directory is kept
  mitos-gate sandbox build --workspace <dir>     run lake build --wfail on a workspace with no network
                                                 and only its .lake writable, as lake exe mitos-gate
                                                 sandbox build ... from the repository. Core and what
                                                 the workspace imports must be built already
  mitos-gate extract run --workspace <dir> --plugin <P> [--mitos-root <dir>] [--seconds N] [--keep] <file>...
                                                 run a plugin's worker on each file: one line of
                                                 JSON per file, in order, with its status and its marks
                                                 (no text of the file). Exit 0 when every file ended ok, 1 when one
                                                 did not, 2 when nothing ran: gate 0 or 1 refused the plugin,
                                                 or a failed build
  mitos-gate extract select --workspace <dir> [--plugin <P>]... [--mitos-root <dir>] [--seconds N] [--keep] -- <path>...
                                                 <path><TAB><plugin><TAB><class> for each path whose name a
                                                 plugin's model reads (default: every plugin in
                                                 Plugins/). The class is source, test, example,
                                                 generated, vendored-source or fixture, or why the
                                                 model's policy leaves the file out: vendored,
                                                 testdata or ignored
  mitos-gate extract types --workspace <dir> --plugin <P> [--mitos-root <dir>] [--seconds N] [--keep]
                                                 the types that a plugin's model declares: one line of
                                                 JSON each, with its scope, site, shapes and keys
  mitos-gate extract digest --workspace <dir> [--plugin <P>]... [--mitos-root <dir>]
                                                 <digest><TAB><plugin> for each plugin that gate 0
                                                 passes: a SHA-256 of the plugin, every file under Models/,
                                                 the core files a plugin reaches, core's manifest and the
                                                 toolchain. It names inputs and shows no acceptance
  mitos-gate extract run|select|types ... --expect <digest>
                                                 the same, but exit 2 when the plugin's digest is another
  mitos-gate extract run|select ... --paths-from <list>
                                                 the same, with the files or paths read from <list>, each
                                                 followed by a NUL, in place of arguments: one worker
                                                 build serves any number of paths
  mitos-gate extract run|select|types ... --cache <dir>
                                                 the same, with the worker of each plugin kept in <dir>,
                                                 named by what its build reads; a later call with the
                                                 same inputs runs it with no build
  mitos-gate cheats [--jobs N] [--timeout S] [case]...
                                                 run the cheat corpus (eval/cheats/), N runs at a time
                                                 (default 4), each stopped after S seconds (default 600)
  mitos-gate cheats --shard k/n [--jobs N] [--timeout S] [--list] [--cases <dir>] [--skip eval/cheats/<case>]...
                                                 run the cases whose index mod n is k, from eval/cheats/
                                                 (or <dir> with --list) without the skipped cases. When
                                                 fewer than n are left, some skipped cases run too. N runs at a time (default 4),
                                                 each stopped after S seconds (default 600). Refuses an
                                                 empty residue, because no names would run the whole corpus
  mitos-gate cheats aggregate --checks <s> --shards <s> --merged <dir> [--cases <dir>] [--skip eval/cheats/<case>]... <shard>...
                                                 accept the shard records only when both jobs
                                                 succeeded and the records are the partition of the
                                                 case directory without the skipped cases, chosen as
                                                 cheats --shard does, and name those; publish the logs into <dir>
  mitos-gate suites verify [--native] [--prefix <name>] [--root <dir>] --job <name>=<status>... --shards <n> <dir>...
                                                 verify gate suite shard records against Git HEAD and
                                                 job conclusions, failing closed on any gap or mismatch
  mitos-gate units check <checkout>              fail when a suite has no row in the table of CI units
  mitos-gate units report <base> <head>          print which CI units of the checkout <head> depend on
                                                 nothing that differs from the checkout <base>
  mitos-gate units ledger <now> <old> <new> <missing> (<run> <checkout> <used>)...
                                                 write the ledger <new> of the units that passed, from
                                                 <old> and the job results of CI runs, and
                                                 into <missing> the units it lacks
  mitos-gate units skip <ledger> <now> <base> <head>
                                                 list the CI units that a run on <head> skips by the
                                                 ledger
  mitos-gate units shadow <ledger> <out> <run> <checkout> <used>
                                                 write into <out> what a CI run would have skipped by
                                                 the ledger, and the failed jobs that ran such a unit
  mitos-gate units plan                          list what each CI unit of this checkout declares, in
                                                 .lake/units/plan/
  mitos-gate units run <unit> <command>...       run a command with only the files that the unit
                                                 declares in place of the checkout"

partial def parseAccept (args : List String) (c : Accept.Config) : Except String Accept.Config :=
  match args with
  | [] => .ok c
  | "--workspace" :: v :: rest => parseAccept rest { c with workspace := v }
  | "--plugin" :: v :: rest => parseAccept rest { c with plugin := v }
  | "--model" :: v :: rest => parseAccept rest { c with model := v }
  | "--plugin-file" :: v :: rest => parseAccept rest { c with pluginFile := some v }
  | "--mitos-root" :: v :: rest => parseAccept rest { c with mitosRoot := v }
  | "--paranoid" :: rest => parseAccept rest { c with paranoid := true }
  | "--keep" :: rest => parseAccept rest { c with keep := true }
  | "--skip-lint" :: rest => parseAccept rest { c with skipLint := true }
  | "--lint-only" :: rest => parseAccept rest { c with lintOnly := true }
  | a :: _ => .error s!"unknown argument {a}"

def cli (args : List String) : IO UInt32 := do
  unless UnitView.permits (← IO.getEnv UnitView.commandsVar) args do
    IO.eprintln (ciLine s!"this CI unit does not declare the command {args.headD ""} (gate/MitosGate/Workflow/Units.lean)")
    return 2
  match args with
  | "lint" :: files@(_ :: _) =>
    let srcs ← files.mapM fun (f : String) => return (f, ← IO.FS.readFile f)
    let core ← Accept.coreFiles "."
    -- The real path, so that two spellings of a workspace are one. A pipe has none.
    let judged ← srcs.mapM fun (f, src) => do
      let real ← try some <$> IO.FS.realPath f catch _ => pure none
      let place ← ((real.map (PluginModules.places ·.toString)).getD []).findM? fun p =>
        (System.FilePath.mk p.workspace / "lakefile.toml").pathExists
      return (f, src, place)
    let mut contexts : List (Option String × Lint.Context) := []
    for ws in (judged.map fun (_, _, p) => p.map (·.workspace)).eraseDups do
      let group := judged.filter fun (_, _, p) => p.map (·.workspace) == ws
      let mut modules := #[]
      if let some ws := ws then
        for d in (Imports.sharedPlugins :: group.filterMap fun (_, _, p) => p.map (·.plugin)).eraseDups do
          modules := modules ++ (← Accept.moduleFiles (System.FilePath.mk ws / "Plugins" / d) s!"Plugins/{d}")
      let ctx ← Lint.Context.new "." (core ++ modules) (group.toArray.map (·.2.1))
      contexts := (ws, ctx) :: contexts
    let mut bad := 0
    for (f, src, place) in judged do
      let some ctx := contexts.lookup (place.map (·.workspace)) | throw <| IO.userError s!"no context for {f}"
      let allowed := match place with
        | some p => Imports.pluginAllowed p.plugin p.rel
        | none => Imports.Layer.plugin.allowed
      let vs ← Lint.check ctx allowed src
      for v in vs do IO.println (ciLine (v.render f))
      bad := bad + vs.size
    IO.println s!"{bad} violation(s)"
    return if bad == 0 then 0 else 1
  | "imports" :: rest => ImportsCli.cli rest usage
  | ["vendor", "check"] => Vendor.cli
  | ["manifests"] => Manifests.cli
  | "core" :: rest => CoreContract.cli rest usage
  | "accept-ci" :: rest => AcceptanceCi.cli rest usage
  | "accept" :: "--all" :: rest => AcceptAll.cli rest usage
  | "accept" :: rest =>
    match parseAccept rest { workspace := "", plugin := "", model := "" } with
    | .error e => IO.eprintln (ciLine e); IO.eprintln usage; return 2
    | .ok c =>
      if c.workspace.toString.isEmpty || c.plugin.isEmpty || c.model.isEmpty then
        IO.eprintln usage; return 2
      if c.lintOnly && c.skipLint then
        IO.eprintln (ciLine "--lint-only cannot be combined with --skip-lint")
        return 2
      Accept.runAccept c BuiltScan.check Corpus.gate
  | "built-scan" :: rest => BuiltScan.readerMain rest
  | "run-boundary" :: rest => RunBoundary.cli rest usage
  | "sandbox" :: rest => SandboxCli.run rest
  | "extract" :: rest => Worker.cli rest usage
  | "cheats" :: rest => CheatsRun.cli rest usage
  | "workflow" :: rest => WorkflowCli.cli rest usage
  | "suites" :: rest => SuitesCli.cli rest usage
  | "units" :: rest => UnitsCli.cli rest usage
  | _ => IO.eprintln usage; return 2

public def main (args : List String) : IO UInt32 := do
  try cli args
  catch e =>
    IO.eprintln (ciLine s!"uncaught exception: {e}")
    return 1
