module

public import MitosGate.Lint
public import MitosGate.ImportsCli
public import MitosGate.Lock
public import MitosGate.Accept
public import MitosGate.AcceptAll
public import MitosGate.BuiltScan
public import MitosGate.Corpus
public import MitosGate.RunLog
public import MitosGate.RunBoundary
public import MitosGate.ContentId
public import MitosGate.CheatsRun
public import MitosGate.SandboxCli
public import MitosGate.LandClosesCli
public import MitosGate.WorkflowCli
public import MitosGate.WatchCli
public import MitosGate.SuitesCli
public import MitosGate.Worker

@[expose] public section

open MitosGate

def usage : String := s!"usage:
  mitos-gate workflow pins <repo-root>          check the decoded landing workflow authority pins
  mitos-gate workflow no-cache <repo-root>      check that every Lake step sets LAKE_NO_CACHE
  mitos-gate workflow cache-key <repo-root>     check that only main-cache.yml saves the Lean tree
  mitos-gate workflow ci-shape <repo-root>      check the CI job graph and the lane script prove relies on
  mitos-gate workflow parse <file>              refuse YAML outside the workflow subset
  mitos-gate workflow leaves <file>             print decoded workflow leaves as JSON lines
  mitos-gate workflow placement <file>          enforce needs placement and expression-free code
  mitos-gate workflow get <file> <selector>      print the sole matching leaf value
  mitos-gate workflow each <file> <selector>     print matching path<TAB>value lines
  mitos-gate lint <file.lean>...                 gate 1 on plugin sources, run from the Mitos root:
                                                 a core import is followed to the libraries it
                                                 loads, a model import is not
  mitos-gate imports [--policy]                  check repository imports or print the policy
  mitos-gate lock [--check]                      write or check statements.lock; either fails when
                                                 Mitos.Core.Spec does not import, directly or
                                                 transitively, core/Mitos/Core.lean or a module under
                                                 core/Mitos/Core/, when the root and core git
                                                 dependencies disagree, or when a LEAN_PATH entry under
                                                 <packagesDir>/<name>/ resolves outside that package
  mitos-gate lock --check-header                 statements.lock starts with MitosGate.Lock.header,
                                                 the newline after its format line included
  mitos-gate lock --text                         print pre-canonical toString digest lines
  mitos-gate lock-models --workspace <dir> [--check]
                                                 write or check <dir>/models.lock, for all files under Models/
  mitos-gate accept --workspace <dir> --plugin <Name> --model <Module.const>
                    [--plugin-file <f>] [--paranoid] [--record] [--keep] [--skip-lint] [--lint-only]
  mitos-gate accept --all --list | --lint-only | --record [<Name>] | --no-record [<Name>]
                                                 from the repository root: each record
                                                 examples/acme/accepted/<P>.json is one JSON object
                                                 naming plugin <P> and model Models.<P>.model, and
                                                 examples/acme/Plugins/ holds the files <P>.lean of
                                                 the same names; then lake exe mitos-gate accept
                                                 --paranoid on each, or on <Name>, with --lint-only,
                                                 with --record and a check that git sees no change in
                                                 accepted/, or with neither; --list prints the names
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
  mitos-gate runlog [--expect-pilot <task> <count>] [--changes <git-name-only-file>] [--base <dir>] --head <dir>
                                                 run-log records parse, one per (task, role, attempt),
                                                 each record file named by its key; with --base, every
                                                 day file equals the base and every base record file
                                                 is kept; --changes requires fresh pilot evidence
  mitos-gate content-id <base> <head> [--verbose]
                                                 the id of the diff from the merge-base, whitespace
                                                 and where each hunk applies included
  mitos-gate sandbox author [--scratch <dir>] accept --workspace <dir> [accept options...]
                                                 run accept under the sandbox's author policy, as
                                                 lake exe mitos-gate sandbox author ... from the
                                                 repository; a new scratch directory is kept
  mitos-gate extract run --workspace <dir> --plugin <P> [--mitos-root <dir>] [--seconds N] [--keep] <file>...
                                                 run an accepted plugin's worker on each file: one line of
                                                 JSON per file, in order, with its status and its marks
                                                 (no keys). Exit 0 when every file ended ok, 1 when one
                                                 did not, 2 when nothing ran: a record that differs from
                                                 the one recomputed from gate 0's inputs, or a failed build
  mitos-gate extract select --workspace <dir> [--plugin <P>]... [--mitos-root <dir>] [--seconds N] [--keep] -- <path>...
                                                 <path><TAB><plugin> for each path that an accepted
                                                 plugin's model reads (default: every record in accepted/)
  mitos-gate cheats [--jobs N] [--timeout S] [case]...
                                                 run the cheat corpus (eval/cheats/), N runs at a time
                                                 (default 4), each stopped after S seconds (default 600)
  mitos-gate cheats --shard k/n [--jobs N] [--timeout S] [--list] [--cases <dir>]
                                                 run the cases whose index mod n is k, from eval/cheats/
                                                 (or <dir> with --list). N runs at a time (default 4),
                                                 each stopped after S seconds (default 600). Refuses an
                                                 empty residue, because no names would run the whole corpus
  mitos-gate cheats aggregate --checks <s> --shards <s> --merged <dir> [--cases <dir>] <shard>...
                                                 accept the shard records only when both jobs
                                                 succeeded and the records are the partition of the
                                                 case directory; publish the logs into <dir>
  mitos-gate land-closes <repo> <pull.json> [<issues-dir>]
                                                 the issues a land merge of the pull request closes:
                                                 those its body names, and with the issue reads in
                                                 <issues-dir>, those that are open issues of <repo>
  mitos-gate suites verify [--prefix <name>] [--root <dir>] --job <name>=<status>... --shards <n> <dir>...
                                                 verify gate suite shard records against Git HEAD and
                                                 job conclusions, failing closed on any gap or mismatch
  mitos-gate watch unanswered --owner <login> [--issue-comments <file>] [--review-comments <file>]
                    [--reviews <file>]           the words of <login> that no later answer follows, per
                                                 thread, as one line of JSON; each file is one route's
                                                 answer read with gh api --paginate --slurp. Exit 1: a
                                                 file, an answer or one of <login>'s items is refused"

partial def parseAccept (args : List String) (c : Accept.Config) : Except String Accept.Config :=
  match args with
  | [] => .ok c
  | "--workspace" :: v :: rest => parseAccept rest { c with workspace := v }
  | "--plugin" :: v :: rest => parseAccept rest { c with plugin := v }
  | "--model" :: v :: rest => parseAccept rest { c with model := v }
  | "--plugin-file" :: v :: rest => parseAccept rest { c with pluginFile := some v }
  | "--mitos-root" :: v :: rest => parseAccept rest { c with mitosRoot := v }
  | "--paranoid" :: rest => parseAccept rest { c with paranoid := true }
  | "--record" :: rest => parseAccept rest { c with record := true }
  | "--keep" :: rest => parseAccept rest { c with keep := true }
  | "--skip-lint" :: rest => parseAccept rest { c with skipLint := true }
  | "--lint-only" :: rest => parseAccept rest { c with lintOnly := true }
  | a :: _ => .error s!"unknown argument {a}"

def lockHeaderStatus : IO UInt32 := do
  let txt ← IO.FS.readFile "statements.lock"
  if Lock.startsWithHeader txt then
    IO.println (ciLine "statements.lock header matches MitosGate.Lock.header")
    return 0
  IO.eprintln (ciLine "statements.lock header does not match MitosGate.Lock.header")
  return 1

def writeOrCheck (file : System.FilePath) (txt : String) (check : Bool) (count stale : String) :
    IO UInt32 := do
  unless check do
    IO.FS.writeFile file txt
    IO.println (ciLine s!"wrote {file} ({count})")
    return 0
  let old ← IO.FS.readFile file
  if old == txt then
    IO.println (ciLine s!"{file} up to date ({count})")
    return 0
  let lines (s : String) := (s.splitOn "\n").filter (fun l => !l.startsWith "#" && !l.isEmpty)
  let (was, now) := (lines old, lines txt)
  for l in was do unless now.contains l do IO.println (ciLine s!"- {l}")
  for l in now do unless was.contains l do IO.println (ciLine s!"+ {l}")
  IO.println (ciLine s!"{file} is out of date: {stale}.")
  return 1

def coreSrcDir : System.FilePath := "core"

def lockReach (core : Lock.ImportedRoot) : IO UInt32 := do
  let root := core.root
  let scan : Lean.Name := `Mitos.Core
  let dir := Lock.moduleDir coreSrcDir scan
  unless ← dir.isDir do
    IO.println (ciLine s!"{dir} is not a folder here, so its modules cannot be checked against statements.lock: run lock from the repository root")
    return 1
  let srcs ← Lock.sourceModules coreSrcDir scan
  let missed := Lock.unreached srcs.toList core.env.header.moduleNames.contains
  if missed.isEmpty then
    let places := if srcs.contains scan then s!"{Lean.modToFilePath coreSrcDir scan "lean"} and {dir}/" else s!"{dir}/"
    IO.println (ciLine s!"every spec module is reached from {root} ({srcs.size} modules in {places})")
    return 0
  for m in missed do
    IO.println (ciLine s!"{Lean.modToFilePath coreSrcDir m "lean"}: {root} does not import {m}, directly or transitively, so statements.lock has no line for its declarations")
  let n := missed.length
  let (noun, verb, it) := if n == 1 then ("module", "is", "it") else ("modules", "are", "each")
  let libraryRoot := scan
  let (deletable, mustStay) := missed.partition (· != libraryRoot)
  let delete :=
    if mustStay.isEmpty then ", or delete it"
    else if deletable.isEmpty then ""
    else s!", or delete it if it is under {dir}/"
  IO.println (ciLine s!"{n} spec {noun} {verb} not reached from {root}: import {it} from {Lean.modToFilePath coreSrcDir root "lean"}, which is a spec change{delete}")
  return 1

def lockStatements (check : Bool) : IO UInt32 := do
  let man ← Lock.manifestStatus
  let lp ← Lock.leanPathStatus
  if (man != 0 || lp != 0) && !check then return 1
  try
    let headerCode ← if check then lockHeaderStatus else pure 0
    let core ← Lock.importRoot `Mitos.Core.Spec
    let es ← Lock.entries core.env [`Mitos.Core]
    let code ← writeOrCheck "statements.lock" (Lock.render es) check s!"{es.size} declarations"
      "the meaning of the trusted core changed"
    let reachCode ← lockReach core
    return if man != 0 || lp != 0 || headerCode != 0 || code != 0 || reachCode != 0 then 1 else 0
  catch e =>
    IO.println (ciLine s!"{e}")
    return 1

/-- An I/O error is printed as one `::error::`
line through `oneLine`, with exit 1, as `RunLog.cli` prints one. The Lean runtime would print an
uncaught one raw, and the error names the path it failed on: a model file's name, which can hold a
newline and a workflow command. A model file that is not UTF-8 throws one, and so does a name that
is not: Lean reads the name back with U+FFFD, and no file has that name. -/
def lockModels (workspace : System.FilePath) (check : Bool) : IO UInt32 := do
  try
    let files ← Accept.modelFiles workspace
    let es ← files.toList.mapM fun (rel, txt) => return (rel, ← sha256 txt)
    writeOrCheck (workspace / "models.lock") (Accept.renderLock es) check s!"{es.length} files"
      "it does not match the files under Models/"
  catch e =>
    let msg := s!"lock-models stopped on an I/O error: {e}"
    IO.println s!"::error::{escapeData (oneLine msg)}"
    return 1

def cli (args : List String) : IO UInt32 := do
  match args with
  | "lint" :: files@(_ :: _) =>
    let srcs ← files.mapM fun (f : String) => return (f, ← IO.FS.readFile f)
    let ctx ← Lint.Context.new "." (← Accept.coreFiles ".") (srcs.toArray.map (·.2))
    let mut bad := 0
    for (f, src) in srcs do
      let vs ← Lint.check ctx Imports.Layer.plugin.allowed src
      for v in vs do IO.println (ciLine (v.render f))
      bad := bad + vs.size
    IO.println s!"{bad} violation(s)"
    return if bad == 0 then 0 else 1
  | "imports" :: rest => ImportsCli.cli rest usage
  | ["lock", "--check-header"] => lockHeaderStatus
  | ["lock", "--text"] =>
    let man ← Lock.manifestStatus
    let lp ← Lock.leanPathStatus
    if man != 0 || lp != 0 then return 1
    try
      let core ← Lock.importRoot `Mitos.Core.Spec
      let es ← Lock.textEntries core.env [`Mitos.Core]
      IO.println (String.intercalate "\n" es.toList)
      return 0
    catch e =>
      IO.println (ciLine s!"{e}")
      return 1
  | ["lock"] => lockStatements false
  | ["lock", "--check"] => lockStatements true
  | ["lock-models", "--workspace", ws] => lockModels ws false
  | ["lock-models", "--workspace", ws, "--check"] => lockModels ws true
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
      if c.lintOnly && c.record then
        IO.eprintln (ciLine "--lint-only cannot be combined with --record")
        return 2
      Accept.runAccept c BuiltScan.check Corpus.gate
  | "built-scan" :: rest => BuiltScan.readerMain rest
  | "run-boundary" :: rest => RunBoundary.cli rest usage
  | "runlog" :: rest => RunLog.cli rest usage
  | "content-id" :: rest => ContentId.cli rest usage
  | "sandbox" :: rest => SandboxCli.run rest
  | "extract" :: rest => Worker.cli rest usage
  | "cheats" :: rest => CheatsRun.cli rest usage
  | "land-closes" :: rest => LandClosesCli.cli rest usage
  | "workflow" :: rest => WorkflowCli.cli rest usage
  | "suites" :: rest => SuitesCli.cli rest usage
  | "watch" :: rest => WatchCli.cli rest usage
  | _ => IO.eprintln usage; return 2

public def main (args : List String) : IO UInt32 := do
  try cli args
  catch e =>
    IO.eprintln (ciLine s!"uncaught exception: {e}")
    return 1
