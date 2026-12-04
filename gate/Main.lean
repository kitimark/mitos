import MitosGate.Lint
import MitosGate.Imports
import MitosGate.Lock
import MitosGate.Accept
import MitosGate.RunLog
import MitosGate.ContentId
import MitosGate.Carry
import MitosGate.CheatsRun
import MitosGate.Sandbox
import MitosGate.LandCli
import MitosGate.LandViewCli
import MitosGate.LandClosesCli
import MitosGate.SpeechCli
import MitosGate.SnapshotCli
import MitosGate.ShadowCli
import MitosGate.WorkflowCli
import MitosGate.ProvenanceCli
import MitosGate.WatchCli
import MitosGate.LedgerCli
import MitosGate.ReviewCli

open MitosGate

def usage : String := s!"usage:
  mitos-gate record needs-history FILE         check whether to fetch owner-word activity
  mitos-gate record witness [--sweep] FILE     witness a comment, reporting refused records in a sweep
  mitos-gate record check-write REPO PR ID FILE check a status write for one comment
  mitos-gate record render PR APP FILE         render a checked protocol fence
  mitos-gate record fold PR REPO BOT_ID FILE    fold offline status rows into a pull record
  mitos-gate review render FILE                render a review from a saved pull and publication
  mitos-gate review witness FILE               preview a receipt from saved creation evidence
  mitos-gate review creation-head FILE         resolve a saved PR head at an observed timestamp
  mitos-gate review fold REPO PR BOT_ID FILE    read saved receipt history and review comments
  mitos-gate review-archive-floor REPO PR BOT_ID FILE   check a saved legacy status observation
  mitos-gate review-route REPO PR HEAD MAIN BEFORE FILE_PAGES AFTER COMPARE
                                                 classify an exact-head path read
  mitos-gate provenance render <repo> <file>     render the canonical versioned publication block
  mitos-gate provenance candidates <dir> <repo> <owner> <main>
                                                 identify structured-source entries needing final reads
  mitos-gate provenance hook <dir> <repo> <owner> <main>
                                                 shared provenance admission, using only local git objects
  mitos-gate workflow pins <repo-root>          check the decoded landing workflow authority pins
  mitos-gate workflow parse <file>              refuse YAML outside the workflow subset
  mitos-gate workflow leaves <file>             print decoded workflow leaves as JSON lines
  mitos-gate workflow placement <file>          enforce needs placement and expression-free code
  mitos-gate workflow get <file> <selector>      print the sole matching leaf value
  mitos-gate workflow each <file> <selector>     print matching path<TAB>value lines
  mitos-gate lint <file.lean>...                 gate 1 on plugin sources
  mitos-gate imports                             import rule for core/ (Init, Std, Mitos.Core, Mitos.Impl;
                                                 core/Mitos/Proofs may also import Mitos.Proofs and Mathlib;
                                                 a core/Mitos/Core file outside the plugin-surface closure
                                                 may also import Mathlib; a file in that closure imports
                                                 only Init, Std, Mitos.Core)
                                                 and for gate/ (Init, Std, Lean, MitosGate)
                                                 and for gate/MitosGate/Base.lean and gate/MitosGate/Base/
                                                 (Init, Std, Lean.Data.Json, MitosGate.Base)
                                                 and for gate/vendor/l4yaml/ ({", ".intercalate Imports.vendorImports})
                                                 and for gate/ outside gate/vendor/: {Imports.vendorName}
                                                 appears only in {Imports.seamFile}, including comments;
                                                 that exact seam may also import it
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
  mitos-gate runlog [--base <dir>] --head <dir>   run-log records parse, one per (task, role, attempt),
                                                 each record file named by its key; with --base, every
                                                 day file equals the base and every base record file
                                                 is kept
  mitos-gate content-id <base> <head> [--verbose]
                                                 the id a verdict covers: the diff from the merge-base,
                                                 whitespace and where each hunk applies included
  mitos-gate carry <base> <verified-head> <head>  whether a verdict carries: the branch's pushes on
                                                 standard input (the REST activity route as TSV),
                                                 all updater rebases from the verified head to the
                                                 head, and the same content id
  mitos-gate sandbox argv author --repo <dir> --toolchain <dir> --workspace <dir> --scratch <dir>
                                [--seconds N] -- <command> [arg]...
  mitos-gate sandbox argv worker [--seconds N] -- <program> [arg]...
                                                 print each argument followed by a NUL byte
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
  mitos-gate land-view DIR REPO MAIN [LIMIT]     display visible open PR requests for manual review
  mitos-gate land-answers [<snapshot.json>]        the selected merge candidate and protected replies, as JSON
  mitos-gate land-closes <repo> <pull.json> [<issues-dir>]
                                                 the issues a land merge of the pull request closes:
                                                 those its body names, and with the issue reads in
                                                 <issues-dir>, those that are open issues of <repo>
  mitos-gate land [<snapshot.json>]              the landing decision for one snapshot (file, or standard
                                                 input): who is next, what is pushed, the caller's step,
                                                 who wakes; one line of JSON. Exit 1: snapshot refused
  mitos-gate speech --owner <login> --pr <n> [--pushes <tsv>] [--no-spec] <comments.json>
                                                 what each of <login>'s issue comments on the pull
                                                 request says: one line each (id, reading, why); the
                                                 pushes are the branch's activity as carry reads it;
                                                 --no-spec says the pull request changes no spec path,
                                                 and without it a bare /land does not approve
  mitos-gate snapshot [--require-queue-git] <dir> the snapshot land reads, from the REST reads that
                                                 gate/snapshot-fetch.sh saved in <dir>, with content
                                                 ids and replays from git in this clone; a failed
                                                 read holds the pull requests that need it;
                                                 --require-queue-git stops on an unavailable base,
                                                 replay or content id for any protected PR or an
                                                 ordinary PR that passed review admission
  mitos-gate shadow <dir>                        what the decide records of a window would have done,
                                                 against what merged, from the folder that
                                                 gate/shadow-fetch.sh wrote: one line per merge, then
                                                 the counts, the cost and the runs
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
    IO.println s!"::error::{RunLog.escapeData (oneLine msg)}"
    return 1

def cli (args : List String) : IO UInt32 := do
  match args with
  | "lint" :: files@(_ :: _) =>
    let env ← Lint.syntaxEnv
    let mut bad := 0
    for f in files do
      let vs ← Lint.check env Accept.pluginImports (← IO.FS.readFile f)
      for v in vs do IO.println (ciLine (v.render f))
      bad := bad + vs.size
    IO.println s!"{bad} violation(s)"
    return if bad == 0 then 0 else 1
  | ["imports"] =>
    let vs ← Imports.check "core" ["core" / ".lake"]
    let vs := vs ++ (← Imports.check "gate")
    let vs := vs ++ (← Imports.checkSeam "gate")
    for v in vs do IO.println (ciLine v)
    IO.println s!"{vs.size} import violation(s) in core/ and gate/"
    return if vs.isEmpty then 0 else 1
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
      Accept.runAccept c
  | "runlog" :: rest => RunLog.cli rest usage
  | "content-id" :: rest => ContentId.cli rest usage
  | "carry" :: rest => Carry.cli rest usage
  | "sandbox" :: rest => Sandbox.cli rest usage
  | "cheats" :: rest => CheatsRun.cli rest usage
  | "land" :: rest => LandCli.cli rest usage
  | "land-view" :: rest => LandViewCli.cli rest
  | "land-answers" :: rest => LandCli.answersCli rest usage
  | "land-closes" :: rest => LandClosesCli.cli rest usage
  | "speech" :: rest => SpeechCli.cli rest usage
  | "review-route" :: rest => SnapshotCli.routeCli rest
  | "review-archive-floor" :: rest => SnapshotCli.archiveFloorCli rest
  | "snapshot" :: rest => SnapshotCli.cli rest usage
  | "shadow" :: rest => ShadowCli.cli rest usage
  | "workflow" :: rest => WorkflowCli.cli rest usage
  | "record" :: rest => LedgerCli.cli rest
  | "review" :: rest => ReviewCli.cli rest
  | "provenance" :: rest => ProvenanceCli.cli rest usage
  | "watch" :: rest => WatchCli.cli rest usage
  | _ => IO.eprintln usage; return 2

def main (args : List String) : IO UInt32 := do
  try cli args
  catch e =>
    IO.eprintln (ciLine s!"uncaught exception: {e}")
    return 1
