module

public import MitosRun
public import Lean.Data.Json

/-!
`mitos scan` and the compatibility CLI end to end on fixture git repositories (`RunTest/mkfixtures.sh`): the real
worker pipeline runs through the Lean driver and the built CLI, with private caches. The edits change a
copy of the first run's snapshot with `jq`. The reader, both modes of `mitos verify` and
`run/check-evidence.sh` each have to refuse the ones in their reach, and accept the unchanged copy.
The suite needs `bwrap`, unprivileged user namespaces, a non-root user and the built `mitos-gate`,
as the worker does.
-/

public section

namespace RunTest.Suite.Graph

open MitosRun
open Lean (Json)

partial def findRoot (d : System.FilePath) : IO System.FilePath := do
  if ← (d / "run" / "lakefile.toml").pathExists then return d
  match d.parent with
  | some p => findRoot p
  | none => throw (IO.userError "no folder above here holds run/lakefile.toml")

def sh (cmd : String) (args : Array String) : IO (UInt32 × String) := do
  let o ← IO.Process.output { cmd, args }
  return (o.exitCode, o.stdout ++ o.stderr)

/-- Runs every action on a thread of its own and gives their results in order. It waits for all of
them before it throws the first error, so none still writes in the suite's folder afterwards. -/
def together {α : Type} (actions : List (IO α)) : IO (List α) := do
  let tasks ← actions.mapM fun act => IO.asTask act .dedicated
  (← tasks.mapM fun t => IO.wait t).mapM IO.ofExcept

def exists' (p : System.FilePath) : IO Bool := p.pathExists

/-- What `jq` prints for `program` over the lines of a snapshot, taken as one array. `fix` puts the counts of
the first line and the ids right again after a change, so nothing but the change itself is wrong. -/
def jqLines (program : String) (file : System.FilePath) (flags : Array String := #["-c"]) : IO String := do
  let fix := "def fix: .[0].files = ([.[1:][] | select(.kind == \"file\")] | length) | " ++
    ".[0].builds = ([.[1:][] | select(.kind == \"build\")] | length) | " ++
    ".[0].entries = ([.[1:][] | (.found // []) | length] | add // 0) | " ++
    "reduce range(1; length) as $i ({a: ., n: 0}; if .a[$i].found then " ++
    "reduce range(0; .a[$i].found | length) as $j (.; .a[$i].found[$j].id = .n | .n += 1) else . end) | .a; "
  let o ← IO.Process.output { cmd := "jq", args := flags ++ #["-s", fix ++ program, file.toString] }
  unless o.exitCode == 0 do throw (IO.userError s!"jq {program}: {o.stderr}")
  return o.stdout

/-- Whether `program` holds of the lines of a snapshot. -/
def jqHolds (program : String) (file : System.FilePath) : IO Bool := do
  return (← jqLines program file).trimAscii.toString == "true"

/-- The entries of a worker cache, less any `.new-` directory a store left; 0 when it is missing. -/
def countEntries (d : System.FilePath) : IO Nat := do
  try return ((← d.readDir).filter fun e => !e.fileName.startsWith ".").size catch _ => return 0

/-- The blob that an extractor read at the `go.mod` of a repository. -/
def blobOf (s : Mitos.Snapshot) (repo : String) : Option String :=
  s.files.findSome? fun f => match f.outcome with
    | .read _ blob _ => if f.repo == repo && f.path == "go.mod" then some blob else none
    | _ => none

/-- When `d` was last changed, as its metadata says, if it exists. -/
def stampOf (d : System.FilePath) : IO (Option IO.FS.SystemTime) := do
  try return some (← d.metadata).modified catch _ => return none

def reposTsv (rows : List (String × String)) : String :=
  "# name\turl\tcommit\tlicence (SPDX)\n" ++
    String.join (rows.map fun (n, c) => s!"{n}\tfile://{c}\tMIT\n")

/-- Graph owns the runner side of the same hand-written contract that Suite.Extract
checks against the gate. In particular the reader never prints its own examples. -/
private def contracts (root : System.FilePath) : IO (List (String × Bool)) := do
  let dir := root / "tests" / "contracts"
  let f ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "extract.json")))
  let good ← IO.ofExcept (f.getObjValAs? (List String) "accept")
  let bad ← IO.ofExcept (f.getObjValAs? (List String) "reject")
  let mark ← IO.ofExcept (f.getObjVal? "badMark")
  let asked ← IO.ofExcept (f.getObjValAs? (List String) "asked")
  let wire ← IO.ofExcept (f.getObjValAs? String "wire")
  let selected ← IO.ofExcept (f.getObjValAs? String "selected")
  let replies ← IO.FS.readFile (dir / "run.jsonl")
  let files := ["tests/contracts/web/go.mod", "tests/contracts/sdk/go.mod"]
  let provides : Mitos.Run.Mark := ⟨"go.module", [("module", ⟨7, 15⟩)]⟩
  let requires : Mitos.Run.Mark := ⟨"go.requirement", [("module", ⟨41, 15⟩), ("version", ⟨57, 6⟩)]⟩
  return [
    ("shared identifiers", good.length == 3 && bad.length == 7 &&
      good.all validIdent && bad.all (!validIdent ·)),
    ("shared paths encode byte for byte", (listText asked).toUTF8 == wire.toUTF8),
    ("shared select preserves the requested subsequence", (parseSelect "GoMod" asked selected).toOption ==
      some [("é a/go.mod", .source), ("go.mod", .source), ("é a/go.mod", .source)]),
    ("shared run preserves each file and its ordered marks",
      match parseRun files replies with
      | .ok [web, sdk] => [web.file, sdk.file] == files && web.status == "ok" && sdk.status == "ok" &&
        web.marks == [provides, requires] && sdk.marks == [provides]
      | _ => false),
    ("shared replies in the wrong order fail", !(parseRun files.reverse replies).isOk),
    ("shared negative offset fails", !(parseMark mark).isOk) ]

/-- `mitos graph`, and `mitos-run providers`, which prints the same for the benchmark, run outside the
checkout with no home, credentials or tool search path. -/
private def compareView (bin file : System.FilePath) (expected : UInt32) : IO Bool := do
  IO.FS.withTempDir fun empty => do
    let view (name : String) (args : Array String) := IO.Process.output {
      cmd := "env", cwd := some empty,
      args := #["-i", "PATH=/nonexistent", (bin / name).toString] ++ args ++ #[file.toString] }
    let old ← view "mitos-run" #["providers"]
    let new ← view "mitos" #["graph", "--snapshot"]
    return old.exitCode == expected && new.exitCode == expected &&
      new.stdout == old.stdout && new.stderr == old.stderr &&
      (if expected == 0 then new.stdout.contains "Coverage | files read" else !new.stderr.isEmpty)

/-- The product queries read a real snapshot with the checkout, Git, Lean and
credentials absent from the working directory and environment. -/
private def offlineQueries (bin pin missing : System.FilePath) :
    IO (List (String × Bool)) :=
  IO.FS.withTempDir fun empty => do
    let run (args : Array String) := IO.Process.output {
      cmd := "env", cwd := some empty,
      args := #["-i", "PATH=/nonexistent", (bin / "mitos").toString] ++ args }
    let view (args : Array String) (dir : System.FilePath) :=
      run (args ++ #["--snapshot", (dir / "snapshot.jsonl").toString])
    let byKey := #["consumers", "example.com/sdk"]
    let pair := #["explain", "web", "sdk"]
    let first ← view byKey pin
    let again ← view byKey pin
    let why ← view pair pin
    let alone ← view byKey missing
    let absent ← view pair empty
    let unsafePath ← run (byKey ++ #["--snapshot", "bad\n\x1b[31m.json"])
    IO.FS.writeFile (empty / "snapshot.jsonl") "{"
    let malformed ← view byKey empty
    let usage ← run (pair ++ #["--snapshot", "x", "--snapshot", "y"])
    -- Each document is read by jq, which shares no code with Mitos.
    let holds (r : IO.Process.Output) (filter : String) : IO Bool := do
      IO.FS.writeFile (empty / "out.json") r.stdout
      return (← sh "jq" #["-es", "length == 1 and (.[0] | " ++ filter ++ ")", (empty / "out.json").toString]).1 == 0
    let doc ← view (byKey ++ #["--json"]) pin
    let docHolds ← holds doc (".version == 1 and .result.verification == \"unverified\" and (.result as $r | " ++
      "[$r.answer.findings[] | .subject as $s | .answers[].witnesses[].key.support | map(. as $i | $r.evidence[] | " ++
      "select(.id == $i) | [.repo, .path, .site.start, .site.len])]) == " ++
      "[[[\"web\",\"go.mod\",41,15],[\"sdk\",\"go.mod\",7,15]]]")
    let failed := [(1, "unreadable_snapshot", ← run (byKey ++ #["--json", "--snapshot", "none"])),
      (2, "malformed_snapshot", ← view (byKey ++ #["--json"]) empty),
      (2, "invalid_request", ← run (pair ++ #["--json", "--report", "x"]))]
    let failedHold ← failed.allM fun (exit, code, r) => do
      return r.exitCode == exit && r.stderr.startsWith s!"mitos: {code}: " && (← holds r s!".error.code == \"{code}\"")
    let evidence (r : IO.Process.Output) := r.exitCode == 0 && r.stderr.isEmpty &&
      r.stdout.contains "web -> sdk | direct" &&
      r.stdout.contains "Go module declaration [go-module] example.com/sdk" &&
      r.stdout.contains "web@40828f5b815dbe8e19e27c121c7ee1393e0d4d83:go.mod bytes 41+15" &&
      r.stdout.contains "sdk@5428f3ae9c5843c736d200a967f0666b451c3534:go.mod bytes 7+15" &&
      r.stdout.contains "does not show what was built or deployed"
    return [
      ("offline consumers lists the declaration once and repeats byte for byte",
        evidence first && evidence again && first.stdout.contains "Consumers (1): web" &&
          first.stdout == again.stdout),
      ("offline explain includes scope, both locations and gaps", evidence why &&
        why.stdout.contains "scope runtime, rule go.require" && why.stdout.contains "Incomplete coverage"),
      ("missing provider leaves the actual unresolved reference", alone.exitCode == 0 &&
        alone.stdout.contains "No declaration in this snapshot" && alone.stdout.contains "Unresolved " &&
        alone.stdout.contains "go.mod bytes 41+15" && !alone.stdout.contains "web -> sdk"),
      ("a missing snapshot exits 1", absent.exitCode == 1 && absent.stdout.isEmpty && !absent.stderr.isEmpty),
      ("unreadable paths cannot inject a new line or control sequence", unsafePath.exitCode == 1 &&
        unsafePath.stdout.isEmpty && unsafePath.stderr.startsWith "mitos: unreadable_snapshot: cannot read snapshot bad??[31m.json" &&
        !unsafePath.stderr.contains "\x1b" && (unsafePath.stderr.splitOn "\n").length == 2),
      ("a file that is no snapshot exits 2", malformed.exitCode == 2 && malformed.stdout.isEmpty && !malformed.stderr.isEmpty),
      ("a repeated --snapshot exits 2", usage.exitCode == 2 && usage.stderr.startsWith "mitos: invalid_request: "),
      ("--json writes one document with the edge and its positions, and nothing on standard error",
        doc.exitCode == 0 && doc.stderr.isEmpty && docHolds),
      ("each error with --json is one document with its code, and its message on standard error", failedHold) ]

/-- Keep every diagnostic and phase in order, ignoring only elapsed time. -/
private def stableLines (err : String) : List String :=
  (err.splitOn "\n").map fun line =>
    if line.startsWith "mitos-run: phase " && line.endsWith " ms" then
      String.intercalate ": " (line.splitOn ": ").dropLast
    else line

/-- Compare both executables on the same inputs. Exit 1 publishes the snapshot.
Exit 2 must leave neither a snapshot nor an unfinished one. -/
private def compareScan (bin out : System.FilePath) (flags : List String) (expected : UInt32)
    (diagnostic : String := "") : IO (UInt32 × Bool) := do
  let other := System.FilePath.mk (out.toString ++ "-legacy")
  let scan (exe verb : String) (dest : System.FilePath) := IO.Process.output {
    cmd := (bin / exe).toString, args := #[verb, "--out", dest.toString] ++ flags.toArray }
  let old ← scan "mitos-run" "graph" other
  let new ← scan "mitos" "scan" out
  let mut same := old.exitCode == expected && new.exitCode == expected &&
    new.stdout == old.stdout && stableLines new.stderr == stableLines old.stderr &&
    (diagnostic.isEmpty || new.stderr.contains diagnostic)
  for name in ["snapshot.jsonl", "snapshot.jsonl.tmp"] do
    if expected == 2 || name == "snapshot.jsonl.tmp" then
      if (← (out / name).pathExists) || (← (other / name).pathExists) then same := false
    else
      unless (← IO.FS.readBinFile (out / name)) == (← IO.FS.readBinFile (other / name)) do same := false
  -- An absent snapshot exits 1 in the viewer.
  let view ← compareView bin (out / "snapshot.jsonl") (if expected == 2 then 1 else 0)
  return (new.exitCode, same && view)

/-- Exercise the installed entry point with its built-in gate, including reuse across
two commits at the same URL. All caches, clones and fault injection stay in tmp. -/
private def replay (root tmp clones : System.FilePath) (webRow header saved : String) :
    IO (List (String × Bool)) := do
  let run := root / "run"
  let bin := run / ".lake" / "build" / "bin"
  let cli := (bin / "mitos").toString
  let workers := tmp / "worker-cache"
  let args (repos out : System.FilePath) := #["scan", "--repos", repos.toString, "--out", out.toString,
    "--mitos-root", root.toString, "--workspace", (root / "examples" / "acme").toString,
    "--clones", clones.toString, "--worker-cache", workers.toString]
  let cached (repos out : System.FilePath) (jobs : String) :=
    sh cli (args repos out ++ #["--jobs", jobs, "--result-cache", (tmp / "results").toString])
  let same (d : System.FilePath) : IO Bool := do
    return (← IO.FS.readFile (d / "snapshot.jsonl")) == saved
  let providers (d : System.FilePath) := sh cli #["graph", "--snapshot", (d / "snapshot.jsonl").toString]
  let repos := tmp / "repos.tsv"
  let cold := tmp / "cold"
  let warm := tmp / "warm"
  let (c1, l1) ← cached repos cold "1"
  let (c4, l4) ← cached repos warm "4"
  let (view, lines) ← providers warm
  let viewed ← compareView bin (warm / "snapshot.jsonl") 0
  IO.FS.writeFile (tmp / "results" / "mitos-results-v2" / "GoMod.marks") "damaged"
  let repaired := tmp / "repaired"
  let (cr, lr) ← cached repos repaired "1"
  let sdk := tmp / "sdk"
  IO.FS.writeFile (sdk / "go.mod") "module example.com/tools\n\ngo 1.15\n"
  IO.FS.writeFile (sdk / "empty.go") "package main\n"
  let (added, err) ← sh "git" #["-C", sdk.toString, "add", "empty.go"]
  unless added == 0 do throw (IO.userError err)
  let (code, msg) ← sh "git" #["-C", sdk.toString, "-c", "user.name=fixture",
    "-c", "user.email=fixture@example.com", "commit", "-qam", "rename module"]
  unless code == 0 do throw (IO.userError msg)
  let (status, rev) ← sh "git" #["-C", sdk.toString, "rev-parse", "HEAD"]
  unless status == 0 do throw (IO.userError rev)
  let changed := tmp / "changed"
  let next := tmp / "changed.tsv"
  IO.FS.writeFile next (header ++ webRow ++ s!"sdk\tfile://{sdk}\t{rev.trimAscii}\tMIT\n")
  let (cc, lc) ← cached next changed "4"
  let empty ← jqHolds ("[.[] | select(.extractor == \"GoEnv\" and .repo == \"sdk\" and .path == \"empty.go\") | " ++
    "[.end, .found]] == [[\"read\", []]]") (changed / "snapshot.jsonl")
  let fact ← jqHolds ("any(.[] | select(.repo == \"sdk\") | (.found // [])[]; .type == \"go.module\" and " ++
    ".fields[0].text == \"example.com/tools\" and .fields[0].len == 17)") (changed / "snapshot.jsonl")
  let (_, replaced) ← providers changed
  let (evidence, _) ← sh (run / "check-evidence.sh").toString
    #[next.toString, clones.toString, (changed / "snapshot.jsonl").toString]
  let missing := tmp / "missing"
  let alone := tmp / "alone.tsv"
  IO.FS.writeFile alone (header ++ webRow)
  let (cm, lm) ← cached alone missing "1"
  let (vm, unresolved) ← providers missing
  let gap ← compareView bin (missing / "snapshot.jsonl") 0
  return [
    ("cold private results at one job give the same snapshot",
      c1 == 0 && l1.contains "GoMod: 0 reused, 2 fresh" && (← same cold)),
    ("warm private results at four jobs give the same snapshot",
      c4 == 0 && l4.contains "GoMod: 2 reused, 0 fresh" && l4.contains "staged 0 blobs" && (← same warm)),
    ("both offline viewers preserve gaps and evidence", viewed && gap && lines.contains "Incomplete coverage"),
    ("damaged private results force fresh extraction and the snapshot is still the same",
      cr == 0 && lr.contains "ignoring the cached GoMod entry" && lr.contains "GoMod: 0 reused, 2 fresh" &&
      (← same repaired)),
    ("graph shows the two sides of the edge", view == 0 &&
      lines.contains "web -> sdk | direct" && lines.contains "bytes 41+15" && lines.contains "bytes 7+15"),
    ("changed bytes replace the provider and replay against Git",
      cc == 0 && lc.contains "GoMod: 1 reused, 1 fresh" && fact && evidence == 0 &&
        !replaced.contains "web -> sdk" && replaced.contains "declares Go module declaration [go-module] example.com/tools"),
    ("a fresh Go file without environment lookups has one successful empty GoEnv row",
      cc == 0 && lc.contains "GoEnv: 0 reused, 1 fresh" && empty),
    ("a missing provider leaves a successful scan and an unresolved requirement",
      cm == 0 && lm.contains "GoMod: 1 reused, 0 fresh" && vm == 0 &&
      unresolved.contains "Unresolved Go module declaration [go-module] example.com/sdk at web@" && !unresolved.contains "web -> sdk") ]

/-- Extraction through a gate that dies or relabels a mark, on the fixture's first two commits. -/
private def faults (root tmp clones : System.FilePath) (webRow header : String) :
    IO (List (String × Bool)) := do
  let cli := (root / "run" / ".lake" / "build" / "bin" / "mitos").toString
  let args (repos out : System.FilePath) := #["scan", "--repos", repos.toString, "--out", out.toString,
    "--mitos-root", root.toString, "--workspace", (root / "examples" / "acme").toString,
    "--clones", clones.toString, "--worker-cache", (tmp / "worker-cache").toString]
  let repos := tmp / "repos.tsv"
  let alone := tmp / "alone-faults.tsv"
  IO.FS.writeFile alone (header ++ webRow)
  -- A dead process *after* a successful selection must abort the CLI. Keep the
  -- original test of a dead process during selection below as a separate control.
  let stop := tmp / "stop-run.sh"
  IO.FS.writeFile stop "#!/bin/sh\nif [ \"$2\" = run ]; then kill -9 $$; fi\nexec \"$GATE\" \"$@\"\n"
  discard <| sh "chmod" #["+x", stop.toString]
  let lost := tmp / "lost"
  let r ← IO.Process.output {
    cmd := cli, args := args alone lost ++ #["--gate", stop.toString],
    env := #[("GATE", some (root / ".lake" / "build" / "bin" / "mitos-gate").toString)] }
  -- A worker whose every line is well formed, but whose toy marks name another model's type or a span that
  -- the file does not have. The control passes the same lines through unchanged.
  let relabel := tmp / "relabel.sh"
  IO.FS.writeFile relabel r#"#!/bin/sh
if [ "$2" != run ]; then exec "$GATE" "$@"; fi
out=$("$GATE" "$@"); code=$?
[ -z "$out" ] || printf '%s\n' "$out" | sed "/\"type\":\"toy.requirement\"/$EDIT"
exit $code
"#
  discard <| sh "chmod" #["+x", relabel.toString]
  let relabeled (edit : String) (out : System.FilePath) := IO.Process.output {
    cmd := cli, args := args repos out ++ #["--gate", relabel.toString],
    env := #[("GATE", some (root / ".lake" / "build" / "bin" / "mitos-gate").toString),
      ("EDIT", some edit)] }
  let kept ← relabeled "s/toy.requirement/toy.requirement/g" (tmp / "kept")
  let mismatch ← relabeled "s/toy.requirement/go.env-read/g" (tmp / "mismatch")
  let outside ← relabeled "s/\"start\":[0-9]*/\"start\":99999999999999999999/g" (tmp / "outside")
  let ends (why : String) (dir : String) := jqHolds ("[.[] | select(.extractor == \"ToyRequire\" and .role) | " ++
    s!"[.end, .why]] | length > 0 and all(. == [\"refused\", {why}])") (tmp / dir / "snapshot.jsonl")
  let refusal ← ends "{kind: \"undeclared\", type: \"go.env-read\", fields: [\"name\"]}" "mismatch"
  let unread ← ends "{kind: \"unread\", mark: 0}" "outside"
  let verify ← IO.Process.output { cmd := cli, args := #["verify", (tmp / "mismatch" / "snapshot.jsonl").toString,
    "--repos", repos.toString, "--mitos-root", root.toString,
    "--workspace", (root / "examples" / "acme").toString, "--clones", clones.toString,
    "--worker-cache", (tmp / "worker-cache").toString] }
  return [
    ("verify refuses the snapshot of a scan with refused marks and prints no identity",
      verify.exitCode == 1 && !verify.stdout.contains "sha256:" &&
        (verify.stdout ++ verify.stderr).contains "the snapshot has a file whose worker failed or whose marks were refused"),
    ("a worker's undeclared type is refused, and the same lines unchanged are admitted",
      kept.exitCode == 0 && mismatch.exitCode == 1 && refusal && mismatch.stdout.contains " 1 edges"),
    ("a worker's span outside the file refuses its file, and the scan is saved",
      outside.exitCode == 1 && unread && outside.stdout.contains " 1 edges"),
    ("a failed extraction exits 2 and leaves no snapshot",
      r.exitCode == 2 && r.stderr.contains "extract run: exited 137" &&
      !(← exists' (lost / "snapshot.jsonl")) && !(← exists' (lost / "snapshot.jsonl.tmp"))) ]

/-- What a person reviewed in each model, written again here. A model that joins acme or
changes its declaration changes this table too. -/
private def reviewed : List (String × List Mitos.ObsType) :=
  let type (name : String) (scope : Mitos.Scope) (site kind : String) (shapes : List (List String)) :
      Mitos.ObsType :=
    { name, scope, site, shapes := shapes.map fun fields => { fields, key := some ⟨kind, [.field site]⟩ } }
  [("DeployBinding",
     [{ name := "deploy.workload", scope := .runtime, site := "program"
        shapes := [⟨["environment", "workload", "program"], none⟩] },
      { name := "deploy.binding", scope := .runtime, site := "key"
        shapes := [⟨["environment", "workload", "key", "service"], none⟩] },
      { name := "deploy.binding-gap", scope := .runtime, site := "at"
        shapes := [⟨["environment", "workload", "key", "at"], none⟩,
          ⟨["environment", "workload", "at"], none⟩, ⟨["at"], none⟩], gap := true }]),
   ("GhaUses", [type "gha.uses" .build "value" "gha-uses" [["value"]]]),
   ("GoEnv", [type "go.env-read" .runtime "key" "env" [["key"]]]),
   ("GoGrpcClient",
     [{ name := "grpc.client-call", scope := .runtime, site := "method"
        shapes := [⟨["client", "package", "constructor", "receiver", "method"], none⟩,
          ⟨["package", "constructor", "method"], none⟩] },
      { name := "grpc.client-gap", scope := .runtime, site := "constructor"
        shapes := [⟨["constructor"], none⟩], gap := true },
      { name := "grpc.raw-call", scope := .runtime, site := "call"
        shapes := [⟨["receiver", "call"], none⟩, ⟨["call"], none⟩] }]),
   ("GoGrpcConn",
     [{ name := "grpc.connection", scope := .runtime, site := "use"
        shapes := [⟨["dial", "conn", "key", "constructor", "use"], none⟩,
          ⟨["dial", "conn", "key", "use"], none⟩] },
      { name := "grpc.connection-gap", scope := .runtime, site := "use"
        shapes := [⟨["constructor", "use"], none⟩, ⟨["use"], none⟩], gap := true },
      { name := "go.main", scope := .runtime, site := "package"
        shapes := [⟨["package"], none⟩] }]),
   ("GoGrpcServer",
     [{ name := "grpc.registration", scope := .runtime, site := "register"
        shapes := [⟨["package", "register"], none⟩, ⟨["register"], none⟩] },
      { name := "grpc.registration-gap", scope := .runtime, site := "register"
        shapes := [⟨["register"], none⟩], gap := true },
      { name := "grpc.handler", scope := .runtime, site := "register"
        shapes := [⟨["register", "type"], none⟩, ⟨["register", "package", "type"], none⟩] },
      { name := "grpc.handler-gap", scope := .runtime, site := "register"
        shapes := [⟨["register"], none⟩], gap := true },
      { name := "go.method", scope := .runtime, site := "method"
        shapes := [⟨["package", "type", "method"], none⟩] }]),
   ("GoGrpcStub",
     [{ name := "grpc.stub-method", scope := .runtime, site := "method"
        shapes := [["package", "constructor", "client", "method", "operation"],
          ["package", "constructor", "client", "method", "constant", "operation"]].map
          (⟨·, some ⟨"grpc-method", [.field "operation"]⟩⟩) },
      { name := "grpc.stub-gap", scope := .runtime, site := "method"
        shapes := [⟨["package", "constructor", "client", "method"], none⟩], gap := true },
      { name := "grpc.stub-service", scope := .runtime, site := "register"
        shapes := [⟨["package", "register", "descriptor", "service"], none⟩] }]),
   ("GoImport", [type "go.import" .runtime "package" "go-package" [["package"], ["alias", "package"]]]),
   ("GoMod", [type "go.module" .runtime "module" "go-module" [["module"]],
     type "go.requirement" .runtime "module" "go-module" [["module", "version"]],
     { name := "go.replace", scope := .runtime, site := "module", shapes := [⟨["module", "target"], none⟩] }]),
   ("LeanImport",
     [{ name := "lean.import", scope := .build, site := "import"
        shapes := [["import", "name"], ["public", "import", "name"], ["meta", "import", "name"],
          ["public", "meta", "import", "name"], ["import", "all", "name"],
          ["meta", "import", "all", "name"]].map (⟨·, some ⟨"lean-module", [.field "name"]⟩⟩) },
      { name := "lean.header", scope := .build, site := "end"
        shapes := [["end"], ["end", "module"], ["end", "prelude"], ["end", "module", "prelude"]].map
          (⟨·, none⟩) },
      { name := "lean.header-invalid", scope := .build, site := "at", shapes := [⟨["at"], none⟩], gap := true },
      { name := "lean.header-unsupported", scope := .build, site := "at", shapes := [⟨["at"], none⟩]
        gap := true }]),
   ("ProtoRpc",
     [{ name := "proto.rpc", scope := .runtime, site := "method"
        shapes := [
          ⟨["package", "service", "method"], some ⟨"grpc-method",
            [.lit "/", .field "package", .lit ".", .field "service", .lit "/", .field "method"]⟩⟩,
          ⟨["service", "method"], some ⟨"grpc-method",
            [.lit "/", .field "service", .lit "/", .field "method"]⟩⟩] },
      { name := "proto.rpc-gap", scope := .runtime, site := "method", shapes := [⟨["method"], none⟩]
        gap := true }]),
   ("ToyRequire", [type "toy.requirement" .runtime "name" "toy" [["name"]]])]

/-- For each plugin, with the declaration its built worker printed: a mark of each declared type and shape is
admitted and its snapshot verifies, in every role. A well-formed mark of another type or field list refuses
its file, and the reader refuses a snapshot that claims one. A snapshot that lists other types than the
workspace's model declares is refused too, even where each of its observations is the very same. -/
private def declarationChecks (base : Gathered) : List (String × Bool) :=
  let all := reviewed.flatMap (·.2)
  -- Whether a rule reads an observation of the type, and whether the table asks about it.
  let spoken (t : Mitos.ObsType) : Bool × Bool :=
    let p : Mitos.Run.Placed :=
      { id := 0, repo := "r", rev := "a", path := "f", origin := .extractor "P", role := .source
        scope := .runtime, gap := false, ident := some ⟨"k", "x"⟩, site := ⟨0, 1⟩, obs := ⟨t.name, []⟩ }
    (readBy ruleRows p, table.asks .dependency p)
  ("each model declares what was reviewed",
    base.plugins.map (fun p => (p.name, p.types)) == reviewed) ::
  ("the rules read these types, and each other declared type with a key is asked about, but for a toy requirement, a Lean import and the gRPC methods of a stub and a proto file",
    ruleRows == [⟨"go.require", [], [["go.requirement"], ["go.module"]]⟩,
      ⟨"go.import-root", [], [["go.import"], ["go.module"]]⟩] &&
    (all.filter fun t => t.shapes.any (·.key.isSome)).map (fun t => (t.name, spoken t)) ==
      [("gha.uses", (false, true)), ("go.env-read", (false, true)),
        ("grpc.stub-method", (false, false)), ("go.import", (true, true)),
        ("go.module", (true, false)), ("go.requirement", (true, true)), ("lean.import", (false, false)),
        ("proto.rpc", (false, false)),
        ("toy.requirement", (false, false))]) ::
  base.plugins.flatMap fun plugin =>
  [Mitos.Role.source, .test, .example, .generated, .vendored, .fixture].flatMap fun role =>
    -- Each field of a mark takes one byte, so the text is as long as the longest field list tried.
    let src : Source := ⟨⟨"r", "url", "rev", "MIT"⟩, "file", "abcdefg", "0", role, "blob"⟩
    let prepared (plugin : Plugin) : Prepared :=
      ⟨⟨"", "", "", "", ""⟩, [⟨"r", "url", "rev", "MIT", 0⟩], [plugin], [], [[.ask src]], []⟩
    let mark (t : Mitos.ObsType) (fields : List String) : Mitos.Run.Mark :=
      ⟨t.name, fields.zipIdx.map fun (n, i) => (n, ⟨i, 1⟩)⟩
    let judge (plugin : Plugin) (t : Mitos.ObsType) (fields : List String) :=
      judgeOne plugin src ⟨src.work, "ok", [mark t fields]⟩
    -- The snapshot of a scan whose model declares `types` alone.
    let scanned (types : List Mitos.ObsType) (t : Mitos.ObsType) (fields : List String) : Mitos.Snapshot :=
      let plugin := { plugin with types }
      { (prepared plugin).base with items := [.ran (judge plugin t fields)] }.snapshot
    let verifies (s : Mitos.Snapshot) := (encode s).isSome &&
      Verify.accepts s (Verify.replay (prepared plugin) s).snapshot
    let shapes (ts : List Mitos.ObsType) := ts.flatMap fun t => t.shapes.map fun sh => (t, sh.fields)
    let own := shapes plugin.types
    let unregistered : Mitos.ObsType := ⟨"unregistered", .runtime, "x", [⟨["x"], none⟩], false⟩
    let foreign := (shapes (unregistered :: all)).filter fun x => !plugin.types.any (·.name == x.1.name)
    -- A declared type with a field more, or with its fields in the other order.
    let reshaped := own.flatMap fun (t, fields) =>
      ([fields ++ ["other"], fields.reverse].filter (!(t.shapes.map (·.fields)).contains ·)).map fun ns =>
        ({ t with shapes := [{ fields := ns }] }, ns)
    -- The declared type and shape, whose key begins with a fixed text. A gap has no key.
    let rekeyed (t : Mitos.ObsType) (fields : List String) : Mitos.ObsType :=
      { t with gap := false, shapes := [{ fields, key := some ⟨"other", [.lit "x/", .field t.site]⟩ }] }
    -- The snapshot of another model reads by itself and does not verify.
    let foreignModel (t : Mitos.ObsType) (fields : List String) :=
      let s := scanned [t] t fields
      (encode s).isSome && s.entries.length == 1 && !verifies s
    [(s!"{plugin.name}: each declared type and shape is admitted and verifies in role {repr role}",
        !own.isEmpty && own.all fun (t, fields) =>
          let v := view (scanned plugin.types t fields)
          (judge plugin t fields).ends == .read [mark t fields] && verifies v.snapshot &&
          v.observations.map (fun p => (p.scope, p.gap)) == [(t.scope.within role, t.gap)] &&
          -- One observation is asked about, provides, or is listed as unused. A gap is none of them. A
          -- Lean import is accounted for by the provider questions: with no build context, it is in none.
          v.unresolved.length == (if t.shapes.any (·.key.isSome) && (spoken t).2 then 1 else 0) &&
          v.unused.length ==
            (if t.gap || t.name == "lean.import" ||
              t.shapes.any (·.key.isSome) && ((spoken t).1 || (spoken t).2) then 0 else 1) &&
          (match v.lean with
            | .ok lv => lv.noContext.length == (if t.name == "lean.import" && !t.gap then 1 else 0)
            | .error _ => false)),
     (s!"{plugin.name}: every other type or field list refuses its file, and its snapshot does not read, in role {repr role}",
        foreign.length ≥ 5 && !reshaped.isEmpty && (foreign ++ reshaped).all fun (t, fields) =>
          let forged := { scanned [t] t fields with extractors := [⟨plugin.name, plugin.digest, plugin.types⟩] }
          (judge plugin t fields).ends == .refused (.undeclared t.name fields) &&
          forged.entries.length == 1 && (encode forged).isNone),
     (s!"{plugin.name}: another key rule, scope or gap flag for a declared type does not verify in role {repr role}",
        own.all fun (t, fields) => foreignModel (rekeyed t fields) fields &&
          ([Mitos.Scope.runtime, .dev, .test, .build].filter (· != t.scope)).all
            (fun s => foreignModel { t with scope := s } fields) &&
          foreignModel { t with gap := !t.gap, shapes := [{ fields }] } fields),
     (s!"{plugin.name}: two called plugins of one name give no snapshot in role {repr role}",
        own.all fun (t, fields) =>
          let g : Gathered := { (prepared plugin).base with
            plugins := [plugin, plugin], items := [.ran (judge plugin t fields)] }
          (encode g.snapshot).isNone)]

/-- Where an edited snapshot is refused. -/
private inductive By where
  /-- The reader, by its form alone, so every command. -/
  | reader
  /-- Both modes of `mitos verify`, by the pinned files and the workspace. -/
  | verify
  deriving BEq

/-- One edit for each row of the threat model of #1313: what it does, the `jq` program over the lines as one
array, and who refuses it. `fix` keeps the counts and the ids right, so only the change itself can be
noticed. -/
private def edits : List (String × String × By) :=
  let on (x repo : String) (f : String) :=
    s!"map(if .extractor == \"{x}\" and .repo == \"{repo}\" and .end == \"read\" then {f} else . end) | fix"
  let req := on "GoMod" "web"
  let sel (cond : String) := s!"map(select({cond} | not)) | fix"
  [ ("a later version", ".[0].version = 6", .reader),
    ("another version of the rules", ".[0].rules = 2", .reader),
    ("an id twice", "fix | map(if .extractor == \"GoMod\" and .repo == \"web\" then .found[1].id = 0 else . end)", .reader),
    ("ids that do not start at 0", "map(if .found then .found |= map(.id += 1) else . end)", .reader),
    ("a last line cut off", ".[:-1]", .reader),
    ("a wrong count", ".[0].entries += 1", .reader),
    ("a field with no span", req "del(.found[1].fields[0].start)", .reader),
    ("a text shorter than its span", req ".found[1].fields[0].text |= .[1:]", .reader),
    ("an unknown field in the manifest", ".[0].extra = 1", .reader),
    ("an unknown field in an observation", req ".found[0].scope = \"runtime\"", .reader),
    ("a missing field", ".[0] |= del(.builds)", .reader),
    ("a renamed field", req ".found[1].fields[1].name = \"alias\"", .reader),
    ("a dropped field", req ".found[1].fields |= .[:1]", .reader),
    ("reordered fields", req ".found[1].fields |= reverse", .reader),
    ("observations out of order", req ".found |= reverse", .reader),
    ("another type of observation", req ".found[1].type = \"go.import\"", .reader),
    ("a relabeled toy requirement", on "ToyRequire" "web" ".found |= map(.type = \"go.env-read\" | .fields[0].name = \"key\")", .reader),
    ("another extractor's record", on "ToyRequire" "web" ".extractor = \"GoEnv\"", .reader),
    ("a record of an undeclared repository", req ".repo = \"other\"", .reader),
    ("a record twice", ". + [last(.[] | select(.end == \"skipped\"))] | fix", .reader),
    ("a hidden plugin with records", ".[0].extractors |= map(select(.name != \"GoMod\"))", .reader),
    ("no repository", ".[:1] | .[0].repos = [] | fix", .reader),
    ("no extractor", ".[:1] | .[0].extractors = [] | fix", .reader),
    ("a text that is not in the file", req ".found[1].fields[0].text |= .[:-1] + \"x\"", .verify),
    ("another version in a requirement", req ".found[1].fields[1].text |= .[:-1] + \"9\"", .verify),
    ("a displaced span", req ".found[1].fields[0].start += 1", .verify),
    ("another commit", ".[0].repos[0].commit = .[0].repos[1].commit", .verify),
    ("an untrusted repository URL", ".[0].repos[0].url = \"file:///missing\"", .verify),
    ("another licence", ".[0].repos[0].licence = \"ISC\"", .verify),
    ("hidden unreadable paths", ".[0].repos |= map(.unnamed = 0)", .verify),
    ("another blob", req ".blob = \"0123456789012345678901234567890123456789\"", .verify),
    ("another digest", ".[0].extractors[0].inputs = .[0].extractors[1].inputs", .verify),
    ("other declared scopes", ".[0].extractors |= map(.types |= map(.scope = \"build\"))", .verify),
    ("a hidden declared type", ".[0].extractors |= map(if .name == \"GoMod\" then .types |= .[:-1] else . end)", .verify),
    ("another role", req ".role = \"test\"", .verify),
    ("a missing record", sel ".extractor == \"GoMod\" and .repo == \"sdk\"", .verify),
    ("a hidden gap", sel ".end == \"skipped\" and .extractor == null", .verify),
    ("every gap hidden", sel ".end == \"skipped\"", .verify),
    ("another reason for a gap", "map(if .end == \"skipped\" and .extractor then .why = \"too_large\" else . end)", .verify),
    ("a gap told as an exclusion", "map(if .end == \"skipped\" and .extractor then .end = \"excluded\" | .why = \"ignored\" else . end)", .verify),
    ("a worker that failed", on "GoMod" "sdk" "del(.found) | .end = \"failed\" | .status = \"timeout\"", .verify),
    ("refused marks", on "GoMod" "sdk" "del(.found) | .end = \"refused\" | .why = {kind: \"repeated\"}", .verify),
    ("records in another order", ".[:1] + (.[1:] | reverse) | fix", .verify),
    ("a build context that no scan derives", ".[:1] + [{kind: \"build\", name: \"shop\", toolchain: \"v4\", " ++
      "inputs: [], complete: true, packages: [], files: []}] + .[1:] | fix", .verify) ]

/-- Compare both verifier modes against independent `jq` edits. One trusted selection suffices for all
edits. A real rescan below checks the reference and the coordinated omission. -/
private def verification (root tmp clones : System.FilePath) : IO (List (String × Bool)) := do
  let saved := tmp / "out1" / "snapshot.jsonl"
  let cli := root / "run" / ".lake" / "build" / "bin" / "mitos"
  let flags := ["--repos", (tmp / "repos.tsv").toString, "--mitos-root", root.toString,
    "--workspace", (root / "examples" / "acme").toString, "--clones", clones.toString,
    "--worker-cache", (tmp / "worker-cache").toString]
  let verify (file : System.FilePath) (args : List String) :=
    sh cli.toString (["verify", file.toString] ++ flags ++ args).toArray
  let (a, _) ← IO.ofExcept (verifyArgs (tmp / "prepare") flags)
  let p ← IO.ofExcept (← (prepare a).run)
  let supplied (s : Mitos.Snapshot) := (Verify.replay p s).snapshot
  let original ← IO.FS.readFile saved
  let control ← IO.ofExcept (readSnapshot original.toUTF8)
  let reference := supplied control
  let mut tests := [("verify rebuilds the complete fixture from the supplied marks",
      Verify.accepts control reference && (view control).edges.length == 1),
    ("the edits start from the snapshot itself, byte for byte",
      (← jqLines ".[]" saved) == original && (← jqLines "fix | .[]" saved) == original)]
  for (name, program, by') in edits do
    let text ← jqLines s!"{program} | .[]" saved
    let got := match readSnapshot text.toUTF8 with
      | .error _ => some By.reader
      | .ok s => if !Verify.accepts s (supplied s) && !Verify.accepts s reference then some .verify else none
    tests := (s!"{if by' == .reader then "the reader refuses" else "both modes refuse"} {name}",
      text != original && got == some by') :: tests
  -- Drop the requirement and put the counts and the later ids right. Nothing in what is left implies it.
  let removed := tmp / "subset.jsonl"
  IO.FS.writeFile removed (← jqLines
    "map(if .extractor == \"GoMod\" and .repo == \"web\" then .found |= .[:1] else . end) | fix | .[]" saved)
  let (c, summary) ← verify saved ["--rescan"]
  let (q, quick) ← verify saved []
  let (s, subset) ← verify removed []
  let (d, different) ← verify removed ["--rescan"]
  let (m, missing) ← verify (tmp / "missing-snapshot") ["--rescan"]
  let (f, failed) ← verify saved ["--rescan", "--repos", (tmp / "missing-repos").toString]
  let (_, digest) ← sh "sha256sum" #[saved.toString]
  let identity := s!"sha256:{(digest.take 64).toString}\n"
  let mut oldRefused := true
  for v in [2, 3, 4] do
    let old := tmp / s!"old-report-{v}.json"
    IO.FS.writeFile old (s!"\{\"edges\":[],\"facts\":null,\"version\":{v}}\n")
    let (o, oldVerify) ← verify old []
    let (op, oldView) ← sh cli.toString #["graph", "--snapshot", old.toString]
    let oldMsg := s!"unsupported_snapshot_version: the file has version {v}"
    oldRefused := oldRefused && o == 2 && oldVerify.contains oldMsg && op == 2 && oldView.contains oldMsg &&
      oldView.contains "scan again"
  return tests.reverse ++ declarationChecks p.base ++ [
    ("verify and the queries refuse a report of version 2, 3 or 4, name the version and ask for a scan", oldRefused),
    ("verify cannot substitute a gate, result cache or output directory",
      [["--gate", "other"], ["--result-cache", "old"], ["--out", "here"],
        ["--rescan", "--rescan"]].all fun extra => !(verifyArgs tmp (flags ++ extra)).isOk),
    ("verify rescan re-extracts through the built-in gate, prints the identity and displays policy skips",
      c == 0 && summary.contains "Full rescan matched" && summary.contains "Incomplete coverage" &&
        summary.contains identity && summary.contains "phase run GoMod" && !summary.contains "reused,"),
    ("verify supplied observations accepts the whole snapshot and prints the same identity",
      q == 0 && quick.contains identity && quick.contains "Completeness requires --rescan" &&
        !quick.contains "phase run GoMod"),
    ("verify supplied observations accepts a consistent subset and disclaims completeness",
      s == 0 && subset.contains "Verified supplied observations only" && subset.contains " 0 edges" &&
        subset.contains "Completeness requires --rescan" && !subset.contains "phase run GoMod"),
    ("verify rescan catches coordinated omission of a requirement and names its file",
      d == 1 && different.contains "rescan: the number of observations differs: GoMod, web, go.mod" &&
        different.contains "phase run GoMod"),
    ("verify refuses missing inputs without publishing success",
      m == 2 && missing.contains "missing-snapshot" && f == 2 && !failed.contains "Full rescan matched") ]

/-- Plugins that change by a byte, before a run and during one, and a plugin file with a bad name. -/
private def editedPlugins (root tmp bin : System.FilePath) (ws gate : String) (plugins : Nat)
    (flags : String → String → List String) : IO (List (String × Bool)) := do
  -- One plugin, then one corpus file, changed by a byte. A plugin's digest covers its own source and
  -- every model's files, as its worker is built from both.
  let ws2 := tmp / "ws2"
  discard <| sh "cp" #["-r", ws, ws2.toString]
  let digests (w : System.FilePath) := do
    return (← pluginDigests gate w root).toOption.getD []
  let names := (← digests ws).map (·.1)
  let d0 ← digests ws2
  let goMod := ws2 / "Plugins" / "GoMod.lean"
  let goModText ← IO.FS.readFile goMod
  IO.FS.writeFile goMod (goModText ++ " ")
  let d1 ← digests ws2
  let changed (a b : List (String × String)) := (a.zip b).filterMap fun (x, y) =>
    if x.2 != y.2 then some x.1 else none
  -- the plugin changes after the digests were taken: a gate that edits it before `select`
  let editor := tmp / "editor.sh"
  let kept := tmp / "GoMod.lean"
  IO.FS.writeFile kept goModText
  IO.FS.writeFile editor (s!"#!/bin/sh\ncp '{kept}' '{goMod}'\n" ++
    s!"[ \"$2\" = digest ] || printf ' ' >> '{goMod}'\nexec '{gate}' \"$@\"\n")
  discard <| sh "chmod" #["+x", editor.toString]
  let outEdit := tmp / "outEdit"
  let (cEdit, editParity) ← compareScan bin outEdit
    (flags ws2.toString editor.toString ++ ["--worker-cache", (tmp / "worker-cache").toString]) 2 "its inputs have the digest"
  IO.FS.writeFile goMod goModText
  let pins := ws2 / "Models" / "GoMod" / "Corpus" / "pins.tsv"
  IO.FS.writeFile pins ((← IO.FS.readFile pins) ++ " ")
  let d2 ← digests ws2
  -- The gate lists the plugins. A name that is no identifier stops the run.
  let stray := ws2 / "Plugins" / "9b.lean"
  IO.FS.writeFile stray ""
  let (_, strayParity) ← compareScan bin (tmp / "outStray") (flags ws2.toString gate) 2
    "Plugins/9b.lean"
  return [
    ("extract digest lists every plugin, in order", names.length == plugins && 2 ≤ plugins),
    ("a plugin changed by a byte has another digest, and no other plugin has",
      d0.length == plugins && d1.length == plugins && changed d0 d1 == ["GoMod"]),
    ("a corpus file changed by a byte gives every plugin another digest",
      d2.length == plugins && changed d0 d2 == names),
    ("plugin-byte-changed: a plugin changed during the run aborts with no snapshot",
      cEdit == 2 && !(← exists' (outEdit / "snapshot.jsonl"))),
    ("a plugin changed during the run aborts both scans even with a warm worker cache", editParity),
    ("a stray plugin name aborts both scans", strayParity) ]

/-- One Go file's bytes at seven paths of one repository. Each path keeps its own facts, in its own
role and scope, through the shared duplicate marks and the result cache alike, and the three
excluded ones are listed and give no fact. No edit of the report can turn a test into source. -/
private def roles (root tmp clones : System.FilePath) (repo : String) : IO (List (String × Bool)) := do
  let cli := (root / "run" / ".lake" / "build" / "bin" / "mitos").toString
  let repos := tmp / "roles.tsv"
  IO.FS.writeFile repos ("# name\turl\tcommit\tlicence (SPDX)\n" ++ repo)
  let flags := ["--repos", repos.toString, "--mitos-root", root.toString,
    "--workspace", (root / "examples" / "acme").toString, "--clones", clones.toString,
    "--worker-cache", (tmp / "worker-cache").toString]
  let scan (out : String) := sh cli (["scan", "--out", (tmp / out).toString, "--result-cache",
    (tmp / "roles-results").toString] ++ flags).toArray
  let (cold, log) ← scan "roles-cold"
  let (warm, again) ← scan "roles-warm"
  let saved := tmp / "roles-cold" / "snapshot.jsonl"
  let text ← IO.FS.readFile saved
  let control ← IO.ofExcept (readSnapshot text.toUTF8)
  let v := view control
  let raw (program : String) := jqLines program saved #["-r"]
  let (a, _) ← IO.ofExcept (verifyArgs (tmp / "roles-prepare") flags)
  let p ← IO.ofExcept (← (prepare a).run)
  let supplied (s : Mitos.Snapshot) := (Verify.replay p s).snapshot
  let reference := supplied control
  let mut tests := [
    ("roles: equal bytes at four read paths keep four roles and scopes", cold == 0 &&
      ((v.observations.filter (·.origin == .extractor "GoEnv")).map fun o =>
        (o.path, o.role, o.scope, o.ident.map (·.key))) ==
        [("examples/server.go", .example, .dev, some "HOME"), ("health.pb.go", .generated, .runtime, some "HOME"),
          ("server.go", .source, .runtime, some "HOME"), ("server_test.go", .test, .test, some "HOME")]),
    ("roles: three Go plugins give an observation for each path that they read",
      -- `GoGrpcConn` does not read `health.pb.go`.
      [("GoEnv", 4), ("GoImport", 4), ("GoGrpcConn", 3)].all (fun (x, n) =>
        v.observations.countP (·.origin == .extractor x) == n) && v.observations.length == 11),
    ("roles: the policy's exclusions are listed with their reasons",
      (← raw "[.[] | select(.extractor == \"GoImport\" and .end == \"excluded\") | \"\\(.path) \\(.why)\"] | join(\",\")") ==
        "_draft/server.go ignored,pkg/testdata/server.go testdata,vendor/server.go vendored\n"),
    ("roles: an exclusion is neither a gap nor a file given to a worker",
      -- `GoGrpcStub` reads `health.pb.go` too, and the client, connection and server plugins the other three.
      v.excluded.length == 15 && v.skipped.isEmpty && (summary v).startsWith "18 files, 0 failed, 0 skipped, 15 excluded"),
    ("roles: one worker call serves the four paths, and a warm cache changes nothing",
      log.contains "GoEnv: 3 duplicate inputs shared" && again.contains "GoEnv: 4 reused, 0 fresh" &&
        warm == 0 && (← IO.FS.readFile (tmp / "roles-warm" / "snapshot.jsonl")) == text),
    ("roles: verify rebuilds the same roles and scopes", Verify.accepts control reference)]
  let onTest (f : String) := "map(if .path == \"server_test.go\" then " ++ f ++ " else . end)"
  for (name, program) in [
      ("a test file with the source role", onTest ".role = \"source\""),
      ("the test and the source file with their roles changed over",
        "map(if .path == \"server_test.go\" then .role = \"source\" elif .path == \"server.go\" then .role = \"test\" else . end)"),
      ("the observations of an excluded path",
        "(map(select(.path == \"server.go\"))[0]) as $s | map(if .path == \"vendor/server.go\" and " ++
          ".extractor == $s.extractor then {kind, extractor, repo, path} + ($s | {role, blob, end, found}) else . end) | fix"),
      ("hidden exclusions", "map(select(.end != \"excluded\")) | fix"),
      ("another reason for an exclusion", "map(if .end == \"excluded\" then .why = \"vendored\" else . end)"),
      ("an exclusion moved to the gaps",
        "map(if .path == \"vendor/server.go\" then .end = \"skipped\" | .why = \"link\" else . end)")] do
    let s ← IO.ofExcept (readSnapshot (← jqLines s!"{program} | .[]" saved).toUTF8)
    tests := tests ++ [(s!"roles: both verify modes reject {name}",
      s != control && !Verify.accepts s (supplied s) && !Verify.accepts s reference)]
  return tests

/-- `import fmt "fmt"`: the alias and the package hold one text at two spans. The site is the package's. No
snapshot says so, and `run/check-evidence.sh` refuses a report that puts it on the alias. -/
private def aliased (root tmp clones : System.FilePath) (repo : String) : IO (List (String × Bool)) := do
  let repos := tmp / "alias.tsv"
  IO.FS.writeFile repos ("# name\turl\tcommit\tlicence (SPDX)\n" ++ repo)
  let flags := ["--repos", repos.toString, "--mitos-root", root.toString,
    "--workspace", (root / "examples" / "acme").toString, "--clones", clones.toString,
    "--worker-cache", (tmp / "worker-cache").toString]
  let out := tmp / "alias-out"
  let (code, _) ← sh (root / "run" / ".lake" / "build" / "bin" / "mitos").toString
    (["scan", "--out", out.toString] ++ flags).toArray
  let v := view (← IO.ofExcept (readSnapshot (← IO.FS.readBinFile (out / "snapshot.jsonl"))))
  let imports := v.observations.filter (·.obs.type == "go.import")
  let evidence (v : View) (name : String) : IO (UInt32 × String) := do
    let file := tmp / name
    IO.FS.writeFile file (Lean.toJson (Report.of v [])).compress
    sh (root / "run" / "check-evidence.sh").toString
      #[repos.toString, clones.toString, (out / "snapshot.jsonl").toString, file.toString]
  let (kept, keptOut) ← evidence v "alias-report.json"
  let onAlias := v.observations.map fun p =>
    if p.obs.type == "go.import" then { p with site := (p.obs.fields.head?.map (·.span)).getD p.site } else p
  let (refused, why) ← evidence { v with observations := onAlias } "alias-tampered.json"
  return [
    ("alias: an import whose alias is its package's text has its site on the package",
      code == 0 && kept == 0 && keptOut.contains " 0 mismatches" &&
        imports.map (fun p => (p.obs.fields.map (fun f => (f.name, f.text)), p.obs.fields.map (·.span == p.site))) ==
          [([("alias", "fmt"), ("package", "fmt")], [false, true])]),
    ("tampered-site: a site on the alias, whose text is the package's, gives exit 1",
      refused == 1 && why.contains "a type, a shape, a site or a key" && why.contains " 1 mismatches") ]

def checks : IO (List (String × Bool)) := do
  let root ← findRoot (← IO.currentDir)
  let shared ← contracts root
  let (build, log) ← sh "lake" #["--dir", (root / "run").toString, "build", "mitos", "mitos-run"]
  unless build == 0 do throw (IO.userError log)
  let bin := root / "run" / ".lake" / "build" / "bin"
  let help ← IO.Process.output { cmd := (bin / "mitos").toString, args := #[] }
  let tmp ← IO.FS.createTempDir
  let (code, listing) ← sh (root / "run" / "RunTest" / "mkfixtures.sh").toString #[tmp.toString]
  if code != 0 then throw (IO.userError s!"mkfixtures.sh: {listing}")
  let commits := listing.splitOn "\n" |>.filterMap fun l =>
    match l.splitOn " " with
    | [n, c] => some (n, c)
    | _ => none
  let commit (n : String) : String := (commits.lookup n).getD ""
  let repoLine (n : String) : String := s!"{n}\tfile://{tmp}/{n}\t{commit n}\tMIT\n"
  let head := "# name\turl\tcommit\tlicence (SPDX)\n"
  let reposFile := tmp / "repos.tsv"
  IO.FS.writeFile reposFile (head ++ repoLine "web" ++ repoLine "sdk")
  let ws := (root / "examples" / "acme").toString
  -- one cached worker for each plugin: a pilot that adds a plugin moves the count, not the test
  let plugins := ((← (root / "examples" / "acme" / "Plugins").readDir).filter
    fun e => e.fileName.endsWith ".lean").size
  let gate := (root / ".lake" / "build" / "bin" / "mitos-gate").toString
  let clones := tmp / "clones"
  let scanFlags (w g : String) (repos : System.FilePath) : List String :=
    ["--repos", repos.toString, "--workspace", w, "--mitos-root", root.toString, "--gate", g]
  let flags (w g : String) (repos : System.FilePath) : List String :=
    scanFlags w g repos ++ ["--clones", clones.toString]
  let baseWith (w g : String) (repos out : System.FilePath) :=
    ["scan", "--out", out.toString] ++ flags w g repos
  let base := baseWith ws gate
  let out1 := tmp / "out1"
  let out2 := tmp / "out2"
  let wc := tmp / "worker-cache"
  -- Two runs that each build every worker, side by side with clones of their own. The second keeps
  -- its workers in a cache that outlives it, and must write the same bytes.
  let first := do
    return (← sh (bin / "mitos-run").toString
      (#["graph", "--out", out1.toString] ++ (flags ws gate reposFile).toArray)).1
  let second := productMain (["scan", "--out", out2.toString] ++ scanFlags ws gate reposFile ++
    ["--clones", (tmp / "clones-second").toString, "--worker-cache", wc.toString, "--jobs", "1"])
  let [c1, c2] ← together [first, second] | throw (IO.userError "two runs gave no two results")
  let saved := out1 / "snapshot.jsonl"
  let text1 ← IO.FS.readFile saved
  let v ← IO.ofExcept (readSnapshot text1.toUTF8)
  let evidence (args : List System.FilePath) := sh (root / "run" / "check-evidence.sh").toString
    ([reposFile, clones] ++ args |>.map (·.toString)).toArray
  let reportDir := tmp / "report"
  IO.FS.createDirAll reportDir
  let report := reportDir / "report.json"
  IO.FS.writeFile report (Lean.toJson (Report.of (view v) [])).compress
  IO.FS.writeFile (reportDir / "report.md") (renderMd (Report.of (view v) []))
  let (ec, evid) ← evidence [saved]
  let (er, evidReport) ← evidence [saved, report]
  -- Changed copies of the snapshot and of its report, read back by check-evidence.sh. They reuse the first
  -- run's worker output, so no case builds a worker. Each copy changes one thing.
  let tampered (name : String) (snapshotProg : String) (reportProg : Option String) :
      IO (UInt32 × String) := do
    let dir := tmp / s!"tampered-{name}"
    IO.FS.createDirAll dir
    IO.FS.writeFile (dir / "snapshot.jsonl") (← jqLines (snapshotProg ++ " | .[]") saved)
    let some prog := reportProg | evidence [dir / "snapshot.jsonl"]
    let o ← IO.Process.output { cmd := "jq", args := #[prog, report.toString] }
    unless o.exitCode == 0 do throw (IO.userError s!"jq {prog}: {o.stderr}")
    IO.FS.writeFile (dir / "report.json") o.stdout
    evidence [dir / "snapshot.jsonl", dir / "report.json"]
  let has (out s : String) : Bool := out.contains s
  -- The requirement of the one edge, in the snapshot and in the report.
  let onReq (f : String) :=
    "map(if .extractor == \"GoMod\" and .repo == \"web\" then .found[1] |= (" ++ f ++ ") else . end)"
  let changed (path : String) := path ++ " |= .[0:-1] + (if .[-1:] == \"x\" then \"y\" else \"x\" end)"
  let onType (type f : String) :=
    ".observations |= map(if .obs.type == \"" ++ type ++ "\" then " ++ f ++ " else . end)"
  let refused : List (String × String × Option String × String × Bool) := [
    -- a name, the change of the snapshot, the change of the report, the reason, and whether it is the only one
    ("another repository's commit", ".[0].repos[0].commit = .[0].repos[1].commit", none, "pins other repositories", true),
    ("another blob", onReq "." ++ " | map(if .blob then .blob = \"0123456789012345678901234567890123456789\" else . end)",
      none, "a blob that its path does not have", true),
    ("a text changed by a byte", onReq (changed ".fields[0].text"), none, "is not the bytes of its span", true),
    ("a version that no key holds, changed by a byte", onReq (changed ".fields[1].text"), none,
      "is not the bytes of its span", true),
    ("a span moved by a byte", onReq ".fields[0].start += 1", none, "is not the bytes of its span", true),
    ("a wrong count", ".[0].entries += 1", none, "the counts of the snapshot or the ids", true),
    ("an id twice", onReq ".id = 0", none, "the counts of the snapshot or the ids", true),
    ("a snapshot of version 4", ".[0].version = 4", none, "is not a snapshot of version 5", false),
    ("a report that lacks an observation", ".", some ".edges = [] | .observations |= .[1:]",
      "observations of the report are not those of the snapshot", false),
    ("a report with another commit for an observation", ".", some ".observations[0].rev |= (.[1:] + \"0\")",
      "observations of the report are not those of the snapshot", true),
    ("a report with another commit for a repository", ".", some ".repos[0].commit = .repos[1].commit",
      "repositories of the report are not those of the snapshot", true),
    ("a report that hides unreadable paths", ".", some ".notUtf8Paths = 0",
      "repositories of the report are not those of the snapshot", false),
    ("a report with another end of a file", ".", some ".files[0].ends = {failed: {status: \"timeout\"}}",
      "files of the report are not those of the snapshot", true),
    ("a file that was read and has no blob", onReq "." ++ " | map(if .found then del(.blob) else . end)", none,
      "lacks a part", false),
    ("a report that lacks a file", ".", some ".files |= .[1:]", "files of the report are not those of the snapshot", false),
    ("a report with another type for a plugin", ".", some ".plugins[0].types[0].scope = \"test\"",
      "types of the report are not those of the snapshot", true),
    ("a type that the plugin's types do not list",
      "map(if .extractor == \"ToyRequire\" and .found then .found |= map(.type = \"go.module\") else . end)",
      some (onType "toy.requirement" ".obs.type = \"go.module\""), "a type, a shape, a site or a key", true),
    ("a key unlike its fields", ".", some (onType "toy.requirement" (changed ".ident.key")),
      "a type, a shape, a site or a key", true),
    ("a site moved to a field that the type does not name", ".",
      some (".edges = [] | " ++ onType "go.requirement" ".site = .obs.fields[1].span"),
      "a type, a shape, a site or a key", false),
    -- A part that names no field once joined as the empty text, which leaves the key as it was.
    ("a key part that names a missing field",
      ".[0].extractors |= map(if .name == \"ToyRequire\" then " ++
        ".types[0].shapes[0].key.parts += [{kind: \"field\", name: \"gone\"}] else . end)",
      some (".plugins |= map(if .name == \"ToyRequire\" then " ++
        ".types[0].shapes[0].key.parts += [{field: {name: \"gone\"}}] else . end)"),
      "a type, a shape, a site or a key", true),
    ("an edge that names no observation", ".",
      some ".edges[0].key.support[1] = ([.observations[].id] | max + 1)", "an edge names a rule", true),
    ("an edge whose key is not its first observation's", ".", some ".edges[0].ident.kind = \"env\"",
      "an edge names a rule", true),
    ("a rule whose steps do not take the chain", ".", some ".edges[0].key.rule = \"go.import-root\"",
      "an edge names a rule", true),
    ("a chain cut short", ".", some ".edges[0].key.support |= .[:1]", "an edge names a rule", true),
    ("another end of an edge", ".", some ".edges[0].providingRepo = \"web\"", "an edge names a rule", true),
    ("a second observation with an id", ".", some ".edges = [] | .observations += [.observations[0]]",
      "two observations have the same id", false)]
  let evidenceTests ← refused.mapM fun (name, change, reportChange, why, alone) => do
    let (code, out) ← tampered (name.map fun c => if c.isAlphanum then c else '-') change reportChange
    return (s!"check-evidence.sh gives exit 1 for {name}",
      code == 1 && has out why && (!alone || has out " 1 mismatches"))
  let (tCopy, oCopy) ← tampered "copy" "fix" (some ".")
  -- The designated files of the evaluation, and the pairs that they must give.
  let pinsOf (blob : String) := do
    let pins ← readFetchedPins ("# repository\turl\tcommit\tpath\tblob\tlicence (SPDX)\n" ++
      s!"web\tfile://{tmp}/web\t{commit "web"}\tgo.mod\t{blob}\tMIT\n" ++
      s!"sdk\tfile://{tmp}/sdk\t{commit "sdk"}\tgo.mod\t{(blobOf v "sdk").getD ""}\tMIT\n")
    let rows := v.repos.map fun r => (⟨r.name, r.url, r.commit, r.licence⟩ : MitosRun.Repo)
    return (← pinJoin rows (pins.map (·.1))).zip (pins.map (·.2))
  let designated := Report.of (view v) (← IO.ofExcept (pinsOf ((blobOf v "web").getD "")))
  let differing := Report.of (view v) (← IO.ofExcept (pinsOf (String.ofList (List.replicate 40 '0'))))
  let text2 ← IO.FS.readFile (out2 / "snapshot.jsonl")
  let entries ← countEntries wc
  let stamp ← stampOf wc
  -- once more with that cache full, which builds no worker: the same bytes
  let out3 := tmp / "out3"
  let c3 ← productMain (base reposFile out3 ++ ["--worker-cache", wc.toString, "--jobs", "4"])
  let text3 ← IO.FS.readFile (out3 / "snapshot.jsonl")
  let stamp3 ← stampOf wc
  let entries3 ← countEntries wc
  -- --out exists
  let cExists ← productMain (base reposFile out1)
  -- a bad repos row
  let badRepos := tmp / "bad.tsv"
  IO.FS.writeFile badRepos (head ++ "web\tnot a url\t" ++ commit "web" ++ "\tMIT\n")
  let outBad := tmp / "outBad"
  let (cBad, badParity) ← compareScan bin outBad (flags ws gate badRepos) 2 "not an https:// or file:// URL"
  let (_, cacheParity) ← compareScan bin (tmp / "custom") (flags ws gate reposFile ++
    ["--result-cache", (tmp / "cache").toString]) 2 "--result-cache requires the built-in gate path"
  let invalid := tmp / "malformed.json"
  IO.FS.writeFile invalid "{"
  let badView ← compareView bin invalid 2
  -- a path listed twice in a tree
  let dupRepos := tmp / "dup.tsv"
  IO.FS.writeFile dupRepos (head ++ repoLine "dup")
  let outDup := tmp / "outDup"
  let cDup ← productMain (base dupRepos outDup)
  -- the worker is killed
  let killer := tmp / "killer.sh"
  IO.FS.writeFile killer
    s!"#!/bin/sh\ncase \"$2\" in digest) exec '{gate}' \"$@\" ;; esac\nkill -9 $$\n"
  discard <| sh "chmod" #["+x", killer.toString]
  let outKill := tmp / "outKill"
  let cKill ← productMain (baseWith ws killer.toString reposFile outKill)
  let hex := String.ofList (List.replicate 64 'a')
  let digestError (out : String) := (parseDigests out).toOption.isNone
  -- The groups share only what no run changes: the first run's report, the full worker cache and the
  -- commits of the fixture. Each has its own clones, because a scan may fetch into them.
  let own (name : String) : IO System.FilePath := do
    let dir := tmp / s!"clones-{name}"
    let (code, err) ← sh "cp" #["-r", clones.toString, dir.toString]
    unless code == 0 do throw (IO.userError err)
    return dir
  let edited := do
    let dir ← own "edited"
    editedPlugins root tmp bin ws gate plugins fun w g =>
      scanFlags w g reposFile ++ ["--clones", dir.toString]
  let verified := do verification root tmp (← own "verified")
  let scans := do replay root tmp (← own "replay") (repoLine "web") head text1
  let faulty := do faults root tmp (← own "faults") (repoLine "web") head
  let classed := do roles root tmp (← own "roles") (repoLine "roles")
  let aliasing := do aliased root tmp (← own "aliased") (repoLine "alias")
  let groups ← together [edited, scans, faulty, verified, classed, aliasing]
  let queries ← offlineQueries bin out1 (tmp / "missing")
  let tests : List (String × Bool) :=
    [ ("without a command, mitos says how to get its help", help.exitCode == 2 && help.stdout.isEmpty &&
        help.stderr.contains "mitos --help"),
      ("the fixture pins have the reviewed bytes",
        commit "web" == "40828f5b815dbe8e19e27c121c7ee1393e0d4d83" &&
        commit "sdk" == "5428f3ae9c5843c736d200a967f0666b451c3534"),
      ("plugin identifiers reject an empty name or NUL", !validIdent "" && !validIdent "a\x00b"),
      ("digest lines keep inner digits and underscores",
        (parseDigests s!"{hex}\tZ\n{hex}\ta9_B\n").toOption == some [("Z", hex), ("a9_B", hex)]),
      ("digest lines refuse a bad name", ["_A", "9b", "é", "xβ", ""].all fun p =>
        digestError s!"{hex}\t{p}\n"),
      ("digest lines refuse a bad digest, a repeat, disorder and a cut line",
        digestError s!"{hex}a\tZ\n" && digestError s!"{hex.replace "a" "A"}\tZ\n" &&
        digestError s!"{hex}\tZ\n{hex}\tZ\n" && digestError s!"{hex}\tb\n{hex}\ta\n" &&
        digestError s!"{hex}\tZ" && digestError s!"{hex} Z\n" && digestError ""),
      ("fixture-graph: the run is clean, exit 0", c1 == 0),
      ("fixture-graph: the snapshot has the edge web to sdk and more than one observation",
        ((view v).edges.map fun e => (e.requiringRepo, e.providingRepo)) == [("web", "sdk")] && v.entries.length ≥ 2),
      ("fixture-graph: report.md names the counts", 2 ≤ plugins &&
        (renderMd (Report.of (view v) [])).startsWith s!"# mitos scan\n\nrepositories: 2\nplugins: {plugins}\n"),
      ("fixture-evidence: check-evidence.sh finds no mismatch, with and without the report",
        ec == 0 && has evid " 0 mismatches" && er == 0 && has evidReport " 0 mismatches"),
      ("fixture-evidence: an unchanged copy passes too", tCopy == 0 && has oCopy " 0 mismatches"),
      ("pin-matches: designated files with their blobs and the expected pairs pass",
        designated.pinned.map (·.same) == [true, true] && designated.pinnedPairs == [("web", "sdk")] &&
          designated.passes (some [("web", "sdk")])),
      ("expect-differs: other pairs than the expected ones do not pass",
        designated.passes none && !designated.passes (some [("sdk", "web")]) && !designated.passes (some [])),
      ("pin-differs: a designated file with another blob does not pass",
        differing.pinned.map (·.same) == [false, true] && !differing.passes none),
      ("rerun-same-bytes: a second run writes the same snapshot", c2 == 0 && text1 != "" && text1 == text2),
      ("worker-cache: --worker-cache keeps one worker per plugin, and the default cache goes with work/",
        2 ≤ plugins && entries == plugins && !(← exists' (out1 / "work"))),
      ("worker-cache-warm: a run with the cache full writes the same snapshot and adds no entry",
        c3 == 0 && text3 == text1 && entries3 == plugins && stamp.isSome && stamp3 == stamp),
      ("out-exists: an existing --out aborts, exit 2", cExists == 2),
      ("bad-repos-row: a row with no URL aborts with no snapshot", cBad == 2 && !(← exists' (outBad / "snapshot.jsonl"))),
      ("dup-path-tree: a tree with a path twice aborts with no snapshot", cDup == 2 && !(← exists' (outDup / "snapshot.jsonl"))),
      ("worker-killed: a worker that dies aborts with no snapshot", cKill == 2 && !(← exists' (outKill / "snapshot.jsonl"))),
      ("the two CLIs agree on bad repositories and malformed snapshots", badParity && badView),
      ("neither CLI allows a result cache with a custom gate", cacheParity) ]
  try IO.FS.removeDirAll tmp catch _ => pure ()
  return shared ++ tests ++ evidenceTests ++ groups.flatten ++ queries

end RunTest.Suite.Graph
