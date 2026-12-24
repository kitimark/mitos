module

public import MitosRun
public import Lean.Data.Json

/-!
`mitos scan` and the compatibility CLI end to end on fixture git repositories (`RunTest/mkfixtures.sh`): the real
worker pipeline runs through the Lean driver and the built CLI, with private caches. The `tampered-` cases edit a copy of the
first run's graph.json (a wrong commit, a changed key, a displaced byte span, an edge chain that
names no observation) and expect `run/check-evidence.sh` to refuse it; an untampered copy is the control.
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

/-- The entries of a worker cache, less any `.new-` directory a store left; 0 when it is missing. -/
def countEntries (d : System.FilePath) : IO Nat := do
  try return ((← d.readDir).filter fun e => !e.fileName.startsWith ".").size catch _ => return 0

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

/-- Both viewers run outside the checkout with no home, credentials or tool search path. -/
private def compareView (bin file : System.FilePath) (expected : UInt32) : IO Bool := do
  IO.FS.withTempDir fun empty => do
    let view (name : String) := IO.Process.output {
      cmd := "env", cwd := some empty,
      args := #["-i", "PATH=/nonexistent", (bin / name).toString, "providers", file.toString] }
    let old ← view "mitos-run"
    let new ← view "mitos"
    return old.exitCode == expected && new.exitCode == expected &&
      new.stdout == old.stdout && new.stderr == old.stderr &&
      (if expected == 0 then new.stdout.contains "Full scan" else !new.stderr.isEmpty)

/-- The product queries read a real report with the checkout, Git, Lean and
credentials absent from the working directory and environment. -/
private def offlineQueries (bin pin missing bad : System.FilePath) :
    IO (List (String × Bool)) :=
  IO.FS.withTempDir fun empty => do
    let run (args : Array String) := IO.Process.output {
      cmd := "env", cwd := some empty,
      args := #["-i", "PATH=/nonexistent", (bin / "mitos").toString] ++ args }
    let view (args : Array String) (dir : System.FilePath) :=
      run (args ++ #["--report", (dir / "graph.json").toString])
    let byKey := #["consumers", "example.com/sdk"]
    let pair := #["explain", "web", "sdk"]
    let first ← view byKey pin
    let again ← view byKey pin
    let why ← view pair pin
    let alone ← view byKey missing
    let diff ← view pair bad
    let absent ← view pair empty
    let unsafePath ← run (byKey ++ #["--report", "bad\n\x1b[31m.json"])
    IO.FS.writeFile (empty / "graph.json") "{"
    let malformed ← view byKey empty
    let usage ← run (pair ++ #["--report", "x", "--report", "y"])
    let evidence (r : IO.Process.Output) := r.exitCode == 0 && r.stderr.isEmpty &&
      r.stdout.contains "web -> sdk | direct" &&
      r.stdout.contains "Go module declaration [go-module] example.com/sdk" &&
      r.stdout.contains "web@40828f5b815dbe8e19e27c121c7ee1393e0d4d83:go.mod bytes 41+15" &&
      r.stdout.contains "sdk@5428f3ae9c5843c736d200a967f0666b451c3534:go.mod bytes 7+15" &&
      r.stdout.contains "Deployment and deployed versions are unknown"
    return [
      ("offline consumers lists the declaration once and repeats byte for byte",
        evidence first && evidence again && first.stdout.contains "Consumers (1): web" &&
          first.stdout == again.stdout),
      ("offline explain includes scope, both locations and gaps", evidence why &&
        why.stdout.contains "2 designated files" && why.stdout.contains "Incomplete coverage"),
      ("missing provider leaves the actual unresolved reference", alone.exitCode == 0 &&
        alone.stdout.contains "No provider recorded" && alone.stdout.contains "Unresolved for this key" &&
        alone.stdout.contains "go.mod bytes 41+15" && !alone.stdout.contains "web -> sdk"),
      ("offline explain names a differing pin count", diff.exitCode == 0 &&
        diff.stdout.contains "differing pins 1" && diff.stdout.contains "Incomplete coverage"),
      ("a missing report exits 1", absent.exitCode == 1 && absent.stdout.isEmpty && !absent.stderr.isEmpty),
      ("unreadable paths cannot inject a new line or control sequence", unsafePath.exitCode == 1 &&
        unsafePath.stdout.isEmpty && unsafePath.stderr.startsWith "cannot read report bad??[31m.json" &&
        !unsafePath.stderr.contains "\x1b" && (unsafePath.stderr.splitOn "\n").length == 2),
      ("malformed JSON exits 2", malformed.exitCode == 2 && malformed.stdout.isEmpty && !malformed.stderr.isEmpty),
      ("a repeated --report exits 2", usage.exitCode == 2 && usage.stderr.startsWith "usage: mitos scan") ]

/-- Keep every diagnostic and phase in order, ignoring only elapsed time. -/
private def stableLines (err : String) : List String :=
  (err.splitOn "\n").map fun line =>
    if line.startsWith "mitos-run: phase " && line.endsWith " ms" then
      String.intercalate ": " (line.splitOn ": ").dropLast
    else line

/-- Compare both executables on the same inputs. Exit 1 publishes both reports.
Exit 2 must leave neither report nor an unfinished JSON file. -/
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
  for name in ["graph.json", "graph.md", "graph.json.tmp"] do
    if expected == 2 || name == "graph.json.tmp" then
      if (← (out / name).pathExists) || (← (other / name).pathExists) then same := false
    else
      unless (← IO.FS.readBinFile (out / name)) == (← IO.FS.readBinFile (other / name)) do same := false
  -- An absent report exits 1 in the original viewer. Malformed report bytes exit 2.
  let view ← compareView bin (out / "graph.json") (if expected == 2 then 1 else 0)
  return (new.exitCode, same && view)

/-- Exercise the installed entry point with its built-in gate, including reuse across
two commits at the same URL. All caches, clones and fault injection stay in tmp. -/
private def replay (root tmp clones : System.FilePath) (webRow header json md : String) :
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
    return (← IO.FS.readFile (d / "graph.json")) == json && (← IO.FS.readFile (d / "graph.md")) == md
  let providers (d : System.FilePath) := sh cli #["providers", (d / "graph.json").toString]
  let repos := tmp / "repos.tsv"
  let cold := tmp / "cold"
  let warm := tmp / "warm"
  let (c1, l1) ← cached repos cold "1"
  let (c4, l4) ← cached repos warm "4"
  let (view, lines) ← providers warm
  let viewed ← compareView bin (warm / "graph.json") 0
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
  let (empty, _) ← sh "jq" #["-e",
    "[.files[] | select(.plugin == \"GoEnv\" and .repo == \"sdk\" and .path == \"empty.go\") | .ends] == [{read:{readings:0}}]",
    (changed / "graph.json").toString]
  let (fact, _) ← sh "jq" #["-e",
    ".edges == [] and any(.observations[]; .repo == \"sdk\" and .obs.type == \"go.module\" and .ident.key == \"example.com/tools\" and .site.len == 17)",
    (changed / "graph.json").toString]
  let (evidence, _) ← sh (run / "check-evidence.sh").toString
    #[next.toString, clones.toString, (changed / "graph.json").toString]
  let missing := tmp / "missing"
  let alone := tmp / "alone.tsv"
  IO.FS.writeFile alone (header ++ webRow)
  let (cm, lm) ← cached alone missing "1"
  let (vm, unresolved) ← providers missing
  let gap ← compareView bin (missing / "graph.json") 0
  return [
    ("cold private results at one job match both ordered reports",
      c1 == 0 && l1.contains "GoMod: 0 reused, 2 fresh" && (← same cold)),
    ("warm private results at four jobs match both ordered reports",
      c4 == 0 && l4.contains "GoMod: 2 reused, 0 fresh" && l4.contains "staged 0 blobs" && (← same warm)),
    ("both offline viewers preserve gaps and evidence", viewed && gap && lines.contains "Incomplete coverage"),
    ("a damaged private snapshot forces fresh extraction and both reports still agree",
      cr == 0 && lr.contains "ignoring GoMod snapshot" && lr.contains "GoMod: 0 reused, 2 fresh" &&
      (← same repaired)),
    ("providers shows the two sides of the pinned edge", view == 0 &&
      lines.contains "web -> sdk  example.com/sdk" && lines.contains "bytes 41+15" && lines.contains "bytes 7+15"),
    ("changed bytes replace the provider and replay against Git",
      cc == 0 && lc.contains "GoMod: 1 reused, 1 fresh" && fact == 0 && evidence == 0),
    ("a fresh Go file without environment lookups has one successful empty GoEnv row",
      cc == 0 && lc.contains "GoEnv: 0 reused, 1 fresh" && empty == 0),
    ("a missing provider leaves a successful graph and an unresolved requirement",
      cm == 0 && lm.contains "GoMod: 1 reused, 0 fresh" && vm == 0 &&
      unresolved.contains "Unresolved example.com/sdk at web@" && !unresolved.contains "web -> sdk") ]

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
  -- A worker whose every line is well formed, but whose toy marks name another model's type. The
  -- control passes the same lines through unchanged.
  let relabel := tmp / "relabel.sh"
  IO.FS.writeFile relabel r#"#!/bin/sh
if [ "$2" != run ]; then exec "$GATE" "$@"; fi
out=$("$GATE" "$@"); code=$?
[ -z "$out" ] || printf '%s\n' "$out" | sed "s/\"type\":\"toy.requirement\"/\"type\":\"$TYPE\"/g"
exit $code
"#
  discard <| sh "chmod" #["+x", relabel.toString]
  let relabeled (type : String) (out : System.FilePath) := IO.Process.output {
    cmd := cli, args := args repos out ++ #["--gate", relabel.toString],
    env := #[("GATE", some (root / ".lake" / "build" / "bin" / "mitos-gate").toString),
      ("TYPE", some type)] }
  let kept ← relabeled "toy.requirement" (tmp / "kept")
  let mismatch ← relabeled "go.env-read" (tmp / "mismatch")
  let (refusal, _) ← sh "jq" #["-e",
    "([.files[] | select(.plugin == \"ToyRequire\") | .ends.refused.p.undeclared] | length > 0 and all(. == {type: \"go.env-read\", fields: [\"name\"]})) and all(.observations[]; .origin.extractor.name != \"ToyRequire\") and .edges != []",
    (tmp / "mismatch" / "graph.json").toString]
  return [
    ("a worker's undeclared type is refused, and the same lines unchanged are admitted",
      kept.exitCode == 0 && mismatch.exitCode == 1 && refusal == 0),
    ("a failed extraction exits 2 and leaves neither report",
      r.exitCode == 2 && r.stderr.contains "extract run: exited 137" &&
      !(← exists' (lost / "graph.json")) && !(← exists' (lost / "graph.md"))) ]

/-- What a person reviewed in each model, written again here. A model that joins acme or
changes its declaration changes this table too. -/
private def reviewed : List (String × List Mitos.ObsType) :=
  let type (name : String) (scope : Mitos.Scope) (site kind : String) (shapes : List (List String)) :
      Mitos.ObsType :=
    { name, scope, site, shapes := shapes.map fun fields => { fields, key := some ⟨kind, [.field site]⟩ } }
  [("GhaUses", [type "gha.uses" .build "value" "gha-uses" [["value"]]]),
   ("GoEnv", [type "go.env-read" .runtime "key" "env" [["key"]]]),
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
   ("ToyRequire", [type "toy.requirement" .runtime "name" "toy" [["name"]]])]

/-- For each plugin, with the declaration its built worker printed: a mark of each declared type and
shape is admitted and its report verifies, in every role; a well-formed mark of another type or field
list is refused. A report forged by a writer with other types, whose every other part is consistent,
is refused too, unless its observation is the very one that the declared types give: in a test,
example or fixture file the role sets the scope, so another declared scope does not show. -/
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
  ("the rules read these types, and each other declared type with a key but a toy requirement and a Lean import is asked about",
    ruleRows == [⟨"go.require", [], [["go.requirement"], ["go.module"]]⟩,
      ⟨"go.import-root", [], [["go.import"], ["go.module"]]⟩] &&
    (all.filter fun t => t.shapes.any (·.key.isSome)).map (fun t => (t.name, spoken t)) ==
      [("gha.uses", (false, true)), ("go.env-read", (false, true)), ("go.import", (true, true)),
        ("go.module", (true, false)), ("go.requirement", (true, true)), ("lean.import", (false, false)),
        ("toy.requirement", (false, false))]) ::
  base.plugins.flatMap fun plugin =>
  [Mitos.Role.source, .test, .example, .generated, .vendored, .fixture].flatMap fun role =>
    -- Each field of a mark takes one byte, so the text is as long as the longest field list tried.
    let src : Source := ⟨⟨"r", "url", "rev", "MIT"⟩, "file", "abcde", "0", role⟩
    let gathered (judged : List ResultCache.Row) : Gathered :=
      { repos := [src.repo], plugins := [plugin], judged, skipped := [], excluded := [],
        notUtf8Paths := 0, pins := [], expected := none, pinned := [] }
    let mark (t : Mitos.ObsType) (fields : List String) : Mitos.Run.Mark :=
      ⟨t.name, fields.zipIdx.map fun (n, i) => (n, ⟨i, 1⟩)⟩
    let judge (t : Mitos.ObsType) (fields : List String) :=
      judgeOne plugin src ⟨src.work, "ok", [mark t fields]⟩
    -- A report whose writer read the mark by the type `t` alone, and lists the plugin's own types.
    let forge (t : Mitos.ObsType) (fields : List String) : GraphJson :=
      let writer := { gathered [(⟨plugin.name, src.repo.name, src.path, .read 1⟩,
        some (src, [mark t fields]))] with plugins := [{ plugin with types := [t] }] }
      { GraphJson.ofReport (assemble writer) with plugins := [plugin] }
    let verifies (g : GraphJson) := Verify.accepts g
      (assemble (gathered (Verify.rows [(plugin, src)] g.files g.observations [])))
    -- Both ways to refuse a forged report: the check of its declarations and the replay.
    let agrees (g : GraphJson) (want : Bool) := g.observations.length == 1 &&
      g.observations.all (Verify.supported [plugin] · == want) && verifies g == want
    let shapes (ts : List Mitos.ObsType) := ts.flatMap fun t => t.shapes.map fun sh => (t, sh.fields)
    let own := shapes plugin.types
    let unregistered : Mitos.ObsType := ⟨"unregistered", .runtime, "x", [⟨["x"], none⟩], false⟩
    let foreign := (shapes (unregistered :: all)).filter fun x => !plugin.types.any (·.name == x.1.name)
    -- A declared type with a field more, or with its fields in the other order.
    let reshaped := own.flatMap fun (t, fields) =>
      ([fields ++ ["other"], fields.reverse].filter (!(t.shapes.map (·.fields)).contains ·)).map fun ns =>
        ({ t with shapes := [{ fields := ns }] }, ns)
    -- The declared type and shape, whose key begins with a fixed text.
    let rekeyed (t : Mitos.ObsType) (fields : List String) : Mitos.ObsType :=
      { t with shapes := [{ fields, key := some ⟨"other", [.lit "x/", .field t.site]⟩ }] }
    -- A report that lists one plugin twice, and a runner that called it twice.
    let doubled (t : Mitos.ObsType) (fields : List String) :=
      let two := { gathered [judge t fields] with plugins := [plugin, plugin] }
      Verify.accepts (GraphJson.ofReport (assemble two)) (assemble two)
    [(s!"{plugin.name}: a key that another key rule gives does not verify in role {repr role}",
        own.all fun (t, fields) =>
          let g := forge (rekeyed t fields) fields
          -- The declaration holds, so only the replay by the plugin's own rule refuses the key.
          g.observations.length == 1 && g.observations.all (Verify.supported [plugin]) && !verifies g),
     (s!"{plugin.name}: two called plugins of one name do not verify in role {repr role}",
        own.all fun (t, fields) => !doubled t fields),
     (s!"{plugin.name}: each declared type and shape is admitted and verifies in role {repr role}",
        !own.isEmpty && own.all fun (t, fields) =>
          (judge t fields).1.ends == .read 1 && agrees (forge t fields) true &&
          -- One observation is asked about, provides, or is listed as unused. A gap is none of them.
          (forge t fields).unresolved.length == (if t.shapes.any (·.key.isSome) && (spoken t).2 then 1 else 0) &&
          (forge t fields).unused.length ==
            (if t.gap || t.shapes.any (·.key.isSome) && ((spoken t).1 || (spoken t).2) then 0 else 1)),
     (s!"{plugin.name}: every other type or field list is refused and does not verify in role {repr role}",
        foreign.length ≥ 5 && !reshaped.isEmpty && (foreign ++ reshaped).all fun (t, fields) =>
          (judge t fields).1.ends == .refused (.undeclared t.name fields) && (judge t fields).2.isNone &&
          agrees (forge t fields) false),
     (s!"{plugin.name}: another scope does not verify where the observation differs, and the other gap flag never does, " ++
        s!"in role {repr role}",
        own.all fun (t, fields) =>
          ([Mitos.Scope.runtime, .dev, .test, .build].all fun s =>
            agrees (forge { t with scope := s } fields) (s.within role == t.scope.within role)) &&
          agrees (forge { t with gap := !t.gap, shapes := [{ fields }] } fields) false)]

/-- Compare both verifier verdicts against independent jq edits, including the
external checker's existing tampering cases. One trusted selection suffices for all
edits. A real rescan below checks the reference and the coordinated omission. -/
private def verification (root tmp clones : System.FilePath) (onReq : String → String → String) :
    IO (List (String × Bool)) := do
  let report := tmp / "out1" / "graph.json"
  let cli := root / "run" / ".lake" / "build" / "bin" / "mitos"
  let flags := ["--repos", (tmp / "repos.tsv").toString, "--mitos-root", root.toString,
    "--workspace", (root / "examples" / "acme").toString, "--clones", clones.toString,
    "--worker-cache", (tmp / "worker-cache").toString]
  let verify (file : System.FilePath) (args : List String) :=
    sh cli.toString (["verify", file.toString] ++ flags ++ args).toArray
  let parse (text : String) := IO.ofExcept ((Json.parse text).bind Verify.decode)
  let edit (program : String) : IO String := do
    let (code, out) ← sh "jq" #[program, report.toString]
    unless code == 0 do throw (IO.userError out)
    return out
  let (a, _) ← IO.ofExcept (verifyArgs (tmp / "prepare") flags)
  let p ← IO.ofExcept (← (prepare a).run)
  let inputs := Verify.inputs p
  let supplied (g : GraphJson) :=
    assemble { p.base with judged := Verify.rows inputs g.files g.observations [] }
  let control ← parse (← IO.FS.readFile report)
  let reference := supplied control
  let rejects (g : GraphJson) :=
    !Verify.accepts g (supplied g) && !Verify.accepts g reference
  let mut tests := [("verify rebuilds the complete fixture from the supplied claims",
    Verify.accepts control reference && control.edges.length == 1)]
  for name in ["wrong-commit", "changed-key", "displaced-span", "bad-chain", "changed-version",
      "other-type", "other-key", "other-ident", "moved-site", "missing-part",
      "other-rule", "short-chain", "other-end"] do
    let g ← parse (← IO.FS.readFile (tmp / s!"tampered-{name}" / "graph.json"))
    tests := (s!"both modes reject {name}", rejects g) :: tests
  for (name, program) in [
      ("missing edge", ".edges = []"),
      ("relabeled endpoint", ".edges[0].providingRepo = \"web\""),
      ("incorrect pin", ".repos[0].commit = .repos[1].commit"),
      ("untrusted repository URL", ".repos[0].url = \"file:///missing\""),
      ("incorrect digest", ".plugins[0].digest = .plugins[1].digest"),
      ("unknown kind", onReq ".ident.kind = \"env\"" ".ident.kind = \"env\""),
      ("wrong scope", onReq ".scope = \"build\"" ".scope = \"build\""),
      ("another rule", ".edges[0].key.rule = \"go.import-root\""),
      ("another status", ".edges[0].status |= if . == \"inferred\" then \"confirmed\" else \"inferred\" end"),
      ("a longer chain", ".edges[0].key.support += [.edges[0].key.support[1]]"),
      ("a repository between", ".edges[0].through = [\"web\"]"),
      ("renamed field", onReq ".obs.fields[1].name = \"alias\"" "."),
      ("dropped field", onReq ".obs.fields |= .[:1]" "."),
      ("reordered fields", onReq ".obs.fields |= reverse" "."),
      ("moved site", onReq ".site = .obs.fields[1].span" "."),
      ("claimed gap", onReq ".gap = true" "."),
      ("dropped key", onReq ".ident = null" "."),
      ("other rules", ".rules[0].steps[1] = [\"go.import\"]"),
      ("other declared types", ".plugins[0].types = .plugins[1].types"),
      ("hidden declared type", ".plugins |= map(if .name == \"GoMod\" then .types |= .[1:] else . end)"),
      -- Keep all relationships unchanged. Only the model's declaration can reject this edit.
      ("a relabeled toy requirement", ".observations |= map(if .obs.type == \"toy.requirement\" then .obs.type = \"go.env-read\" | .obs.fields[0].name = \"key\" | .ident.kind = \"env\" else . end)"),
      ("altered assumption", ".edges[0].assumes = []"),
      ("forged designated pair", ".pinnedPairs = [[\"web\", \"sdk\"]]"),
      ("hidden gap", ".skipped = []"),
      ("a resolved requirement listed as unresolved", ".unresolved = [.edges[0].key.support[0]]"),
      ("missing file", ".files |= .[1:]"),
      ("incomplete worker", ".files[0].ends = {\"ended\":{\"status\":\"timeout\"}}")] do
    tests := (s!"both modes reject {name}", rejects (← parse (← edit program))) :: tests
  -- Drop the requirement and edge, adjust both counts and renumber all later
  -- observations and unresolved ids. Nothing in the retained ones implies the omission.
  let removed := tmp / "subset.json"
  IO.FS.writeFile removed (← edit (
    ".edges[0].key.support[0] as $id | .edges = [] | .readings -= 1 | " ++
    ".observations |= map(select(.id != $id) | if .id > $id then .id -= 1 else . end) | " ++
    ".files |= map(if .plugin == \"GoMod\" and .repo == \"web\" then " ++
    ".ends.read.readings -= 1 else . end) | " ++
    ".unresolved |= map(if . > $id then . - 1 else . end)"))
  let (c, summary) ← verify report ["--rescan"]
  let (s, subset) ← verify removed []
  let (d, different) ← verify removed ["--rescan"]
  let (m, missing) ← verify (tmp / "missing-report") ["--rescan"]
  let (f, failed) ← verify report ["--rescan", "--pinned", (tmp / "missing-pins").toString]
  let unknown ← edit ".extra = 1"
  let noVersion ← edit "del(.version)"
  let mut oldRefused := true
  for v in [2, 3] do
    let old := tmp / s!"old-report-{v}.json"
    IO.FS.writeFile old (← edit s!".version = {v}")
    let (o, oldVerify) ← verify old []
    let (op, oldView) ← sh cli.toString #["providers", old.toString]
    let oldMsg := s!"unsupported graph.json version {v}, scan again to write version 4"
    oldRefused := oldRefused && o == 2 && oldVerify.contains oldMsg && op == 2 && oldView.contains oldMsg
  let forged := tmp / "forged-chain.json"
  IO.FS.writeFile forged (← edit ".edges[0].key.support[1] = 999")
  let (fc, forgedView) ← sh cli.toString #["providers", forged.toString]
  let duplicate := "{\"version\":4," ++ ((← IO.FS.readFile report).drop 1).toString
  return tests.reverse ++ declarationChecks p.base ++ [
    ("verify requires exact JSON fields and unique keys",
      [unknown, noVersion, duplicate].all fun text => !((Json.parse text).bind Verify.decode).isOk),
    ("verify and the queries refuse a report of version 2 or 3 and name the version", oldRefused),
    ("the queries refuse a report with an edge whose chain is not in it",
      fc == 2 && forgedView.contains "an edge of graph.json is not what its chain says"),
    ("verify cannot substitute a gate, result cache or output directory",
      [["--gate", "other"], ["--result-cache", "old"], ["--out", "here"],
        ["--rescan", "--rescan"]].all fun extra => !(verifyArgs tmp (flags ++ extra)).isOk),
    ("verify rescan re-extracts through the built-in gate and displays policy skips",
      c == 0 && summary.contains "Full rescan matched" && summary.contains "Incomplete coverage" &&
        summary.contains "phase run GoMod" && !summary.contains "reused,"),
    ("verify supplied observations accepts a consistent subset and disclaims completeness",
      s == 0 && subset.contains "Verified supplied observations only" && subset.contains "0 edges" &&
        subset.contains "Completeness requires --rescan" && !subset.contains "phase run GoMod"),
    ("verify rescan catches coordinated omission of a requirement and all its consequences",
      d == 1 && different.contains "rescan: observations differ" && different.contains "phase run GoMod"),
    ("verify refuses missing inputs without publishing success",
      m == 2 && missing.contains "missing-report" && f == 2 && failed.contains "missing-pins" &&
        !failed.contains "Full rescan matched") ]

/-- Pinned scans on fixture-graph's repositories: the pairs that `--expect` names, and a pinned file
unlike its case. They leave `outPin` and `outDiff`, which `offlineQueries` reads. -/
private def pinnedScans (tmp bin clones : System.FilePath) (commit : String → String)
    (flags : List String) : IO (List (String × Bool)) := do
  -- --expect differs from the pinned pairs, and a pin differs from its fetched file
  let corpus := tmp / "corpus"
  IO.FS.createDirAll (corpus / "repos" / "web")
  IO.FS.createDirAll (corpus / "repos" / "sdk")
  IO.FS.writeFile (corpus / "pins.tsv")
    ("# repository\turl\tcommit\tpath\tblob\tlicence (SPDX)\n" ++
      s!"web\tfile://{tmp}/web\t{commit "web"}\tgo.mod\t-\tMIT\n" ++
      s!"sdk\tfile://{tmp}/sdk\t{commit "sdk"}\tgo.mod\t-\tMIT\n")
  let (_, webMod) ← sh "git" #["-C", (tmp / "web").toString, "show", s!"{commit "web"}:go.mod"]
  IO.FS.writeFile (corpus / "repos" / "web" / "go.mod") webMod
  let (_, sdkMod) ← sh "git" #["-C", (tmp / "sdk").toString, "show", s!"{commit "sdk"}:go.mod"]
  IO.FS.writeFile (corpus / "repos" / "sdk" / "go.mod") sdkMod
  let expectBad := tmp / "expect.tsv"
  IO.FS.writeFile expectBad "# requiring\tproviding\nsdk\tweb\n"
  let expectOk := tmp / "expectOk.tsv"
  IO.FS.writeFile expectOk "# requiring\tproviding\nweb\tsdk\n"
  let outPin := tmp / "outPin"
  let pinned := flags ++ ["--clones", clones.toString] ++ ["--pinned", corpus.toString]
  let (cPin, pinParity) ← compareScan bin outPin (pinned ++ ["--expect", expectOk.toString]) 0
  let outExp := tmp / "outExp"
  let (cExp, expParity) ← compareScan bin outExp (pinned ++ ["--expect", expectBad.toString]) 1
  IO.FS.writeFile (corpus / "repos" / "web" / "go.mod") (webMod ++ "x")
  let outDiff := tmp / "outDiff"
  let (cDiff, diffParity) ← compareScan bin outDiff pinned 1
  return [
    ("pinned reports, output and provider views agree on exits 0 and 1", pinParity && expParity && diffParity),
    ("pin-matches: --pinned and --expect that hold give exit 0", cPin == 0),
    ("expect-differs: pairs unlike --expect give exit 1, graph written",
      cExp == 1 && (← exists' (outExp / "graph.json"))),
    ("pin-differs: a pinned file unlike its case gives exit 1, graph written",
      cDiff == 1 && (← exists' (outDiff / "graph.json"))) ]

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
    ("plugin-byte-changed: a plugin changed during the run aborts with no graph",
      cEdit == 2 && !(← exists' (outEdit / "graph.json"))),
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
  let report := tmp / "roles-cold" / "graph.json"
  let text ← IO.FS.readFile report
  let jq (program : String) := sh "jq" #["-r", program, report.toString]
  let (_, facts) ← jq ("[.observations[] | select(.origin.extractor.name == \"GoEnv\") | " ++
    "\"\\(.path) \\(.role) \\(.scope) \\(.ident.key)\"] | join(\"\\n\")")
  let (_, twice) ← jq "[.observations[] | .origin.extractor.name] | group_by(.) | map(\"\\(.[0]) \\(length)\") | join(\",\")"
  let (_, left) ← jq "[.excluded[] | select(.plugin == \"GoImport\") | \"\\(.path) \\(.why)\"] | join(\"\\n\")"
  let (_, sides) ← jq "\"\\(.excluded | length) \\(.skipped | length) \\(.files | length)\""
  let (a, _) ← IO.ofExcept (verifyArgs (tmp / "roles-prepare") flags)
  let p ← IO.ofExcept (← (prepare a).run)
  let parse (t : String) := IO.ofExcept ((Json.parse t).bind Verify.decode)
  let supplied (g : GraphJson) :=
    assemble { p.base with judged := Verify.rows (Verify.inputs p) g.files g.observations [] }
  let control ← parse text
  let reference := supplied control
  let mut tests := [
    ("roles: equal bytes at four read paths keep four roles and scopes", cold == 0 &&
      facts.trimAscii.toString == "examples/server.go example dev HOME\nhealth.pb.go generated runtime HOME\n" ++
        "server.go source runtime HOME\nserver_test.go test test HOME"),
    ("roles: each of the two Go plugins gives an observation for each read path",
      twice.trimAscii.toString == "GoEnv 4,GoImport 4"),
    ("roles: the policy's exclusions are listed with their reasons", left.trimAscii.toString ==
      "_draft/server.go ignored\npkg/testdata/server.go testdata\nvendor/server.go vendored"),
    ("roles: an exclusion is neither a gap nor a file given to a worker",
      sides.trimAscii.toString == "6 0 8"),
    ("roles: one worker call serves the four paths, and a warm cache changes nothing",
      log.contains "GoEnv: 3 duplicate inputs shared" && again.contains "GoEnv: 4 reused, 0 fresh" &&
        warm == 0 && (← IO.FS.readFile (tmp / "roles-warm" / "graph.json")) == text),
    ("roles: verify rebuilds the same roles and scopes", Verify.accepts control reference)]
  let onTest (f : String) := ".observations |= map(if .path == \"server_test.go\" then " ++ f ++ " else . end)"
  for (name, program) in [
      ("a test fact in runtime scope", onTest ".scope = \"runtime\""),
      ("a test fact with the source role", onTest ".role = \"source\""),
      ("a test fact with the source role and runtime scope",
        onTest ".role = \"source\" | .scope = \"runtime\""),
      ("a test fact at the source path", onTest ".path = \"server.go\" | .role = \"source\" | .scope = \"runtime\""),
      ("a fact at an excluded path", onTest ".path = \"vendor/server.go\""),
      ("hidden unresolved reads", ".unresolved = []"),
      ("hidden exclusions", ".excluded = []"),
      ("another reason for an exclusion", ".excluded[0].why = \"vendored\""),
      ("an exclusion moved to the gaps",
        ".skipped = [.excluded[0] | .why = \"link\"] | .excluded |= .[1:]")] do
    let (code, out) ← jq program
    unless code == 0 do throw (IO.userError out)
    let g ← parse out
    tests := tests ++ [(s!"roles: both verify modes reject {name}",
      g != control && !Verify.accepts g (supplied g) && !Verify.accepts g reference)]
  return tests

/-- `import fmt "fmt"`: the alias and the package hold one text at two spans. The site is the
package's, and both readers refuse a report that puts it on the alias. -/
private def aliased (root tmp clones : System.FilePath) (repo : String) : IO (List (String × Bool)) := do
  let repos := tmp / "alias.tsv"
  IO.FS.writeFile repos ("# name\turl\tcommit\tlicence (SPDX)\n" ++ repo)
  let flags := ["--repos", repos.toString, "--mitos-root", root.toString,
    "--workspace", (root / "examples" / "acme").toString, "--clones", clones.toString,
    "--worker-cache", (tmp / "worker-cache").toString]
  let out := tmp / "alias-out"
  let (code, _) ← sh (root / "run" / ".lake" / "build" / "bin" / "mitos").toString
    (["scan", "--out", out.toString] ++ flags).toArray
  let evidence (file : System.FilePath) := sh (root / "run" / "check-evidence.sh").toString
    #[repos.toString, clones.toString, file.toString]
  let (same, _) ← sh "jq" #["-e", "[.observations[] | select(.obs.type == \"go.import\") | " ++
    "[.obs.fields[] | [.name, .text]] == [[\"alias\", \"fmt\"], [\"package\", \"fmt\"]] and " ++
    ".site == .obs.fields[1].span and .site != .obs.fields[0].span] == [true]", (out / "graph.json").toString]
  let (kept, keptOut) ← evidence (out / "graph.json")
  let (moved, text) ← sh "jq" #[".observations |= map(if .obs.type == \"go.import\" then " ++
    ".site = .obs.fields[0].span else . end)", (out / "graph.json").toString]
  unless moved == 0 do throw (IO.userError text)
  let dir := tmp / "tampered-alias"
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "graph.json") text
  let (refused, why) ← evidence (dir / "graph.json")
  let (a, _) ← IO.ofExcept (verifyArgs (tmp / "alias-prepare") flags)
  let p ← IO.ofExcept (← (prepare a).run)
  let verifies (t : String) : IO Bool := do
    let g ← IO.ofExcept ((Json.parse t).bind Verify.decode)
    return Verify.accepts g (assemble { p.base with
      judged := Verify.rows (Verify.inputs p) g.files g.observations [] })
  return [
    ("alias: an import whose alias is its package's text has its site on the package",
      code == 0 && same == 0 && kept == 0 && keptOut.contains " 0 mismatches"),
    ("tampered-site: a site on the alias, whose text is the package's, gives exit 1",
      refused == 1 && why.contains "a type, a shape, a site or a key" && why.contains " 1 mismatches"),
    ("alias: verify accepts the scan and refuses the moved site",
      (← verifies (← IO.FS.readFile (out / "graph.json"))) && !(← verifies text)) ]

def checks : IO (List (String × Bool)) := do
  let root ← findRoot (← IO.currentDir)
  let shared ← contracts root
  let (build, log) ← sh "lake" #["--dir", (root / "run").toString, "build", "mitos", "mitos-run"]
  unless build == 0 do throw (IO.userError log)
  let bin := root / "run" / ".lake" / "build" / "bin"
  let help ← IO.Process.output { cmd := (bin / "mitos").toString, args := #["graph"] }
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
  let json1 ← try IO.FS.readFile (out1 / "graph.json") catch _ => pure ""
  let md1 ← try IO.FS.readFile (out1 / "graph.md") catch _ => pure ""
  let parsed := Json.parse json1
  let arr (k : String) : Nat :=
    match parsed with
    | .ok j => match j.getObjVal? k with
      | .ok (.arr a) => a.size
      | _ => 0
    | .error _ => 0
  let (ec, evid) ← sh (root / "run" / "check-evidence.sh").toString
    #[reposFile.toString, clones.toString, (out1 / "graph.json").toString]
  -- Tampered copies of the first run's graph.json, read back by check-evidence.sh. They reuse
  -- that run's worker output, so no case builds a worker. Each copy changes one thing, and a
  -- change to an observation is made in every edge that starts at it too, so only
  -- the check under test can catch it.
  let tampered (name prog : String) (args : Array String) : IO (UInt32 × String) := do
    let dir := tmp / s!"tampered-{name}"
    IO.FS.createDirAll dir
    let o ← IO.Process.output
      { cmd := "jq", args := args ++ #[prog, (out1 / "graph.json").toString] }
    if o.exitCode != 0 then return (255, s!"jq: {o.stderr}")
    IO.FS.writeFile (dir / "graph.json") o.stdout
    sh (root / "run" / "check-evidence.sh").toString
      #[reposFile.toString, clones.toString, (dir / "graph.json").toString]
  let onReq (obs edge : String) : String :=
    ".edges[0].key.support[0] as $id | .observations |= map(if .id == $id then " ++ obs ++
    " else . end) | .edges |= map(if .key.support[0] == $id then " ++ edge ++ " else . end)"
  let has (out s : String) : Bool := (out.splitOn s).length ≥ 2
  let spanMsg := "a field's text is not the bytes of its span"
  let chainMsg := "an edge names a rule or an observation that the file does not hold"
  let typesMsg := "a type, a shape, a site or a key that the types of its plugin do not give"
  let (tCopy, oCopy) ← tampered "copy" "." #[]
  let (tRev, oRev) ← tampered "wrong-commit" (onReq ".rev = $rev" ".")
    #["--arg", "rev", commit "sdk"]
  let changed (path : String) := path ++ " |= .[0:-1] + (if .[-1:] == \"x\" then \"y\" else \"x\" end)"
  let (tKey, oKey) ← tampered "changed-key"
    (onReq (changed ".ident.key" ++ " | " ++ changed ".obs.fields[0].text") (changed ".ident.key")) #[]
  let (tSpan, oSpan) ← tampered "displaced-span"
    (onReq ".site.start += 1 | .obs.fields[0].span.start += 1" ".") #[]
  -- The version is in no edge and no key, so only its own bytes can refuse the change.
  let (tVersion, oVersion) ← tampered "changed-version" (onReq (changed ".obs.fields[1].text") ".") #[]
  let (tType, oType) ← tampered "other-type"
    ".observations |= map(if .obs.type == \"toy.requirement\" then .obs.type = \"go.module\" else . end)" #[]
  let (tJoin, oJoin) ← tampered "other-key"
    (".observations |= map(if .obs.type == \"toy.requirement\" then " ++ changed ".ident.key" ++ " else . end)") #[]
  let (tFact, oFact) ← tampered "other-ident" ".edges[0].ident.kind = \"env\"" #[]
  -- A site is in no edge, and with none left only the type's own site can refuse the version's span.
  let (tSite, oSite) ← tampered "moved-site"
    (".edges = [] | .observations |= map(if .obs.type == \"go.requirement\" then " ++
      ".site = .obs.fields[1].span else . end)") #[]
  -- A part that names no field once joined as the empty text, which leaves the key as it was.
  let (tPart, oPart) ← tampered "missing-part"
    (".plugins |= map(if .name == \"ToyRequire\" then " ++
      ".types[0].shapes[0].key.parts += [{field: {name: \"gone\"}}] else . end)") #[]
  let (tOld, oOld) ← tampered "version-3" ".version = 3" #[]
  let (tChain, oChain) ← tampered "bad-chain"
    ".edges[0].key.support[1] = ([.observations[].id] | max + 1)" #[]
  let (tRule, oRule) ← tampered "other-rule" ".edges[0].key.rule = \"go.import-root\"" #[]
  let (tShort, oShort) ← tampered "short-chain" ".edges[0].key.support |= .[:1]" #[]
  let (tTwice, oTwice) ← tampered "same-id" ".edges = [] | .observations += [.observations[0]]" #[]
  let (tEnd, oEnd) ← tampered "other-end" ".edges[0].providingRepo = \"web\"" #[]
  let md2 ← IO.FS.readFile (out2 / "graph.md")
  let json2 ← try IO.FS.readFile (out2 / "graph.json") catch _ => pure ""
  let entries ← countEntries wc
  let stamp ← stampOf wc
  -- once more with that cache full, which builds no worker: the same bytes
  let out3 := tmp / "out3"
  let c3 ← productMain (base reposFile out3 ++ ["--worker-cache", wc.toString, "--jobs", "4"])
  let md3 ← IO.FS.readFile (out3 / "graph.md")
  let json3 ← try IO.FS.readFile (out3 / "graph.json") catch _ => pure ""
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
  let pinned := do
    pinnedScans tmp bin (← own "pinned") commit
      (scanFlags ws gate reposFile ++ ["--worker-cache", wc.toString])
  let edited := do
    let dir ← own "edited"
    editedPlugins root tmp bin ws gate plugins fun w g =>
      scanFlags w g reposFile ++ ["--clones", dir.toString]
  let verified := do verification root tmp (← own "verified") onReq
  let scans := do replay root tmp (← own "replay") (repoLine "web") head json1 md1
  let faulty := do faults root tmp (← own "faults") (repoLine "web") head
  let classed := do roles root tmp (← own "roles") (repoLine "roles")
  let aliasing := do aliased root tmp (← own "aliased") (repoLine "alias")
  let groups ← together [pinned, edited, scans, faulty, verified, classed, aliasing]
  let queries ← offlineQueries bin (tmp / "outPin") (tmp / "missing") (tmp / "outDiff")
  let tests : List (String × Bool) :=
    [ ("the product usage names scan, providers, verify and both queries", help.exitCode == 2 &&
        help.stdout.isEmpty && help.stderr.startsWith "usage: mitos scan " &&
        help.stderr.contains "| mitos providers <graph.json>" && !help.stderr.contains "mitos-run" &&
        help.stderr.contains "| mitos verify <graph.json>" && help.stderr.contains "--rescan" &&
        help.stderr.contains "| mitos consumers <key>" && help.stderr.contains "| mitos explain <consumer> <provider>"),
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
      ("fixture-graph: graph.json is JSON with an edge web to sdk", arr "edges" == 1),
      ("fixture-graph: graph.json holds observations", arr "observations" ≥ 2),
      ("fixture-graph: graph.md names the counts", 2 ≤ plugins && md1.startsWith s!"# mitos-run graph\n\nrepositories: 2\nplugins: {plugins}\n"),
      ("fixture-evidence: check-evidence.sh finds no mismatch", ec == 0 && (evid.splitOn " 0 mismatches").length == 2),
      ("tampered-copy: an untampered copy of graph.json passes check-evidence.sh",
        tCopy == 0 && has oCopy " 0 mismatches"),
      ("tampered-commit: an observation with another repository's commit gives exit 1",
        tRev == 1 && has oRev "carries another commit" && !has oRev chainMsg),
      ("tampered-key: a key changed by a byte gives exit 1",
        tKey == 1 && has oKey spanMsg && has oKey " 1 mismatches" && !has oKey chainMsg),
      ("tampered-span: a span moved by a byte gives exit 1",
        tSpan == 1 && has oSpan spanMsg && has oSpan " 1 mismatches" && !has oSpan chainMsg),
      ("tampered-chain: an edge naming no observation of the file gives exit 1",
        tChain == 1 && has oChain chainMsg && has oChain " 1 mismatches"),
      ("tampered-version: a field that no key holds, changed by a byte, gives exit 1",
        tVersion == 1 && has oVersion spanMsg && has oVersion " 1 mismatches"),
      ("tampered-type: a type that the plugin's types do not list gives exit 1",
        tType == 1 && has oType typesMsg && has oType " 1 mismatches"),
      ("tampered-join: a key unlike its fields gives exit 1",
        tJoin == 1 && has oJoin typesMsg && has oJoin " 1 mismatches"),
      ("tampered-fact: an edge whose key is not its first observation's gives exit 1",
        tFact == 1 && has oFact chainMsg && has oFact " 1 mismatches"),
      ("tampered-rule: a rule whose steps do not take the chain, a chain cut short and another end give exit 1",
        [(tRule, oRule), (tShort, oShort), (tEnd, oEnd)].all fun (t, o) =>
          t == 1 && has o chainMsg && has o " 1 mismatches"),
      ("tampered-id: a second observation with an id gives exit 1",
        tTwice == 1 && has oTwice "two observations have the same id"),
      ("tampered-site: a site moved to a field that the type does not name gives exit 1",
        tSite == 1 && has oSite typesMsg && has oSite " 1 mismatches"),
      ("tampered-part: a key part that names a missing field gives exit 1",
        tPart == 1 && has oPart typesMsg && has oPart " 1 mismatches"),
      ("tampered-old: a report of version 3 gives exit 1", tOld == 1 && has oOld "is not a graph.json of version 4"),
      ("rerun-same-bytes: a second run writes the same graph.json", c2 == 0 && json1 != "" && json1 == json2),
      ("one and four jobs without result reuse preserve Markdown too", md1 != "" && md2 == md1 && md3 == md1),
      ("worker-cache: --worker-cache keeps one worker per plugin, and the default cache goes with work/",
        2 ≤ plugins && entries == plugins && !(← exists' (out1 / "work"))),
      ("worker-cache-warm: a run with the cache full writes the same graph.json and adds no entry",
        c3 == 0 && json3 == json1 && entries3 == plugins && stamp.isSome && stamp3 == stamp),
      ("out-exists: an existing --out aborts, exit 2", cExists == 2),
      ("bad-repos-row: a row with no URL aborts with no graph", cBad == 2 && !(← exists' (outBad / "graph.json"))),
      ("dup-path-tree: a tree with a path twice aborts with no graph", cDup == 2 && !(← exists' (outDup / "graph.json"))),
      ("worker-killed: a worker that dies aborts with no graph", cKill == 2 && !(← exists' (outKill / "graph.json"))),
      ("the two CLIs agree on bad repositories and malformed reports", badParity && badView),
      ("neither CLI allows a result cache with a custom gate", cacheParity) ]
  try IO.FS.removeDirAll tmp catch _ => pure ()
  return shared ++ tests ++ groups.flatten ++ queries

end RunTest.Suite.Graph
