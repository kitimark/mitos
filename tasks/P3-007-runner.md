# tasks/P3-007-runner.md

phase: 3
goal: `lake --dir run exe mitos-run graph --repos run/repos.tsv --out <dir>` fetches the 13 pinned repositories, gives each blob an accepted plugin's model reads to that plugin's worker through `mitos-gate extract`, admits the marks with `Run.admit`, resolves them once with `Impl.resolve`, and writes `graph.json` and `graph.md`; `run/check-evidence.sh` re-reads every fact of `graph.json` with git and no Lean; exit criterion 3 holds; and `Score.ingest` is `Run.admit` behind its anchoring check
statement: none in the lock (tooling task). Runner theorems in `MitosRun.*` (listed in `statements:` below), standard axioms only; `Score.ingest_eq_ok_iff` and `Score.ingest_eq_ok_located` in `eval/score/Score.lean`
touches: run/lakefile.toml (one `[[lean_lib]] name = "MitosRun"` and its `defaultTargets` entry, inside `mitos-gate run-boundary`'s schema), run/Main.lean, run/MitosRun.lean (new), run/MitosRun/{Tables,Git,Extract,Graph,Output,Cli}.lean (new), run/repos.tsv (new), run/pinned-pairs.tsv (new), run/check-evidence.sh (new), run/RunTest.lean (the `suites` list), run/RunTest/Suite/{Graph,Repos,Readers}.lean (new), run/lake-manifest.json (only if `lake` rewrites it for the new lib; no new package), eval/score/Score.lean (`ingest` and its two theorems), this file, ops/runs/<UTC date>/P3-007-pr-owner-<attempt>.json
must_not_touch: run/lean-toolchain, examples/acme/, gate/, gate-test/, core/, .github/, eval/cheats/, eval/diff/, statements.lock, models.lock, the root lakefile.toml and lake-manifest.json, plan/, docs/, .claude/, CLAUDE.md
checks: build (`lake --dir run build`, `lake --dir eval/score build`); tests (`lake --dir run test`, which needs bwrap, unprivileged user namespaces, built core packages and the gate binary at `.lake/build/bin/mitos-gate`); boundary (`.github/scripts/run-boundary.sh`, and `lake test -- --suite MitosGateTest.Suite.RunBoundary`); scorer unchanged (`lake --dir eval/score exe mitos-score <fixture>` over every `eval/fixtures/*/`, as the eval lane's `scorecard` step runs it, prints the same report at the head as at the base); the graph (exit criterion 3, three runs, see `Done when`); evidence (`run/check-evidence.sh run/repos.tsv <clones> <out>/graph.json` prints 0 mismatches); compiled code (the grep of `threat_model`, at the head, its output in the PR body); shellcheck (`shellcheck run/check-evidence.sh`); run-log (`lake exe mitos-gate runlog --head ops/runs`); plan-tasks (`.claude/scripts/plan-tasks.test.sh`)
budget: 10 iterations · 10h wall · 3M tokens
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context
- Plan row P3-007 in `plan/phase-3.md`, issue #668. Class A: an agent merges it (no owner-kept path).
- Its prerequisites are merged: P3-001 (#662, CI and `run/`), P3-004 (#665, `Mitos.Run`: `admit`, `graph`, `EveryEdgeEvidenced`, `Proofs.graph_evidenced_impl`), P3-005 (#666, `mitos-gate extract run` and `extract select`, `tasks/P3-005-worker.md`), #1018 (`mitos-gate run-boundary`, `gate/MitosGate/RunBoundary.lean`) and #933 (`run/`'s `lake test` driver). P3-006 (#667, gate 7, PR #1093) is merged too: it runs each corpus case through the same worker.
- #1034, item 4: P3-004's deferrals to this row. `deferrals:` answers each one.
- Exit criterion 3 (`plan/phase-3.md`, Exit criteria) and the Deferred entry "The resolver at scale".
- Design status: build depth. One design, no arena, and no independent attack pass yet: the Architect that wrote it had no tool to spawn agents (see `Design`, Defaults, D12). The design PR says so. The row's builder does not start before an attack pass by an agent that did not write this design has run on it, per the **mitos-architect** skill's Outputs.

## Design
depth: build. A sketch of every Lean module below, type-checked at `origin/main` 70ba354 (also 0c478bd) with Lean v4.36.0 against core's pinned packages: `lake build` of 9 modules, 1079 jobs, 0 errors, `warningAsError` on for all modules but the one that holds the open theorems. The sketch lives in the Architect's scratch folder, not in the repository; its source is posted on the design PR, in two comments, so the builder can start from it. Every statement in `statements:` is proved in it except the six marked *open*, whose statements type-check with `sorry` in that one module. The IO functions are sketched with real types and stub bodies where they call git or the gate (`fetch`, `select`, `extractRun`, `acceptedPlugins`).
revisit_when: none (every row it waits on has merged). Re-check `MitosRun.Extract` against `gate/MitosGate/Worker.lean` if a PR changes the `extract` protocol (its JSON fields, its exit codes or its argument grammar) before the build starts.

### Usage (written first)

```text
lake --dir run exe mitos-run graph --repos run/repos.tsv --out /tmp/g1 \
  [--workspace examples/acme] [--mitos-root .] [--gate .lake/build/bin/mitos-gate] \
  [--clones /tmp/clones] [--pinned examples/acme/Models/GoMod/Corpus] [--expect run/pinned-pairs.tsv]
```

- Paths are relative to the working directory, which is the repository root for exit criterion 3's command. `--workspace` defaults to `examples/acme`, `--mitos-root` to `.`, `--gate` to `<mitos-root>/.lake/build/bin/mitos-gate`, `--clones` to `<out>/clones`. `--out` must not exist.
- Exit codes: 0, the run finished clean (`Report.clean`); 1, it finished and wrote `graph.json` and `graph.md`, but a selected file did not end `ok`, a file's marks were refused, `admit` refused a reading, a pinned file differs from its case, or the pinned pairs differ from `--expect`; 2, it aborted and wrote no `graph.json` and no `graph.md`: a bad argument or table, `--out` exists, a fetch or listing failed, an IO error, or a call of `extract` that exited 2, such as for a plugin whose record is not the one recomputed. Its message then starts `mitos-run: plugin <P>: extract select:` or `extract run:`, so it names the plugin.
- Exit criterion 3's run is the command above with `--pinned examples/acme/Models/GoMod/Corpus --expect run/pinned-pairs.tsv`; without the two flags the command still exits 0 on the 13 repositories, and the flags add the pinned-file and pinned-pair checks.
- `run/check-evidence.sh <repos.tsv> <clones-dir> <graph.json>`: bash, git and jq, no Lean. Exit 0 when it read at least one fact and found no mismatch, 1 otherwise, 2 on bad arguments.

### The phases of a run (`MitosRun.Cli.graphPhases`)

1. Read `--repos` (`readRepos`), `--pinned`'s `pins.tsv` (`readPins`) joined to the repositories by URL (`pinJoin`: same commit, same licence), and `--expect` (`readPairs`). Refuse an existing `--out`, then create it.
2. List the plugins with a record in `<workspace>/accepted/`, by file stem, each a plain identifier (the rule of `Accept.validIdent`), in byte order.
3. Fetch each repository into the bare clone `<clones>/<name>.git`: reuse it when it already holds the commit, else `git fetch --depth 1 --no-tags <url> <commit>` and `update-ref refs/mitos/pin`. List its tree with `git ls-tree -r -z --full-tree <commit>` (`parseTree`). Every git call runs with no system or global configuration, no hooks and no prompt (`gitBytes`).
4. The distinct askable paths of all trees (no tab, no newline), sorted; the others are skipped as `unaskable`.
5. For each plugin: `extract select --workspace W --plugin P -- <paths>` over chunks of at most `argBudget` (1 MiB) of arguments (`chunks`), each answer read by `parseSelect`. For each tree entry whose path the plugin's model reads: a link or a submodule is skipped; a regular blob is read with `git cat-file blob <oid>`; a blob that is not UTF-8 is skipped; the others are written to `<out>/work/<P>/<n>` and given to `extract run --workspace W --plugin P -- <files>`, in chunks, each output read by `parseRun`. Each file's line is judged by `judgeOne`: status not `ok` ends the file (`FileEnd.ended`), marks that `marksProblem` refuses end it (`FileEnd.refused`), otherwise its marks become readings (`readingsOf`).
6. `build`: one `Run.admit` over all readings (plugins in byte order, then repositories in `repos.tsv` order, then paths in tree order, then marks in the worker's order), one `Impl.resolve`, the evidence `Run.graph (fun _ => res) fs`, which is `Run.graph Impl.resolve (Run.admit rs)` by `rfl`, the refused readings, and the unresolved requirements. P3-004's "calls `Impl.resolve` a second time" is avoided.
7. With `--pinned`: each pinned file's blob at `<commit>:<path>` is compared byte for byte with `cases/<case>` (`checkPins`), and `pinnedPairs` gives the repository pairs of the edges whose requirement and provision both sit in pinned files. With `--expect`, `pairsDiff` compares them.
8. Write `graph.json` (`GraphJson.ofReport`, derived `ToJson` instances, `compress`, one line) and `graph.md` (`renderMd`). Remove `<out>/work`. Phase timings go to standard error only, so two runs on the same inputs write byte-identical `graph.json`.

modules:
- `run/MitosRun.lean`: the library root, imports only. ~10 lines.
- `run/MitosRun/Tables.lean`: the table files (`run/repos.tsv`, a corpus's `pins.tsv`, `run/pinned-pairs.tsv`), the cell validators (`validName`, `validOid`, `validUrl`, `validLicence`) and the join of pins to repositories. ~360 lines, of which ~170 are `table`, `render`, `sep_not_mem_split` and `table_eq_ok_iff` with its lemmas copied from `gate/MitosGate/Corpus.lean` and `gate/MitosGate/Base/Text.lean`, because `run/` may require only `mitos-core` (`RunBoundary`). Layout: the table section of `gate/MitosGate/Corpus.lean`.
- `run/MitosRun/Git.lean`: git as a program: `TreeEntry` and its parser, `gitBytes`, `fetch`, `listTree`, `readBlob`, `readAt`. ~220 lines. Layout: `gate/MitosGate/Worker.lean` (pure readers first, IO last).
- `run/MitosRun/Extract.lean`: the consumer side of the worker protocol: argument chunks, `extract select` lines, the mark JSON, `extract run` lines, `marksProblem`, and the two calls. ~420 lines. Layout: `gate/MitosGate/Worker.lean`.
- `run/MitosRun/Graph.lean`: readings, the one `admit` and the one `resolve`, refused rows, pinned pairs, and the report and outcome types. ~300 lines. Layout: `core/Mitos/Core/Spec/Run.lean` (definitions, each followed by its theorem).
- `run/MitosRun/Output.lean`: `graph.json` through derived `ToJson`/`FromJson` instances (no hand-written encoder), and `graph.md`. ~170 lines. Layout: `gate/MitosGate/Worker.lean`'s JSON section.
- `run/MitosRun/Cli.lean`: arguments, the phases, `graphMain`. ~320 lines. Layout: the `Args`/`cli` part of `gate/MitosGate/Worker.lean`.
- `run/Main.lean`: `main` calls `MitosRun.graphMain`. ~8 lines.
- `run/repos.tsv`: header `# name<TAB>url<TAB>commit<TAB>licence (SPDX)` and 13 rows: name = the GoMod corpus case, url = its `repository`, commit = its `revision`, licence = its licence (cross-checked by hand with `eval/diff/licences.tsv`; no test reads `eval/`, which the lean-tests lane removes).
- `run/pinned-pairs.tsv`: header `# requiring<TAB>providing` and exit criterion 3's 20 pairs, by `repos.tsv` names.
- `run/check-evidence.sh`: ~90 lines. Layout: `eval/diff/check-pins.sh` as of 65d43630 (`git show 65d43630:eval/diff/check-pins.sh`), which #1020 replaced with `mitos-diff pins`.
- `run/RunTest/Suite/Graph.lean`: the fixture git repositories end to end. ~320 lines. Layout: `gate-test/MitosGateTest/Suite/Extract.lean`.
- `run/RunTest/Suite/Repos.lean`: `run/repos.tsv` and `run/pinned-pairs.tsv` against the GoMod corpus, offline. ~90 lines.
- `run/RunTest/Suite/Readers.lean`: the pure readers' fixtures, at run time, since a `#guard` cannot run a definition from another module (the sketch hit "Could not find native implementation"). ~170 lines.
- `eval/score/Score.lean`: `ingest` as below, ~45 changed lines; no new module (the scorer is not a module-system package).

types (the sketch's, abridged; `open Mitos`, namespace `MitosRun`, never a root `Run` namespace):

```lean
-- Tables
structure Repo where name : String; url : String; commit : String; licence : String
def Repo.Valid (r : Repo) : Prop := validName r.name ∧ validUrl r.url ∧ validOid r.commit ∧ validLicence r.licence
structure Pin where case : String; path : String; repository : String; revision : String; licence : String
def Pin.Valid (p : Pin) : Prop := validName p.case = true ∧ p.path ≠ ""
structure Pinned where case : String; repo : Repo; path : String
def table (header : String) (n : Nat) (text : String) : Except String (List (List String))  -- gate 7's
def readRepos : String → Except String (List Repo)      -- names and URLs each once
def readPins  : String → Except String (List Pin)
def readPairs : String → Except String (List (String × String))
def joinPin (repos : List Repo) (p : Pin) : Except String Pinned   -- by URL; commit and licence equal
def pinJoin (repos : List Repo) (pins : List Pin) : Except String (List Pinned)
-- Git
inductive Mode | file | exec | link | submodule        -- 100644 100755 120000 160000
structure TreeEntry where mode : Mode; oid : String; path : String
def TreeEntry.line (e : TreeEntry) : String             -- "<mode> <type> <oid>\t<path>"
def TreeEntry.Valid (e : TreeEntry) : Prop := validOid e.oid = true ∧ e.path ≠ ""
def TreeEntry.ofLine : String → Except String TreeEntry  -- re-renders: e.line = s
def parseTree : String → Except String (List TreeEntry)  -- NUL-terminated entries
structure Listing where entries : List TreeEntry; notUtf8 : Nat
def fetch (clones : System.FilePath) (r : Repo) : IO (Except String System.FilePath)
def listTree (dir : System.FilePath) (r : Repo) : IO (Except String Listing)
def readBlob (dir : System.FilePath) (oid : String) : IO (Except String ByteArray)
def readAt (dir : System.FilePath) (commit path : String) : IO (Option ByteArray)
-- Extract
def argBudget : Nat := 1024 * 1024
def argCost (s : String) : Nat := s.utf8ByteSize + 9
def chunks (budget : Nat) (cost : α → Nat) (xs : List α) : List (List α)
def askable (p : String) : Bool := !p.contains '\t' && !p.contains '\n'
def selectLine (plugin path : String) : String := path ++ "\t" ++ plugin ++ "\n"
def parseSelect (plugin : String) (asked : List String) (out : String) : Except String (List String)
def markJson (m : Run.Mark) : Json        -- mirrors WorkerMain.markJson
def parseMark (j : Json) : Except String Run.Mark   -- kind, identKind, start, len, scope, target
structure Ran where file : String; status : String; marks : List Run.Mark
def parseRun (files : List String) (out : String) : Except String (List Ran)
inductive MarksProblem | tooMany (n : Nat) | binds | repeated | outOfOrder
def maxMarks : Nat := 10000
def marksProblem (ms : List Run.Mark) : Option MarksProblem
def markOf (f : Fact) : Run.Mark       -- all of a fact but its key
inductive Called | ok (out : String) | refused (why : String)   -- `refused` is extract's exit 2
def select (gate : String) (ws root : System.FilePath) (plugin : String) (paths : List String) : IO Called
def extractRun (gate : String) (ws root : System.FilePath) (plugin : String) (files : List String) : IO Called
-- Graph
structure Source where repo : Repo; path : String; text : String
def reading (plugin : String) (f : Source) (m : Run.Mark) : Run.Reading   -- origin := .extractor plugin
def readingsOf (plugin : String) (fs : List (Source × List Run.Mark)) : List Run.Reading
def refusedIds (rs : List Run.Reading) : List Nat
structure RefusedRow where id : Nat; repo : String; rev : String; path : String; origin : Assumption; mark : Run.Mark
structure Graph where facts : List Located; refused : List RefusedRow; evidence : List Run.Evidence; unresolved : List Nat
def build (rs : List Run.Reading) : Graph
def pinnedFact (pins : List Pinned) (l : Located) : Bool   -- its repository and path are pinned
def pinnedPairs (pins : List Pinned) (ev : List Run.Evidence) : List (String × String)
def pairsDiff (want got : List (String × String)) : List (String × String) × List (String × String)
inductive FileEnd | read (readings : Nat) | ended (status : String) | refused (p : MarksProblem)
inductive Skip | unaskable | link | submodule | notUtf8
structure FileRow where plugin : String; repo : String; path : String; ends : FileEnd
structure SkipRow where plugin : Option String; repo : String; path : String; why : Skip  -- none: unaskable
structure PinRow where case : String; repo : String; path : String; same : Bool
structure Report where
  repos : List Repo; plugins : List String; files : List FileRow; skipped : List SkipRow
  notUtf8Paths : Nat; readings : Nat; graph : Graph; pins : List PinRow
  pairs : List (String × String); expected : Option (List (String × String))
def Report.clean (r : Report) : Bool
inductive Outcome | aborted (why : String) | finished (r : Report)
def Outcome.exitCode : Outcome → UInt32   -- 2 / 0 if clean / 1
-- Output
structure GraphJson where   -- deriving ToJson, FromJson
  version : Nat := 1; repos : List Repo; plugins : List String; readings : Nat
  facts : List Located; refused : List RefusedRow; edges : List Run.Evidence; unresolved : List Nat
  files : List FileRow; skipped : List SkipRow; notUtf8Paths : Nat
  pinned : List PinRow; pinnedPairs : List (String × String)
def shown (s : String) : String := if validName s then s else "(not a name)"
def renderMd (r : Report) : String     -- counts, plugins, repository pairs with edge counts, pins
-- Cli
structure Args where
  repos : System.FilePath; out : System.FilePath; workspace : System.FilePath := "examples/acme"
  mitosRoot : System.FilePath := "."; gate clones pinned expect : Option System.FilePath := none
def parseArgs : List String → Except String Args   -- each flag known, once, with a value
abbrev RunM := ExceptT String IO
def judgeOne (plugin : String) (src : Source) (r : Ran) : FileRow × Option (Source × List Run.Mark)
def graphPhases (a : Args) : RunM Report
def graphRun (a : Args) : IO Outcome      -- an IO error is `.aborted`
def graphMain (args : List String) : IO UInt32
```

`deriving instance ToJson, FromJson for Mitos.Identity, Mitos.Scope, Mitos.Span, Mitos.FactKind, Mitos.Fact, Mitos.Assumption, Mitos.Located, Mitos.Derivation, Mitos.Status, Mitos.RepoKey, Mitos.Edge, Mitos.Chain, Mitos.Run.Mark, Mitos.Run.Evidence` sits in `Output.lean`, with the names qualified: a bare `Fact` is ambiguous with Mathlib's `Fact`. The derived form of a fact, as the sketch printed it: `{"fact":{"ident":{"key":"x/y","kind":"go-module"},"kind":"requires","scope":"runtime","span":{"len":3,"start":7}},"id":0,"origin":{"extractor":{"name":"GoMod"}},"path":"go.mod","repo":"web","rev":"abc"}`. `check-evidence.sh` relies on this shape: every object with `fact`, `rev`, `path` and `repo` keys is a fact.

`Score.ingest` (`eval/score/Score.lean`), as the sketch type-checked it over a generic `factsOf`:

```lean
def claims (files : List SourceFile) : List (SourceFile × Fact × Assumption) :=
  files.flatMap fun f => (factsOf f).map fun (fact, origin) => (f, fact, origin)
def toReading : SourceFile × Fact × Assumption → Run.Reading
  | (f, fact, origin) => { repo := f.repo, rev := "fixture", path := f.path, text := f.text, origin,
      mark := { kind := fact.kind, identKind := fact.ident.kind, span := fact.span, scope := fact.scope } }
def anchoredAt : SourceFile × Fact × Assumption → Bool
  | (f, fact, _) => fact.span.text f.text.toList == some fact.ident.key.toList
def located : (SourceFile × Fact × Assumption) × Nat → Located   -- what today's loop builds
  | ((f, fact, origin), i) => { id := i, repo := f.repo, rev := "fixture", path := f.path, fact, origin }
def ingest (files : List SourceFile) : Except String (List Located) :=
  match (claims files).find? (!anchoredAt ·) with
  | some (f, fact, _) => .error s!"{f.repo}/{f.path}: fact {repr fact.ident.key} is not anchored at {repr fact.span}"
  | none => .ok (Run.admit ((claims files).map toReading))
```

The anchoring check stays beside `admit` (#1034, item 4), so a fixture model whose key differs from its span still stops the scorer with today's message, at the same first fact.

statements (proved in the sketch unless marked *open*; the build proves the open ones):
- Tables: `Repo.ofCells_eq_ok_iff : Repo.ofCells cs = .ok r ↔ cs = r.cells ∧ r.Valid`; `Pin.ofCells_eq_ok_iff` (same shape); `table_eq_ok_iff (hh : '\n' ∉ header.toList) (hn : 0 < n) : table header n text = .ok rows ↔ text = render header rows ∧ rows.Nodup ∧ ∀ r ∈ rows, r.length = n ∧ ∀ c ∈ r, '\t' ∉ c.toList ∧ '\n' ∉ c.toList` (gate 7's, copied); `joinPin_eq_ok_iff : joinPin repos p = .ok q ↔ repos.find? (·.url == p.repository) = some q.repo ∧ q.repo.commit = p.revision ∧ q.repo.licence = p.licence ∧ q.case = p.case ∧ q.path = p.path`; `pinJoin_eq_ok_iff : pinJoin repos pins = .ok qs ↔ List.Forall₂ (fun p q => joinPin repos p = .ok q) pins qs`; *open* `readRepos_eq_ok_iff : readRepos text = .ok rs ↔ text = render reposHeader (rs.map Repo.cells) ∧ (∀ r ∈ rs, r.Valid) ∧ (rs.map (·.name)).Nodup ∧ (rs.map (·.url)).Nodup` (the sketch proves →); *open* `readPins_eq_ok_iff : readPins text = .ok ps ↔ text = render pinsHeader (ps.map Pin.cells) ∧ (ps.map Pin.cells).Nodup ∧ ∀ p ∈ ps, p.Valid ∧ CleanCells p.cells` (→ proved), where `CleanCells cs := ∀ c ∈ cs, '\t' ∉ c.toList ∧ '\n' ∉ c.toList`; *open* `readPairs_eq_ok_iff : readPairs text = .ok ps ↔ text = render pairsHeader (ps.map fun p => [p.1, p.2]) ∧ ps.Nodup ∧ ∀ p ∈ ps, validName p.1 = true ∧ validName p.2 = true`.
- Git: *open* `TreeEntry.ofLine_eq_ok_iff : TreeEntry.ofLine s = .ok e ↔ s = e.line ∧ e.Valid` (→ proved); *open* `parseTree_eq_ok_iff : parseTree out = .ok es ↔ out = String.join (es.map (·.line ++ "\x00")) ∧ ∀ e ∈ es, e.Valid ∧ '\x00' ∉ e.path.toList` (→ proved without the NUL clause).
- Extract: `chunks_flatten : (chunks budget cost xs).flatten = xs`; `chunks_bound : ∀ c ∈ chunks budget cost xs, c ≠ [] ∧ ((c.map cost).sum ≤ budget ∨ c.length = 1)`; *open* `parseSelect_eq_ok_iff (hp : askable plugin = true) : parseSelect plugin asked out = .ok sel ↔ out = String.join (sel.map (selectLine plugin)) ∧ sel.Sublist asked ∧ ∀ p ∈ sel, askable p = true` (→ proved without the last clause); `parseMark_markJson : parseMark (markJson m) = .ok m`; `parseRun_files : parseRun files out = .ok rans → rans.map (·.file) = files`; `marksProblem_eq_none_iff : marksProblem ms = none ↔ ms.length ≤ maxMarks ∧ (∀ m ∈ ms, ∀ t, m.kind ≠ .binds t) ∧ ms.Nodup ∧ ms.Pairwise (fun a b => a.span.start ≤ b.span.start)`; `anchored_marks_pass (hx : Anchored x) (s : String) (hb : ∀ f ∈ x.run s, ∀ t, f.kind ≠ .binds t) (hn : (x.run s).length ≤ maxMarks) : marksProblem ((x.run s).map markOf) = none`: an honest plugin, whose term is `Anchored`, is never refused for a repeated or out-of-order mark.
- Graph: `mem_readingsOf : r ∈ readingsOf plugin fs ↔ ∃ f ms, (f, ms) ∈ fs ∧ ∃ m ∈ ms, r = reading plugin f m`; `nodup_readingsOf (hf : (fs.map fun x => (x.1.repo.name, x.1.path)).Nodup) (hm : ∀ x ∈ fs, x.2.Nodup) : (readingsOf plugin fs).Nodup`; `mem_refusedIds : i ∈ refusedIds rs ↔ i < rs.length ∧ i ∉ (Run.admit rs).map (·.id)`; `build_facts : (build rs).facts = Run.admit rs`; `build_refused : (build rs).refused.map (·.id) = refusedIds rs`; `build_evidence : (build rs).evidence = Run.graph Impl.resolve (Run.admit rs)` (`rfl`); `build_evidenced : Run.EveryEdgeEvidenced rs (build rs).facts (build rs).evidence` (`Proofs.graph_evidenced_impl`); `build_edges : (build rs).evidence.map (·.edge) = (Impl.resolve (Run.admit rs)).edges` (`Proofs.graph_keeps_edges_impl`); `build_unresolved : (build rs).unresolved = (Impl.resolve (Run.admit rs)).unresolved`; `mem_pinnedPairs : p ∈ pinnedPairs pins ev ↔ ∃ x ∈ ev, pinnedFact pins x.chain.requirement = true ∧ pinnedFact pins x.chain.provision = true ∧ (x.edge.requiringRepo, x.edge.providingRepo) = p`; `nodup_pinnedPairs`; `pairsDiff_eq_nil_iff : pairsDiff want got = ([], []) ↔ ∀ p, p ∈ want ↔ p ∈ got`; `Report.clean_iff : r.clean = true ↔ (∀ f ∈ r.files, ∃ n, f.ends = .read n) ∧ r.graph.refused = [] ∧ (∀ p ∈ r.pins, p.same = true) ∧ ∀ want, r.expected = some want → ∀ p, p ∈ want ↔ p ∈ r.pairs`; `Outcome.exitCode_eq_zero_iff : o.exitCode = 0 ↔ ∃ r, o = .finished r ∧ r.clean = true`; `Outcome.exitCode_eq_two_iff : o.exitCode = 2 ↔ ∃ why, o = .aborted why`.
- Output: `shown_safe : validName (shown s) = true ∨ shown s = "(not a name)"`.
- Cli: `judgeOne_snd_eq_some_iff : (judgeOne plugin src r).2 = some (src', ms) ↔ src' = src ∧ ms = r.marks ∧ r.status = "ok" ∧ marksProblem r.marks = none`.
- Score: `ingest_eq_ok_iff : ingest files = .ok fs ↔ (∀ c ∈ claims files, anchoredAt c = true) ∧ fs = Run.admit ((claims files).map toReading)`; `ingest_eq_ok_located : ingest files = .ok fs → fs = (claims files).zipIdx.map located` (today's loop's result, so the scorecard does not move), through `admit_anchored : (∀ c ∈ cs, anchoredAt c = true) → Run.admit (cs.map toReading) = cs.zipIdx.map located`.

reuse (closed; the builder checks each off):
- core: `Mitos.Run.{Mark, Reading, admit, Evidence, graph, EveryEdgeEvidenced, admit_accounts}`, `Mitos.Proofs.{graph_evidenced_impl, graph_keeps_edges_impl}`, `Mitos.Impl.resolve` with its `edges` and `unresolved`, `Mitos.{Located, Fact, FactKind, Identity, Span, Span.text, Scope, Assumption, Edge, RepoKey, Chain, Derivation, Status, Extractor, Anchored}`.
- Lean core and Std: `Lean.Json` (`parse`, `compress`, `mkObj`, `getObjVal?`, `getObjValAs?`, `getArr?`), the `ToJson`/`FromJson` deriving handlers, `List.mergeSort`, `List.splitOn`, `List.zipIdx_map`, `List.fst_mem_of_mem_zipIdx`, `List.mk_mem_zipIdx_iff_getElem?`, `List.filterMap_eq_map`, `List.filterMap_map`, `List.map_filterMap`, `List.filterMap_congr`, `List.filterMap_some`, `List.find?_some`, `List.mem_of_find?_eq_some`, `List.find?_eq_none`, `List.isSublist_iff_sublist`, `List.Forall₂`, `List.pairwise_map`, `String.ofList_toList`, `String.fromUTF8?`, `ExceptT`, `IO.Process.spawn`, `IO.FS.{readFile, readBinFile, writeFile, writeBinFile, createDirAll, removeDirAll}`, `Std.HashSet` for a plugin's selected paths (the sketch's `List.contains` is quadratic over ~10⁵ paths).
- Mathlib (through core's packages; `run/` adds no `[[require]]`): `List.dedup`, `List.mem_dedup`, `List.nodup_dedup` (`Mathlib.Data.List.Dedup`), `List.Nodup.map_on`, `List.Nodup.map`, `List.nodup_flatMap` (`Mathlib.Data.List.Nodup`).
- Copied, since `run/` cannot import `gate/`: `MitosGate.Base.Text.{splitStr, sep_not_mem_split}`, `MitosGate.Corpus.{table, render, table_eq_ok_iff}` with its eight lemmas (`not_mem_intercalate` to `toList_render`), and the mark format of `WorkerMain.markJson` (`gate/MitosGate/Worker.lean`), pinned by `parseMark_markJson` and by `Suite.Graph` running the real worker.
- The sketch's own `mapM_ofCells` and `mem_of_mapM_ok` (an `Except`-`mapM` result is its inputs' results): the builder uses a library lemma instead if one exists, and keeps them otherwise.

fixtures:
- `Suite.Graph` builds, under a temporary directory, two git repositories with a fixed author, committer and date, so their commits are fixed: `web` (a `go.mod` with `module example.com/web`, a require of `example.com/sdk` and one of `example.com/gone`; a `.toy` file that `ToyRequire` reads; a symbolic link `link.toy`; a `bad.toy` whose bytes are not UTF-8; a path holding a tab, `a<TAB>b.toy`; a submodule entry added with `git update-index --cacheinfo 160000,...`) and `sdk` (a `go.mod` with `module example.com/sdk`). Their `repos.tsv` uses `file://` URLs. A fixture corpus folder pins both `go.mod` files, its `cases/` byte-equal to them; an expect file says `web<TAB>sdk`. Each case calls `MitosRun.graphMain` in process (its streams captured, as `gate-test`'s suites do) with `--workspace examples/acme`, `--mitos-root <root>` and `--gate <root>/.lake/build/bin/mitos-gate`, where `<root>` is found by walking up from the working directory to the folder that holds `run/lakefile.toml`. Cases:
  1. `fixture-graph`: exit 0; `graph.json` reads back through `FromJson GraphJson`; its facts are the expected list (kind, identity, path and repository of each); its edges are exactly `web → sdk`; the `gone` requirement is in `unresolved`; `pinnedPairs = [("web", "sdk")]`; `skipped` holds `link.toy` (link), `bad.toy` (notUtf8), the tab path (unaskable) and the submodule; every fact's `rev` is its repository's commit.
  2. `fixture-evidence`: `run/check-evidence.sh` exits 0 on case 1's output and reports a span count equal to the number of facts read.
  3. `evidence-key-changed`, `evidence-rev-changed`, `evidence-span-moved`, `evidence-no-facts`: a copy of `graph.json` with one fact's key changed, one fact's `rev` changed, one span's `start` moved by one, or with no facts: `check-evidence.sh` exits 1 for each.
  4. `plugin-byte-changed`: a copy of `examples/acme` (no `.lake`) with one byte appended to `Plugins/GoMod.lean`: exit 2, the message names `GoMod`, and no `graph.json` is written.
  5. `pin-differs`: the fixture corpus with one byte changed in `cases/sdk`: exit 1, the `sdk` pin row has `same = false`, and `graph.json` is written.
  6. `expect-differs`: an expect file saying `sdk<TAB>web`: exit 1.
  7. `out-exists`: `--out` an existing folder: exit 2, and the folder is unchanged.
  8. `bad-repos-row`: a `repos.tsv` with a 39-digit commit, then one with a name `../x`: exit 2 each.
  9. `rerun-same-bytes`: a second run with the same `--clones` and a new `--out` writes a byte-identical `graph.json` and runs no `git fetch` (its standard error says each clone was reused).
- `Suite.Repos` (offline): `repos-cover-corpus`: `run/repos.tsv` passes `readRepos`, has 13 rows, and `pinJoin` joins every pin of `examples/acme/Models/GoMod/Corpus/pins.tsv` with name = case; `pairs-file`: `run/pinned-pairs.tsv` passes `readPairs`, its 20 pairs equal the list of exit criterion 3, written in the suite, and each name is a `repos.tsv` name.
- `Suite.Readers` (pure, at run time): tree lines (a file, an executable, a link, a submodule; a path with a tab after the first; an upper-case object id, a `tree` entry (`040000`) and a missing final NUL refused); select output (the asked lines in order accepted; a line for another plugin, a path not asked, a path twice, a reordered answer and a missing final newline refused); marks (`markJson` read back for each kind and scope; an unknown kind, an unknown scope, a negative or fractional `start`, a missing field, `binds` with no target and `requires` with a target refused; an extra field ignored); `extract run` output (a status other than `ok` with marks refused; lines naming other files or another order refused); `marksProblem` (10,000 marks pass and 10,001 are `tooMany`; one `binds`; a repeat; an out-of-order pair); `chunks` (a path longer than the budget is a chunk of one; the empty list); `Repo` and `Pin` rows (each validator's refusal); `parseArgs` (an unknown flag, a flag twice, a flag with no value, no `--repos`, no `graph`).
- Sketch-only `#guard`s already pin `table` (seven cases) and `parseArgs` (six cases), and a `decide` example pins `validName` on nine names.

threat_model: closed; the design PR states it, and the build PR's body repeats it before its first review.
  In scope (threat: function, the statement that characterizes it; what pins it):
  1. A table file that is not its rows (bad header, missing final newline, wrong cell count, a row twice, a stray tab or newline): `table`, `table_eq_ok_iff`; `readRepos`, `readPins`, `readPairs`, their *open* `_eq_ok_iff`; `Repo.ofCells_eq_ok_iff`, `Pin.ofCells_eq_ok_iff`; `Suite.Readers`, `Suite.Repos`.
  2. A repository row whose name leaves the clones folder or whose pin can move (a branch, a tag, a short id), or a URL git would run a helper for: `validName`, `validOid`, `validUrl` (`https://` or `file://`, no space or control character) through `Repo.Valid` and `readRepos_eq_ok_iff`; `bad-repos-row`.
  3. A corpus pin that disagrees with `repos.tsv` on URL, commit or licence: `joinPin_eq_ok_iff`, `pinJoin_eq_ok_iff`; `Suite.Repos`. A pinned file whose blob is not its case: `checkPins` (IO), its row's `same`, `Report.clean_iff`; `pin-differs`.
  4. A tree listing read wrong (an entry merged, split, or with another mode, id or path): `TreeEntry.ofLine`, `parseTree`, their *open* iffs; `Suite.Readers`.
  5. An `extract select` answer that names a path not asked, a path twice, another order or another plugin: `parseSelect`, *open* `parseSelect_eq_ok_iff`; `Suite.Readers`.
  6. A path dropped or doubled by chunking, or an argument list past the system's limit: `chunks`, `chunks_flatten`, `chunks_bound`.
  7. `extract run` lines that name other files, another order, or a status other than `ok` with marks: `parseRun`, `parseRun_files`, `parseRan`'s check; `Suite.Readers`.
  8. A mark read wrong: `parseMark`, `parseMark_markJson` (every mark the worker prints reads back as itself); `Suite.Readers`, `fixture-graph`.
  9. Marks that are `binds`, repeated, out of order or too many (#1034, item 4): `marksProblem`, `marksProblem_eq_none_iff`; `anchored_marks_pass` shows the honest case passes; `Suite.Readers`.
  10. A file whose worker ended badly or whose marks were refused vanishing from the result: `judgeOne`, `judgeOne_snd_eq_some_iff`; `Report.clean`, `Report.clean_iff`; `Outcome.exitCode_eq_zero_iff`.
  11. A reading with another repository, commit, path, text or origin than its file, or a reading twice (#1034, item 4): `reading`, `readingsOf`, `mem_readingsOf`, `nodup_readingsOf` (each file once per plugin, its marks `Nodup`).
  12. A fact not read from its reading, or with a key that is not its span's text: `build`, `build_facts`, and core's `admit_admitted`.
  13. A refused reading vanishing (#1034, item 4): `refusedIds`, `mem_refusedIds`, `build_refused`; `Report.clean_iff`.
  14. An edge without its chain, or an edge added or dropped against `Impl.resolve`: `build_evidence`, `build_evidenced`, `build_edges`, `build_unresolved` (one call of `Impl.resolve`).
  15. A plugin whose record is not the one recomputed, such as one byte changed: `extract`'s exit 2 (P3-005), which `select` and `extractRun` return as `Called.refused`, which aborts the run: `Outcome.exitCode_eq_two_iff`; `plugin-byte-changed`.
  16. Pinned pairs that are not exit criterion 3's: `pinnedPairs`, `mem_pinnedPairs`, `nodup_pinnedPairs`, `pairsDiff`, `pairsDiff_eq_nil_iff`; `pairs-file`, `expect-differs`.
  17. Text from a repository reaching `graph.md` (Markdown or terminal control in a path or key): `renderMd` prints only numbers and names through `shown`, `shown_safe`; keys and paths are only in `graph.json`, as JSON strings.
  18. A fact in `graph.json` that git does not hold at its commit, whatever the Lean code did: `run/check-evidence.sh` (no Lean); `fixture-evidence` and the four tampered cases.
  19. `Score.ingest` changing the scorecard, or dropping its refusal of a fact whose key is not its span's text: `ingest_eq_ok_iff`, `ingest_eq_ok_located`; the scorecard step at the head.
  Compiled code: a theorem and a `decide` fixture read the kernel definition, not the code Lean compiles. In `run/`: the PR owner runs, at the head, `grep -nE '@\[|attribute|init|partial|unsafe|opaque|macro|syntax|elab|run_cmd|#eval|meta ' run/Main.lean run/MitosRun.lean run/MitosRun/*.lean | grep -vE '^[^:]+:[0-9]+:@\[expose\] public section$'` (P3-004's pattern), which must print no line, and puts its output in the PR body; this refuses `implemented_by`, `extern`, `csimp`, `init`, `builtin_init`, a `partial` or `unsafe` body, and a macro or elaborator that edits the environment. Comments avoid those words. The `deriving` handlers' code for `ToJson`/`FromJson` is in scope through `check-evidence.sh` and `fixture-graph`'s read-back. In core (`Run.admit`, `Impl.resolve`): P3-004's probe, whose CI step is #1034, item 1 (owner). Backstop for both: `check-evidence.sh` re-reads every fact with git, and `fixture-graph` compares the whole fixture graph.
  Out of scope, each with its reason:
  1. A mark whose kind, identity kind, scope or span the plugin's model does not allow (#1034, item 4): `run/` cannot read a model (`RunBoundary`: `mitos-core` only); gates 2, 3 and 7 judge the plugin, and gate 7 runs its corpus through this same worker. A field in `extract`'s output naming the model's identity kinds would let the runner check them (`gate/`, owner; filed in the follow-up issue).
  2. An empty span: `admit` admits a fact with an empty key, as `Anchored` and gate 7 allow; kept on purpose and counted in `graph.md`.
  3. Two plugins reading one file: two facts with two origins, on purpose.
  4. Completeness of the JSON readers (`parseRan`, `parseRun`, `parseMark` accept every line the worker prints): Lean's `Json` has no parse-print round-trip theorem; a refused line aborts the run (exit 2), so it fails closed, and `fixture-graph` runs the real worker.
  5. The IO functions as theorems (`fetch`, `listTree`, `readBlob`, `readAt`, `acceptedPlugins`, `select`, `extractRun`, `gather`, `runAll`, `checkPins`, `graphPhases`, `graphRun`, `graphMain`): they are IO; `Suite.Graph` pins them end to end and `check-evidence.sh` checks their output.
  6. `parseArgs`: the operator's own input; `Suite.Readers` and the sketch's `#guard`s.
  7. A host serving other bytes for a pinned commit: git checks every object's id on fetch; a SHA-1 collision is out of scope.
  8. A repository too large for the disk, the time or the memory: measured over 3 runs; the scale trigger is the owner's call (class C).
  9. Links, submodules, blobs that are not UTF-8 and unaskable paths: skipped and listed in `graph.json` and counted in `graph.md`, not read and not failing (Defaults, D3).
  10. A plugin's `select` past the worker's time limit on a large chunk: it aborts (exit 2), fail closed; the builder measures and lowers `argBudget` if a chunk comes near the limit.
cut_line: this row ships the runner library and executable, the two table files, `check-evidence.sh`, the three suites, and `Score.ingest` on `Run.admit`, in two PRs: first `eval/score/Score.lean` alone (`ingest` and its two theorems, scorecard unchanged), then everything in `run/`, rebased on it. It ships no CI step (`.github/`, P3-016 runs the nightly graph and `check-evidence.sh`), no gate change, and no faster resolver.
deferrals:
  From P3-004 (#1034, item 4), each answered here: the readings are the runner's own (`reading`, `nodup_readingsOf`; in scope 11); files that are not UTF-8 are skipped before admission (D3), missing files cannot arise (the runner reads only blobs its tree lists), and unknown plugins cannot arise (the runner calls only plugins with a record, and `extract` refuses a record that is not the one recomputed); `ingest` keeps its compare beside `admit` (Score); refused readings are the positions missing from `admit`'s ids (`mem_refusedIds`, `build_refused`); no root `Run` namespace (`MitosRun`); one call of `Impl.resolve` (`build`); kind, identity kind and scope (out of scope 1); empty spans kept (out of scope 2); duplicate and out-of-order marks refused (`marksProblem`); marks per file bounded (`maxMarks`).
  To the owner (`gate/` or `.github/`), into the build PR's follow-up issue: a CI step for the compiled-code grep over `run/`, beside #1034, item 1; one shared table reader in a package both `gate/` and `run/` may require, so the copy goes; `extract` reading its paths from a file, or one worker build for `select` and `run`, if the measured worker builds dominate the wall time; a field naming the model's identity kinds (out of scope 1); `shellcheck` over `run/*.sh` in CI.
  To P3-016: the nightly graph on the pinned repositories and `check-evidence.sh` (already its row).
  To the plan's Deferred entry "The resolver at scale": only if the 3-run numbers pass 30 minutes or 8 GB.
  Inside the row, if the numbers call for it: a partial clone (`--filter=blob:none`) instead of depth-1 fetches, if fetching dominates.
owner_decisions: none at plan time. The plan's "Who decides" leaves one call to the owner that this row can raise: the scale trigger, if the 3-run numbers pass 30 minutes or 8 GB (class C). `run/lakefile.toml` stays inside `RunBoundary`'s schema and `run/` adds no `[[require]]`, so no `gate/` change is needed.

### Defaults taken (no rule leaves them to the owner)
- D1. The task file is `tasks/P3-007-runner.md`, not `tasks/668-runner.md`: `.claude/scripts/plan-tasks.test.sh` accepts a row's task file only as `tasks/P3-007.md` or `tasks/P3-007-*.md`, so the issue-link PR for this row passes only with this name.
- D2. The runner calls `extract select` and `extract run` once per plugin (per chunk), not once for all plugins, so a refused call names its plugin in the runner's own message, without parsing the gate's standard error.
- D3. Links, submodules, blobs that are not UTF-8 and unaskable paths are skipped and listed, not failing: a `Reading` holds a `String`, a link's blob is its target, and a run over whole repositories meets such paths in test data. A pinned file skipped this way still fails the run through `--expect`.
- D4. Marks: `binds` refused, as gate 7 refuses them until binds-target anchoring; a repeated mark refused, since it would give two facts with two ids for one place; marks out of file order refused, as `Anchored` orders them; at most 10,000 marks per file, since `admit` costs O(marks × file size); empty spans kept.
- D5. One `Impl.resolve` call: `Run.graph (fun _ => res) fs` is `Run.graph Impl.resolve fs` by `rfl`.
- D6. `--pinned` and `--expect` are optional flags, not defaults, so `mitos-run` names no model; exit criterion 3's evidence run passes both.
- D7. `Score.ingest` moves in its own PR first, as the plan's "First `Score.ingest` moves onto `Run.admit`" and "before `run/` adds code" ask.
- D8. The table reader is gate 7's, copied with its proof, since `run/` cannot import `gate/`.
- D9. Bare clones fetched at depth 1 by commit and reused when they hold it; `--clones` lets 3 runs share one fetch, and each run reports its fetch time apart.
- D10. `graph.md` prints numbers and names that pass `validName` only.
- D11. Exit codes 0, 1 and 2 as in Usage, so exit 2 always means "nothing judged".
- D12. One design, no arena (the **mitos-architect** skill asks for one Opus and one Sonnet runner), and no independent attack pass: the Architect's session had no Agent tool. The attack pass is still owed before the build starts.

### Measures the build reports
Over 3 runs of exit criterion 3's command with one shared `--clones` (the first run fetches, so its fetch time is reported apart): wall time; peak memory, stating the tool and what it measures (GNU `time -v` gives the largest single process's resident set, a cgroup's `memory.peak` the whole tree; the Architect's container had no `/usr/bin/time`); facts, readings, refused readings, edges, unresolved requirements, files read per plugin, skipped paths by reason; the time of each phase (fetch, select, worker runs, `admit`, `resolve`, writing); and the machine. A number from one run says so.

## Done when
- [ ] all `checks` pass locally
- [ ] no `sorry`, no new axioms
- [ ] each in-scope function of `threat_model` has its characterizing theorem, proved
- [ ] run-log record written (ops/runs/)
- [ ] exit criterion 3: exit 0 with `--pinned` and `--expect` on the 13 repositories, the 20 pinned pairs exact, `check-evidence.sh` 0 mismatches, and the measures above over 3 runs in the PR body
- [ ] the `run/RunTest` suites pass in CI (`lake --dir run test` in the lean-tests lane)
- [ ] the scorecard at the head equals the base's
