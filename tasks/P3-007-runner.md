# tasks/P3-007-runner.md

phase: 3
goal: `lake --dir run exe mitos-run graph --repos run/repos.tsv --out <dir>` fetches the 13 pinned repositories, gives each blob an accepted plugin's model reads to that plugin's worker through `mitos-gate extract`, admits the marks with `Run.admit`, resolves them once with `Impl.resolve`, and writes `graph.json` and `graph.md`; `run/check-evidence.sh` re-reads every fact of `graph.json` with git and no Lean; exit criterion 3 holds; and `Score.ingest` is `Run.admit` behind its anchoring check
statement: none in the lock (tooling task). Runner theorems in `MitosRun.*` (listed in `statements:` below), standard axioms only; `Score.ingest_eq_ok_iff` and `Score.ingest_eq_ok_located` in `eval/score/Score.lean`
touches: run/lakefile.toml (one `[[lean_lib]] name = "MitosRun"` and its `defaultTargets` entry, inside `mitos-gate run-boundary`'s schema), run/Main.lean, run/MitosRun.lean (new), run/MitosRun/{Tables,Git,Extract,Graph,Output,Cli}.lean (new), run/repos.tsv (new), run/pinned-pairs.tsv (new), run/check-evidence.sh (new), run/RunTest.lean (the `suites` list), run/RunTest/Suite/{Graph,Repos,Readers}.lean (new), run/lake-manifest.json (only if `lake` rewrites it for the new lib; no new package), eval/score/Score.lean (`ingest` and its two theorems), this file, ops/runs/<UTC date>/P3-007-pr-owner-<attempt>.json
must_not_touch: run/lean-toolchain, examples/acme/, gate/, gate-test/, core/, .github/, eval/cheats/, eval/diff/, statements.lock, models.lock, the root lakefile.toml and lake-manifest.json, plan/, docs/, .claude/, CLAUDE.md
checks: build (`lake --dir run build`, `lake --dir eval/score build`); tests (`lake --dir run test`, which needs bwrap, unprivileged user namespaces, built core packages and the gate binary at `.lake/build/bin/mitos-gate`); boundary (`.github/scripts/run-boundary.sh`, and `lake test -- --suite MitosGateTest.Suite.RunBoundary`); scorer unchanged (`lake --dir eval/score exe mitos-score <fixture>` over every `eval/fixtures/*/`, as the eval lane's `scorecard` step runs it, prints the same report at the head as at the base); the graph (exit criterion 3, three runs, see `Done when`); evidence (`run/check-evidence.sh run/repos.tsv <clones> <out>/graph.json` prints 0 mismatches); compiled code and axioms (the grep and the `#print axioms` run of `threat_model`, items 20 and *Compiled code*, at the head, their output in the PR body); shellcheck (`shellcheck run/check-evidence.sh`); run-log (`lake exe mitos-gate runlog --head ops/runs`); plan-tasks (`.claude/scripts/plan-tasks.test.sh`)
budget: 10 iterations · 10h wall · 3M tokens
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context
- Plan row P3-007 in `plan/phase-3.md`, issue #668. Class A: an agent merges it (no owner-kept path).
- Its prerequisites are merged: P3-001 (#662, CI and `run/`), P3-004 (#665, `Mitos.Run`: `admit`, `graph`, `EveryEdgeEvidenced`, `Proofs.graph_evidenced_impl`), P3-005 (#666, `mitos-gate extract run` and `extract select`, `tasks/P3-005-worker.md`), #1018 (`mitos-gate run-boundary`, `gate/MitosGate/RunBoundary.lean`) and #933 (`run/`'s `lake test` driver). P3-006 (#667, gate 7, PR #1093) is merged too: it runs each corpus case through the same worker.
- #1034, item 4: P3-004's deferrals to this row. `deferrals:` answers each one.
- Exit criterion 3 (`plan/phase-3.md`, Exit criteria) and the Deferred entry "The resolver at scale".
- Design status: build depth. One design, no arena: the Architect that wrote it had no tool to spawn agents (see `Design`, Defaults, D12). An independent attack pass by an agent that did not write it has since run: 8 blocking findings, which the *Attack pass* section below folds in (marked *amended* where they change the text), and 14 minor ones (see that section). The amended statements and fixtures were not in the type-checked sketch: the builder proves them, and marks each *new* below.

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
- `run/check-evidence.sh <repos.tsv> <clones-dir> <graph.json>`: bash, git, jq and iconv, no Lean. Exit 0 when it read at least one fact and found no mismatch, 1 otherwise, 2 on bad arguments. *Amended* (finding 8): it compares bytes, never shell strings. For each fact it (1) checks `rev` equals the commit of `repos.tsv`'s row for `repo` and that `<rev>:<path>` is a blob (`git cat-file -e`), (2) writes the blob to a temporary file and refuses it unless `iconv -f UTF-8 -t UTF-8` accepts it (the runner reads only UTF-8 blobs; `jq` would otherwise turn bad bytes into U+FFFD), (3) writes the span's text, `tail -c +<start + 1> | head -c <len>` over the blob (`span` counts UTF-8 bytes, as core's `Span.text` does through `splitBytes`), and the fact's `ident.key` (`jq -j`) each to a file, and (4) compares them with `cmp -s`. Command substitution (`$(...)`) is never used on a blob, a span or a key, because it drops trailing newlines and NUL bytes, which is how a key trimmed by one byte could pass; a span or key with a NUL byte, and a span running past the end of the blob (`start + len` past the byte count) are mismatches. It then checks that the number of facts compared equals `jq '.facts | length'` and that every `edges[].chain` requirement and provision is a fact `id` of the file, and that each count line of `graph.md` (when it sits beside `graph.json`) equals the length of the array `graph.json` holds under that name. A fact that lacks a field, or has one of the wrong type, is a mismatch, not a skip.

### The phases of a run (`MitosRun.Cli.graphPhases`)

1. Read `--repos` (`readRepos`), `--pinned`'s `pins.tsv` (`readPins`) joined to the repositories by URL (`pinJoin`: same commit, same licence), and `--expect` (`readPairs`). Refuse an existing `--out`, then create it.
2. List the plugins with a record in `<workspace>/accepted/`, by file stem, each a plain identifier (the rule of `Accept.validIdent`), in byte order.
3. Fetch each repository into the bare clone `<clones>/<name>.git`: reuse it when it already holds the commit, else `git fetch --depth 1 --no-tags <url> <commit>` and `update-ref refs/mitos/pin`. List its tree with `git ls-tree -r -z --full-tree <commit>` (`parseTree`). Every git call runs with no system or global configuration, no hooks and no prompt (`gitBytes`).
4. The distinct askable paths of all trees (no tab, no newline), sorted; the others are skipped as `unaskable`.
5. For each plugin: `extract select --workspace W --plugin P -- <paths>` over chunks of at most `argBudget` (1 MiB) of arguments (`chunks`), each answer read by `parseSelect`. For each tree entry whose path the plugin's model reads: a link or a submodule is skipped; a regular blob is read through one `git cat-file --batch` for each repository, over the blobs any plugin selects (amended, #1161); a blob that is not UTF-8 is skipped; the others are written to `<out>/work/<P>/<n>` and given to `extract run --workspace W --plugin P -- <files>`, in chunks, each output read by `parseRun`. Each file's line is judged by `judgeOne`: status not `ok` ends the file (`FileEnd.ended`), marks that `marksProblem` refuses end it (`FileEnd.refused`), otherwise its marks become readings (`readingsOf`).
6. `build`: one `Run.admit` over all readings (plugins in byte order, then repositories in `repos.tsv` order, then paths in tree order, then marks in the worker's order), one `Impl.resolve`, the evidence `Run.graph (fun _ => res) fs`, which is `Run.graph Impl.resolve (Run.admit rs)` by `rfl`, the refused readings, and the unresolved requirements. P3-004's "calls `Impl.resolve` a second time" is avoided.
7. With `--pinned`: each pinned file's blob at `<commit>:<path>` is compared byte for byte with `cases/<case>` (`checkPins`), and `pinnedPairs` gives the repository pairs of the edges whose requirement and provision both sit in pinned files. With `--expect`, `pairsDiff` compares them.
8. Write `graph.json` (`GraphJson.ofReport`, derived `ToJson` instances, `compress`, one line) and `graph.md` (`renderMd`). Remove `<out>/work`. Phase timings go to standard error only, so two runs on the same inputs write byte-identical `graph.json`.

modules:
- `run/MitosRun.lean`: the library root, imports only. ~10 lines.
- `run/MitosRun/Tables.lean`: the table files (`run/repos.tsv`, a corpus's `pins.tsv`, `run/pinned-pairs.tsv`), the cell validators (`validName`, `validOid`, `validUrl`, `validLicence`) and the join of pins to repositories. ~360 lines, of which ~170 are `table`, `render`, `sep_not_mem_split` and `table_eq_ok_iff` with its lemmas copied from `gate/MitosGate/Corpus.lean` and `gate/MitosGate/Base/Text.lean`, because `run/` may require only `mitos-core` (`RunBoundary`). Layout: the table section of `gate/MitosGate/Corpus.lean`. *Since #1118*: the copy is gone; both import `MitosTable` (`core/MitosTable.lean`, a library of core's package outside the spec).
- `run/MitosRun/Git.lean`: git as a program: `TreeEntry` and its parser, `gitBytes`, `fetch`, `listTree`, `readBlobs` (amended, #1161: was `readBlob`), `readAt`. ~220 lines. Layout: `gate/MitosGate/Worker.lean` (pure readers first, IO last).
- `run/MitosRun/Extract.lean`: the consumer side of the worker protocol: argument chunks, `extract select` lines, the mark JSON, `extract run` lines, `marksProblem`, and the two calls. ~420 lines. Layout: `gate/MitosGate/Worker.lean`.
- `run/MitosRun/Graph.lean`: readings, the one `admit` and the one `resolve`, refused rows, pinned pairs, and the report and outcome types. ~300 lines. Layout: `core/Mitos/Core/Spec/Run.lean` (definitions, each followed by its theorem).
- `run/MitosRun/Output.lean`: `graph.json` through derived `ToJson`/`FromJson` instances (no hand-written encoder), and `graph.md`. ~170 lines. Layout: `gate/MitosGate/Worker.lean`'s JSON section.
- `run/MitosRun/Cli.lean`: arguments, the phases, `graphMain`. ~320 lines. Layout: the `Args`/`cli` part of `gate/MitosGate/Worker.lean`.
- `run/Main.lean`: `main` calls `MitosRun.graphMain`. ~8 lines.
- `run/repos.tsv`: header `# name<TAB>url<TAB>commit<TAB>licence (SPDX)` and 13 rows: name = the GoMod corpus case, url = its `repository`, commit = its `revision`, licence = its licence (cross-checked by hand with `eval/diff/licences.tsv`; the run-tests lane removes that licence table).
- `run/pinned-pairs.tsv`: header `# requiring<TAB>providing` and exit criterion 3's 20 pairs, by `repos.tsv` names.
- `run/check-evidence.sh`: ~130 lines. Layout: `eval/diff/check-pins.sh` as of 65d43630 (`git show 65d43630:eval/diff/check-pins.sh`), which #1020 replaced with `mitos-diff pins`.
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
def parseTree : String → Except String (List TreeEntry)  -- NUL-terminated entries; a path twice is refused (amended)
structure Listing where entries : List TreeEntry; notUtf8 : Nat
def fetch (clones : System.FilePath) (r : Repo) : IO (Except String System.FilePath)
def listTree (dir : System.FilePath) (r : Repo) : IO (Except String Listing)
def readBlobs (dir : System.FilePath) (oids : List String) : IO (Except String (List ByteArray))  -- amended, #1161: one `git cat-file --batch`, read by `parseBatch`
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
inductive Cmd | select | run
inductive Called | ok (out : String) | refused (why : String) | unexpected (code : UInt32)
def calledOfExit (cmd : Cmd) (code : UInt32) (out err : String) : Called   -- pure (amended)
  -- select: 0 → ok, 2 → refused; run: 0 or 1 → ok, 2 → refused; every other code → unexpected
def select (gate : String) (ws root : System.FilePath) (plugin : String) (paths : List String) : IO Called
def extractRun (gate : String) (ws root : System.FilePath) (plugin : String) (files : List String) : IO Called
def settle (plugin : String) (srcs : List Source) (c : Called) :
    Except String (List (FileRow × Option (Source × List Run.Mark)))   -- the pure step after a worker call (new)
def selectStep (plugin : String) (asked : List String) (c : Called) : Except String (List String)   -- (new)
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
structure Gathered where   -- (new) everything the IO phases produce, nothing derived
  repos : List Repo; plugins : List String
  judged : List (FileRow × Option (Source × List Run.Mark))   -- plugins, repositories, paths, in run order
  skipped : List SkipRow; notUtf8Paths : Nat; pins : List PinRow; expected : Option (List (String × String))
  pinned : List Pinned
def readingsAll (g : Gathered) : List Run.Reading   -- `readingsOf` over each plugin's judged files, plugins in order
def assemble (g : Gathered) : Report                 -- pure; `graphPhases` is `gather` then `assemble`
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
def mdLines (r : Report) : List String  -- (new) renderMd r = String.join (mdLines r |>.map (· ++ "\n"))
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
- Tables, validators (*new*, 5 of the attack pass): `validName_iff : validName s = true ↔ s ≠ "" ∧ s.length ≤ 64 ∧ (∀ c ∈ s.toList, c.isAlphanum ∧ c.isAscii ∨ c = '-' ∨ c = '_') ∧ s.front.isAlphanum`, so `.`, `..`, `a/b`, `-x` and a name with a space or control character are refused, and so is a name longer than 64; `validOid_iff : validOid s = true ↔ s.length = 40 ∧ ∀ c ∈ s.toList, c.isDigit ∨ ('a' ≤ c ∧ c ≤ 'f')` (lower-case hex only; a 39-digit, 41-digit, upper-case or short id is refused); `validUrl_iff : validUrl s = true ↔ (s.startsWith "https://" ∨ s.startsWith "file:///") ∧ (∀ c ∈ s.toList, 0x21 ≤ c.toNat ∧ c.toNat ≤ 0x7e) ∧ s.length ≤ 2048` (no `ext::`, `ssh://`, `-`-leading option or whitespace); `validLicence_iff` (an SPDX id: `[A-Za-z0-9.+-]+` with a leading alphanumeric, at most 64). A fixture per refused class in `Suite.Readers`; each `_iff` is proved by `simp`/`decide` over `String.toList`, with `List.all_eq_true` and `List.mem_iff_get`-style library lemmas, not by `native_decide`.
- Tables: `Repo.ofCells_eq_ok_iff : Repo.ofCells cs = .ok r ↔ cs = r.cells ∧ r.Valid`; `Pin.ofCells_eq_ok_iff` (same shape); `table_eq_ok_iff (hh : '\n' ∉ header.toList) (hn : 0 < n) : table header n text = .ok rows ↔ text = render header rows ∧ rows.Nodup ∧ ∀ r ∈ rows, r.length = n ∧ ∀ c ∈ r, '\t' ∉ c.toList ∧ '\n' ∉ c.toList` (gate 7's, copied); `joinPin_eq_ok_iff : joinPin repos p = .ok q ↔ repos.find? (·.url == p.repository) = some q.repo ∧ q.repo.commit = p.revision ∧ q.repo.licence = p.licence ∧ q.case = p.case ∧ q.path = p.path`; `pinJoin_eq_ok_iff : pinJoin repos pins = .ok qs ↔ List.Forall₂ (fun p q => joinPin repos p = .ok q) pins qs`; *open* `readRepos_eq_ok_iff : readRepos text = .ok rs ↔ text = render reposHeader (rs.map Repo.cells) ∧ (∀ r ∈ rs, r.Valid) ∧ (rs.map (·.name)).Nodup ∧ (rs.map (·.url)).Nodup` (the sketch proves →); *open* `readPins_eq_ok_iff : readPins text = .ok ps ↔ text = render pinsHeader (ps.map Pin.cells) ∧ (ps.map Pin.cells).Nodup ∧ ∀ p ∈ ps, p.Valid ∧ CleanCells p.cells` (→ proved), where `CleanCells cs := ∀ c ∈ cs, '\t' ∉ c.toList ∧ '\n' ∉ c.toList`; *open* `readPairs_eq_ok_iff : readPairs text = .ok ps ↔ text = render pairsHeader (ps.map fun p => [p.1, p.2]) ∧ ps.Nodup ∧ ∀ p ∈ ps, validName p.1 = true ∧ validName p.2 = true`.
- Git: *open* `TreeEntry.ofLine_eq_ok_iff : TreeEntry.ofLine s = .ok e ↔ s = e.line ∧ e.Valid` (→ proved); *open*, *amended* `parseTree_eq_ok_iff : parseTree out = .ok es ↔ out = String.join (es.map (·.line ++ "\x00")) ∧ (∀ e ∈ es, e.Valid ∧ '\x00' ∉ e.path.toList) ∧ (es.map (·.path)).Nodup` (→ proved without the NUL and `Nodup` clauses). The `Nodup` clause is attack-pass finding 1: `git ls-tree` prints a crafted tree's duplicate entry twice, and the runner would read one path twice and admit its marks twice, so a tree with a path twice makes `parseTree` refuse and the run exit 2 (`Listing` carries only parsed entries). `git fsck` rejects such trees, but a fetch with `transfer.fsckObjects` unset does not, so the refusal is the runner's own. *New* `parseTree_paths_nodup : parseTree out = .ok es → (es.map (·.path)).Nodup`, used by `nodup_readingsOf`'s hypothesis on the file list (`hf`) so that this hypothesis is a consequence of the listing, not an assumption.
- Extract, exit codes (*new*, finding 2): `calledOfExit_eq_ok_iff : calledOfExit cmd code out err = .ok o ↔ o = out ∧ (code = 0 ∨ cmd = .run ∧ code = 1)`; `calledOfExit_eq_refused_iff : calledOfExit cmd code out err = .refused w ↔ code = 2 ∧ w = err`; `calledOfExit_eq_unexpected_iff : calledOfExit cmd code out err = .unexpected c ↔ c = code ∧ code ∉ [0, 1, 2]` for `run` (`code ∉ [0, 2]` for `select`). So 137 (killed: out of memory or `timeout -s KILL`), 124, 126, 127, 139 and a signal's `128 + n` are never `ok`: `settle` and `selectStep` turn `unexpected` into an aborting error naming the plugin and the code (exit 2 of `mitos-run`). *New* `runExit_consistent : parseRun files out = .ok rans → (code = 0 ↔ ∀ r ∈ rans, r.status = "ok")` for `code ∈ [0, 1]`: the worker's exit 0 means every line ended `ok` and 1 means one did not (`runCommand`), and `settle` refuses a run whose exit code and lines disagree (a truncated output cannot pass as clean). A worker killed after it printed some lines exits non-zero with fewer lines than files, which `parseRun_files` already refuses; the new theorem closes the case of all lines printed and exit 137.
- Extract, scope and kind tags (*new*, finding 6): `FactKind.tag`, `Scope.tag`, `Identity.kindTag` and their inverses `ofTag` are one table each, `Tag.table : List (String × α)` with `Tag.table_complete : ∀ x, ∃ s, (s, x) ∈ Tag.table` (by `cases x`, so a new constructor breaks the build), `Tag.table_nodup_keys`, and `ofTag_eq_some_iff : ofTag s = some x ↔ (s, x) ∈ Tag.table`. `parseMark_markJson` stays, and *new* `parseMark_eq_ok_iff : parseMark j = .ok m ↔ j.getObjValAs? String "kind" = .ok m.kind.tag ∧ j.getObjValAs? String "identKind" = .ok m.identKind.tag ∧ j.getObjValAs? Nat "start" = .ok m.span.start ∧ j.getObjValAs? Nat "len" = .ok m.span.len ∧ j.getObjValAs? String "scope" = .ok m.scope.tag ∧ m.TargetRead j`, where `Mark.TargetRead j` says that a `binds t` mark's `target` field is `t` and any other kind has no `target` field or a `null` one: each field is read through its tag table, so a round trip alone cannot hide a swapped tag, because the table is also pinned to the worker's printed strings by a golden test: `Suite.Readers` lists, for every constructor, the string `WorkerMain.markJson` prints, copied from `gate/MitosGate/Worker.lean` and checked against a real worker line in `fixture-graph`.
- Extract, the pure step (*new*, finding 3): `settle_files : settle plugin srcs c = .ok rows → rows.map (fun r => (r.1.repo, r.1.path)) = srcs.map (fun s => (s.repo.name, s.path))` (one row per source, in order, no file lost); `settle_eq_ok_iff : settle plugin srcs c = .ok rows ↔ ∃ out rans, c = .ok out ∧ parseRun (srcs.map workName) out = .ok rans ∧ exitConsistent rans ∧ rows = List.zipWith (fun s r => judgeOne plugin s r) srcs rans`; `settle_refused : c = .refused w → ∃ e, settle plugin srcs c = .error e ∧ e.startsWith s!"plugin {plugin}: extract run: "`; `settle_unexpected` (same for `.unexpected`); `selectStep_eq_ok_iff` (the `parseSelect_eq_ok_iff` form with `c = .ok out`). Together with `judgeOne_snd_eq_some_iff` this pins everything between the worker's exit and `Report`.
- Extract: `chunks_flatten : (chunks budget cost xs).flatten = xs`; `chunks_bound : ∀ c ∈ chunks budget cost xs, c ≠ [] ∧ ((c.map cost).sum ≤ budget ∨ c.length = 1)`; *open* `parseSelect_eq_ok_iff (hp : askable plugin = true) : parseSelect plugin asked out = .ok sel ↔ out = String.join (sel.map (selectLine plugin)) ∧ sel.Sublist asked ∧ ∀ p ∈ sel, askable p = true` (→ proved without the last clause); `parseMark_markJson : parseMark (markJson m) = .ok m`; `parseRun_files : parseRun files out = .ok rans → rans.map (·.file) = files`; `marksProblem_eq_none_iff : marksProblem ms = none ↔ ms.length ≤ maxMarks ∧ (∀ m ∈ ms, ∀ t, m.kind ≠ .binds t) ∧ ms.Nodup ∧ ms.Pairwise (fun a b => a.span.start ≤ b.span.start)`; `anchored_marks_pass (hx : Anchored x) (s : String) (hb : ∀ f ∈ x.run s, ∀ t, f.kind ≠ .binds t) (hn : (x.run s).length ≤ maxMarks) : marksProblem ((x.run s).map markOf) = none`: an honest plugin, whose term is `Anchored`, is never refused for a repeated or out-of-order mark.
- Graph: `mem_readingsOf : r ∈ readingsOf plugin fs ↔ ∃ f ms, (f, ms) ∈ fs ∧ ∃ m ∈ ms, r = reading plugin f m`; `nodup_readingsOf (hf : (fs.map fun x => (x.1.repo.name, x.1.path)).Nodup) (hm : ∀ x ∈ fs, x.2.Nodup) : (readingsOf plugin fs).Nodup`; `mem_refusedIds : i ∈ refusedIds rs ↔ i < rs.length ∧ i ∉ (Run.admit rs).map (·.id)`; `build_facts : (build rs).facts = Run.admit rs`; `build_refused : (build rs).refused.map (·.id) = refusedIds rs`; `build_evidence : (build rs).evidence = Run.graph Impl.resolve (Run.admit rs)` (`rfl`); `build_evidenced : Run.EveryEdgeEvidenced rs (build rs).facts (build rs).evidence` (`Proofs.graph_evidenced_impl`); `build_edges : (build rs).evidence.map (·.edge) = (Impl.resolve (Run.admit rs)).edges` (`Proofs.graph_keeps_edges_impl`); `build_unresolved : (build rs).unresolved = (Impl.resolve (Run.admit rs)).unresolved`; `mem_pinnedPairs : p ∈ pinnedPairs pins ev ↔ ∃ x ∈ ev, pinnedFact pins x.chain.requirement = true ∧ pinnedFact pins x.chain.provision = true ∧ (x.edge.requiringRepo, x.edge.providingRepo) = p`; `nodup_pinnedPairs`; `pairsDiff_eq_nil_iff : pairsDiff want got = ([], []) ↔ ∀ p, p ∈ want ↔ p ∈ got`; `Report.clean_iff : r.clean = true ↔ (∀ f ∈ r.files, ∃ n, f.ends = .read n) ∧ r.graph.refused = [] ∧ (∀ p ∈ r.pins, p.same = true) ∧ ∀ want, r.expected = some want → ∀ p, p ∈ want ↔ p ∈ r.pairs`; `Outcome.exitCode_eq_zero_iff : o.exitCode = 0 ↔ ∃ r, o = .finished r ∧ r.clean = true`; `Outcome.exitCode_eq_two_iff : o.exitCode = 2 ↔ ∃ why, o = .aborted why`.
- Graph, the assembly (*new*, finding 3): `assemble_graph : (assemble g).graph = build (readingsAll g)`; `assemble_files : (assemble g).files = g.judged.map (·.1)`; `mem_readingsAll : r ∈ readingsAll g ↔ ∃ fr src ms, (fr, some (src, ms)) ∈ g.judged ∧ ∃ m ∈ ms, r = reading fr.plugin src m`; `assemble_readings : (assemble g).readings = (readingsAll g).length`; `assemble_pairs : (assemble g).pairs = pinnedPairs g.pinned (assemble g).graph.evidence`; `assemble_clean_iff : (assemble g).clean = true ↔ (∀ fr ∈ g.judged.map (·.1), ∃ n, fr.ends = .read n) ∧ (build (readingsAll g)).refused = [] ∧ (∀ p ∈ g.pins, p.same = true) ∧ ∀ want, g.expected = some want → ∀ p, p ∈ want ↔ p ∈ (assemble g).pairs` (`Report.clean_iff` through `assemble_graph` and `assemble_files`), so a mutation of `assemble` that drops a refused file, a refused reading or a pin row turns a theorem red. `graphPhases` is then `gather` (IO) followed by `assemble`, with no logic of its own.
- Output, `graph.md` (*new*, finding 4): `mdLines` is a list of lines, each built from `shown` names and `Nat.repr` numbers only; `renderMd_eq : renderMd r = String.join ((mdLines r).map (· ++ "\n"))`; `renderMd_ascii : ∀ c ∈ (renderMd r).toList, c = '\n' ∨ (0x20 ≤ c.toNat ∧ c.toNat ≤ 0x7e)`; `renderMd_no_markup : ∀ l ∈ mdLines r, ¬ (l.contains '`' ∨ l.contains '<' ∨ l.contains '[' ∨ l.contains '|')` after the fixed table template, whose own `|` and `#` are the closed list of `mdTemplate`; `mdLines_counts`: `mdLines r` holds the line `facts: <n>` with `n = r.graph.facts.length`, and likewise `readings`, `refused`, `edges`, `unresolved`, `files`, `skipped` and `notUtf8` with the length (or value) of the field `graph.json` prints under that name. The golden file for the fixture run pins every other byte (`fixture-md`).
- Output: `shown_safe : validName (shown s) = true ∨ shown s = "(not a name)"`.
- Cli: `judgeOne_fst_ends : (judgeOne plugin src r).1.ends = (if r.status ≠ "ok" then .ended r.status else match marksProblem r.marks with | some p => .refused p | none => .read r.marks.length)` (*new*; the row is the verdict, so `Report.clean_iff` reads the file's true end); `judgeOne_snd_eq_some_iff : (judgeOne plugin src r).2 = some (src', ms) ↔ src' = src ∧ ms = r.marks ∧ r.status = "ok" ∧ marksProblem r.marks = none`.
- Score: `ingest_eq_ok_iff : ingest files = .ok fs ↔ (∀ c ∈ claims files, anchoredAt c = true) ∧ fs = Run.admit ((claims files).map toReading)`; `ingest_eq_ok_located : ingest files = .ok fs → fs = (claims files).zipIdx.map located` (today's loop's result, so the scorecard does not move), through `admit_anchored : (∀ c ∈ cs, anchoredAt c = true) → Run.admit (cs.map toReading) = cs.zipIdx.map located`.

reuse (closed; the builder checks each off):
- core: `Mitos.Run.{Mark, Reading, admit, Evidence, graph, EveryEdgeEvidenced, admit_accounts}`, `Mitos.Proofs.{graph_evidenced_impl, graph_keeps_edges_impl}`, `Mitos.Impl.resolve` with its `edges` and `unresolved`, `Mitos.{Located, Fact, FactKind, Identity, Span, Span.text, Scope, Assumption, Edge, RepoKey, Chain, Derivation, Status, Extractor, Anchored}`.
- Lean core and Std: `Lean.Json` (`parse`, `compress`, `mkObj`, `getObjVal?`, `getObjValAs?`, `getArr?`), the `ToJson`/`FromJson` deriving handlers, `List.mergeSort`, `List.splitOn`, `List.zipIdx_map`, `List.fst_mem_of_mem_zipIdx`, `List.mk_mem_zipIdx_iff_getElem?`, `List.filterMap_eq_map`, `List.filterMap_map`, `List.map_filterMap`, `List.filterMap_congr`, `List.filterMap_some`, `List.find?_some`, `List.mem_of_find?_eq_some`, `List.find?_eq_none`, `List.isSublist_iff_sublist`, `List.Forall₂`, `List.pairwise_map`, `String.ofList_toList`, `String.fromUTF8?`, `ExceptT`, `IO.Process.spawn`, `IO.FS.{readFile, readBinFile, writeFile, writeBinFile, createDirAll, removeDirAll}`, `Std.HashSet` for a plugin's selected paths (the sketch's `List.contains` is quadratic over ~10⁵ paths).
- Mathlib (through core's packages; `run/` adds no `[[require]]`): `List.dedup`, `List.mem_dedup`, `List.nodup_dedup` (`Mathlib.Data.List.Dedup`), `List.Nodup.map_on`, `List.Nodup.map`, `List.nodup_flatMap` (`Mathlib.Data.List.Nodup`).
- Copied, since `run/` cannot import `gate/`: `MitosGate.Base.Text.{splitStr, sep_not_mem_split}`, `MitosGate.Corpus.{table, render, table_eq_ok_iff}` with its eight lemmas (`not_mem_intercalate` to `toList_render`) (*since #1118* shared as `MitosTable`, not copied), and the mark format of `WorkerMain.markJson` (`gate/MitosGate/Worker.lean`), pinned by `parseMark_markJson` and by `Suite.Graph` running the real worker.
- The sketch's own `mapM_ofCells` and `mem_of_mapM_ok` (an `Except`-`mapM` result is its inputs' results): the builder uses a library lemma instead if one exists, and keeps them otherwise.

fixtures:
- `Suite.Graph` builds, under a temporary directory, two git repositories with a fixed author, committer and date, so their commits are fixed: `web` (a `go.mod` with `module example.com/web`, a require of `example.com/sdk` and one of `example.com/gone`; a `.toy` file that `ToyRequire` reads; a symbolic link `link.toy`; a `bad.toy` whose bytes are not UTF-8; a path holding a tab, `a<TAB>b.toy`; a submodule entry added with `git update-index --cacheinfo 160000,...`) and `sdk` (a `go.mod` with `module example.com/sdk`). Their `repos.tsv` uses `file://` URLs. A fixture corpus folder pins both `go.mod` files, its `cases/` byte-equal to them; an expect file says `web<TAB>sdk`. Each case calls `MitosRun.graphMain` in process (its streams captured, as `gate-test`'s suites do) with `--workspace examples/acme`, `--mitos-root <root>` and `--gate <root>/.lake/build/bin/mitos-gate`, where `<root>` is found by walking up from the working directory to the folder that holds `run/lakefile.toml`. Cases:
  1. `fixture-graph`: exit 0; `graph.json` reads back through `FromJson GraphJson`; its facts are the expected list (kind, identity, path and repository of each); its edges are exactly `web → sdk`; the `gone` requirement is in `unresolved`; `pinnedPairs = [("web", "sdk")]`; `skipped` holds `link.toy` (link), `bad.toy` (notUtf8), the tab path (unaskable) and the submodule; every fact's `rev` is its repository's commit.
  2. `fixture-evidence`: `run/check-evidence.sh` exits 0 on case 1's output and reports a span count equal to the number of facts read.
  3. `evidence-key-changed`, `evidence-rev-changed`, `evidence-span-moved`, `evidence-no-facts`: a copy of `graph.json` with one fact's key changed, one fact's `rev` changed, one span's `start` moved by one, or with no facts: `check-evidence.sh` exits 1 for each. *Amended*, finding 8: `evidence-key-trimmed` (one fact's key one character shorter, `len` unchanged), `evidence-key-trailing-newline` (a fixture file whose span ends with a newline, and its fact's key with that newline removed: the case that `$(...)` accepts), `evidence-len-changed` (`len` one more or one less), `evidence-span-past-end` (`start` beyond the blob), `evidence-path-missing` (a path the commit does not hold), `evidence-count-differs` (an edge's chain naming an id no fact has), `evidence-md-count` (a count line of `graph.md` changed), `evidence-not-utf8` (a fact whose path is the blob that is not UTF-8): each exits 1.
  4. `plugin-byte-changed`: a copy of `examples/acme` (no `.lake`) with one byte appended to `Plugins/GoMod.lean`: exit 2, the message names `GoMod`, and no `graph.json` is written.
  5. `pin-differs`: the fixture corpus with one byte changed in `cases/sdk`: exit 1, the `sdk` pin row has `same = false`, and `graph.json` is written.
  6. `expect-differs`: an expect file saying `sdk<TAB>web`: exit 1.
  7. `out-exists`: `--out` an existing folder: exit 2, and the folder is unchanged.
  8. `bad-repos-row`: a `repos.tsv` with a 39-digit commit, then one with a name `../x`: exit 2 each.
  9. `rerun-same-bytes`: a second run with the same `--clones` and a new `--out` writes a byte-identical `graph.json` and runs no `git fetch` (its standard error says each clone was reused).
  10. *Amended*, finding 1: `dup-path-tree`: a third repository whose tree object holds one path twice (written with `git hash-object -t tree -w --literally`, with two different blob ids), listed in a `repos.tsv`: exit 2, the message names the repository and `parseTree`, and no `graph.json` is written.
  11. *Amended*, finding 2: `worker-killed`: `--gate` a script that prints, for every file, a line with status `ok` and no marks, then exits 137: exit 2, the message names the plugin and `137`, no `graph.json`; the same script exiting 1 with all lines `ok`: exit 2 (code and lines disagree); the same script exiting 0 with one line not `ok`: exit 2 (likewise).
  12. *Amended*, finding 4: `fixture-md`: `graph.md` of case 1 equals a golden file of the suite byte for byte, and each count in it equals the same count read from `graph.json`.
- `Suite.Repos` (offline): `repos-cover-corpus`: `run/repos.tsv` passes `readRepos`, has 13 rows, and `pinJoin` joins every pin of `examples/acme/Models/GoMod/Corpus/pins.tsv` with name = case; `pairs-file`: `run/pinned-pairs.tsv` passes `readPairs`, its 20 pairs equal the list of exit criterion 3, written in the suite, and each name is a `repos.tsv` name.
- `Suite.Readers` (pure, at run time): tree lines (a file, an executable, a link, a submodule; a path with a tab after the first; an upper-case object id, a `tree` entry (`040000`) and a missing final NUL refused); select output (the asked lines in order accepted; a line for another plugin, a path not asked, a path twice, a reordered answer and a missing final newline refused); marks (`markJson` read back for each kind and scope; an unknown kind, an unknown scope, a negative or fractional `start`, a missing field, `binds` with no target and `requires` with a target refused; an extra field ignored); `extract run` output (a status other than `ok` with marks refused; lines naming other files or another order refused); `marksProblem` (10,000 marks pass and 10,001 are `tooMany`; one `binds`; a repeat; an out-of-order pair); `chunks` (a path longer than the budget is a chunk of one; the empty list); `Repo` and `Pin` rows (each validator's refusal); `parseArgs` (an unknown flag, a flag twice, a flag with no value, no `--repos`, no `graph`). *Amended*: a tree with a path twice (equal and different oids), and with a path that is another's prefix (accepted); `calledOfExit` over the codes 0, 1, 2, 3, 124, 126, 127, 137, 139 and 255 for each command; `settle` and `selectStep` over canned `Called` values (exit 137 with every line `ok`, exit 1 with every line `ok`, exit 0 with a line not `ok`, a line for another file, `refused`, `unexpected`); `assemble` over a small canned `Gathered` (a refused file, a refused reading and a pin that differs each make `clean` false; the same input without them makes it true; the readings are in plugin, repository, path, mark order); `mdLines` and `renderMd` over a canned `Report` whose names include a `(not a name)` and whose counts are all different numbers; each validator's refusal by class (`validName`: empty, `.`, `..`, `a/b`, `-x`, a space, a NUL, 65 characters, a non-ASCII letter; `validOid`: 39, 41, upper case, `g`, a branch name; `validUrl`: `http://`, `ssh://`, `ext::`, `-u`, a space, a newline, `file://relative`); the tag tables, with the string `WorkerMain.markJson` prints for every kind and scope.
- Sketch-only `#guard`s already pin `table` (seven cases) and `parseArgs` (six cases), and a `decide` example pins `validName` on nine names.

threat_model: closed; the design PR states it, and the build PR's body repeats it before its first review.
  In scope (threat: function, the statement that characterizes it; what pins it):
  1. A table file that is not its rows (bad header, missing final newline, wrong cell count, a row twice, a stray tab or newline): `table`, `table_eq_ok_iff`; `readRepos`, `readPins`, `readPairs`, their *open* `_eq_ok_iff`; `Repo.ofCells_eq_ok_iff`, `Pin.ofCells_eq_ok_iff`; `Suite.Readers`, `Suite.Repos`.
  2. A repository row whose name leaves the clones folder or whose pin can move (a branch, a tag, a short id), or a URL git would run a helper for: `validName`, `validOid`, `validUrl`, `validLicence`, each with its `_iff` (*amended*, finding 5), through `Repo.Valid` and `readRepos_eq_ok_iff`; `Suite.Readers`' per-class refusals; `bad-repos-row`.
  3. A corpus pin that disagrees with `repos.tsv` on URL, commit or licence: `joinPin_eq_ok_iff`, `pinJoin_eq_ok_iff`; `Suite.Repos`. A pinned file whose blob is not its case: `checkPins` (IO), its row's `same`, `Report.clean_iff`; `pin-differs`.
  4. A tree listing read wrong (an entry merged, split, or with another mode, id or path), or a path listed twice by a crafted tree (*amended*, finding 1): `TreeEntry.ofLine`, `parseTree`, their *open* iffs with the `Nodup` clause, `parseTree_paths_nodup`; `Suite.Readers`, `dup-path-tree`.
  5. An `extract select` answer that names a path not asked, a path twice, another order or another plugin: `parseSelect`, *open* `parseSelect_eq_ok_iff`; `Suite.Readers`.
  6. A path dropped or doubled by chunking, or an argument list past the system's limit: `chunks`, `chunks_flatten`, `chunks_bound`.
  7. `extract run` lines that name other files, another order, or a status other than `ok` with marks: `parseRun`, `parseRun_files`, `parseRan`'s check; `Suite.Readers`. A worker call whose exit code is not the protocol's (killed, out of memory, `timeout`, a missing binary) or disagrees with its lines (*amended*, finding 2): `calledOfExit`, its three `_iff`s, `runExit_consistent`, `settle`; `worker-killed`.
  8. A mark read wrong, a scope, kind or identity-kind tag swapped (*amended*, finding 6): `parseMark`, `parseMark_markJson` (every mark the worker prints reads back as itself), `parseMark_eq_ok_iff`, the tag tables and `Tag.table_complete`; the golden tag strings of `Suite.Readers`, `fixture-graph`.
  9. Marks that are `binds`, repeated, out of order or too many (#1034, item 4): `marksProblem`, `marksProblem_eq_none_iff`; `anchored_marks_pass` shows the honest case passes; `Suite.Readers`.
  10. A file whose worker ended badly or whose marks were refused vanishing from the result, or the wiring between the worker call and the report dropping, reordering or duplicating a file (*amended*, finding 3): `judgeOne`, `judgeOne_fst_ends`, `judgeOne_snd_eq_some_iff`; `settle`, `settle_files`, `settle_eq_ok_iff`; `assemble`, `assemble_files`, `assemble_clean_iff`; `Report.clean`, `Report.clean_iff`; `Outcome.exitCode_eq_zero_iff`.
  11. A reading with another repository, commit, path, text or origin than its file, or a reading twice (#1034, item 4): `reading`, `readingsOf`, `mem_readingsOf`, `nodup_readingsOf` (each file once per plugin, its marks `Nodup`).
  12. A fact not read from its reading, or with a key that is not its span's text: `build`, `build_facts`, and core's `admit_admitted`.
  13. A refused reading vanishing (#1034, item 4): `refusedIds`, `mem_refusedIds`, `build_refused`; `Report.clean_iff`.
  14. An edge without its chain, or an edge added or dropped against `Impl.resolve`: `build_evidence`, `build_evidenced`, `build_edges`, `build_unresolved` (one call of `Impl.resolve`).
  15. A plugin whose record is not the one recomputed, such as one byte changed: `extract`'s exit 2 (P3-005), which `select` and `extractRun` return as `Called.refused`, which aborts the run: `Outcome.exitCode_eq_two_iff`; `plugin-byte-changed`.
  16. Pinned pairs that are not exit criterion 3's: `pinnedPairs`, `mem_pinnedPairs`, `nodup_pinnedPairs`, `pairsDiff`, `pairsDiff_eq_nil_iff`; `pairs-file`, `expect-differs`.
  17. Text from a repository reaching `graph.md` (Markdown or terminal control in a path or key): `renderMd` prints only numbers and names through `shown`, `shown_safe`; keys and paths are only in `graph.json`, as JSON strings. *Amended*, finding 4: `renderMd` itself is pinned by `renderMd_eq`, `renderMd_ascii`, `renderMd_no_markup`, `mdLines_counts` and the golden `fixture-md`, so the file the owner reads is not unpinned; its counts are re-read by `check-evidence.sh`.
  18. A fact in `graph.json` that git does not hold at its commit, whatever the Lean code did, including a key that is the span's text with trailing bytes (a newline, a NUL) or characters removed (*amended*, finding 8): `run/check-evidence.sh` (no Lean, byte compare through files with `cmp -s`); `fixture-evidence` and the tampered cases of case 3.
  19. `Score.ingest` changing the scorecard, or dropping its refusal of a fact whose key is not its span's text: `ingest_eq_ok_iff`, `ingest_eq_ok_located`; the scorecard step at the head.
  20. *New*, finding 7: a theorem that depends on an axiom outside the standard three, or on code the kernel did not check: the PR owner runs `#print axioms` over every name of `statements:` and over `Score.ingest_eq_ok_iff` and `Score.ingest_eq_ok_located` (a scratch file, not committed), which must list only `propext`, `Classical.choice` and `Quot.sound`: the output is in the PR body, beside the compiled-code grep below.
  Compiled code (*amended*, finding 7: the first grep was too narrow): a theorem and a `decide` fixture read the kernel definition, not the code Lean compiles. In `run/` and `eval/score/Score.lean`, the PR owner runs, at the head, `grep -nEw 'implemented_by|extern|csimp|export|init|initialize|builtin_initialize|builtin_[a-z_]+|partial|unsafe|opaque|axiom|sorry|admit|native_decide|ofReduceBool|reduceBool|noncomputable|macro|macro_rules|syntax|elab|elab_rules|notation|infix|infixl|infixr|prefix|postfix|declare_[a-z_]+|register_[a-z_]+|run_cmd|run_elab|run_meta|#eval|meta|set_option|attribute|local|scoped|unsafeCast|unsafeBaseIO|unsafeIO|ptrAddrUnsafe|withPtrEq' run/Main.lean run/MitosRun.lean run/MitosRun/*.lean eval/score/Score.lean`, and a second grep for `@\[` that lists every attribute: the closed list that may print is `@[expose] public section`, `@[simp]`, `@[inline]` and `@[reducible]`, each on a line of its own or beside a definition, plus `set_option` of `maxRecDepth` or `maxHeartbeats` with the number, and `IO.Process` in `Git.lean` and `Extract.lean` only (not a word of the first grep). Any other line, or a line of those in a file the diff did not need to touch, fails; the grep's output goes in the PR body. This refuses `implemented_by`, `extern`, `csimp`, `init`, `partial` and `unsafe` bodies, a macro, notation or elaborator that edits the environment or the meaning of a name, and `native_decide` (its axiom is also caught by item 20). Comments avoid those words. `Score.lean`'s existing lines that match are listed in the PR body from the base's grep, so only the diff's new lines count. The `deriving` handlers' code for `ToJson`/`FromJson` is in scope through `check-evidence.sh` and `fixture-graph`'s read-back. In core (`Run.admit`, `Impl.resolve`): P3-004's probe, whose CI step is #1034, item 1 (owner). Backstop for both: `check-evidence.sh` re-reads every fact with git, and `fixture-graph` compares the whole fixture graph.
  Out of scope, each with its reason:
  1. A mark whose kind, identity kind, scope or span the plugin's model does not allow (#1034, item 4): `run/` cannot read a model (`RunBoundary`: `mitos-core` only); gates 2, 3 and 7 judge the plugin, and gate 7 runs its corpus through this same worker. A field in `extract`'s output naming the model's identity kinds would let the runner check them (`gate/`, owner; filed in the follow-up issue).
  2. An empty span: `admit` admits a fact with an empty key, as `Anchored` and gate 7 allow; kept on purpose and counted in `graph.md`.
  3. Two plugins reading one file: two facts with two origins, on purpose.
  4. Completeness of the JSON readers (`parseRan`, `parseRun`, `parseMark` accept every line the worker prints): Lean's `Json` has no parse-print round-trip theorem; a refused line aborts the run (exit 2), so it fails closed, and `fixture-graph` runs the real worker.
  5. The IO functions as theorems (`fetch`, `listTree`, `readBlobs`, `readAt`, `acceptedPlugins`, `select`, `extractRun`, `gather`, `runAll`, `checkPins`, `graphPhases`, `graphRun`, `graphMain`): they are IO; `Suite.Graph` pins them end to end and `check-evidence.sh` checks their output.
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
- D8. The table reader is gate 7's, copied with its proof, since `run/` cannot import `gate/`. *Since #1118*: one copy, `core/MitosTable.lean`, which both import.
- D9. Bare clones fetched at depth 1 by commit and reused when they hold it; `--clones` lets 3 runs share one fetch, and each run reports its fetch time apart.
- D10. `graph.md` prints numbers and names that pass `validName` only.
- D11. Exit codes 0, 1 and 2 as in Usage, so exit 2 always means "nothing judged".
- D12. One design, no arena (the **mitos-architect** skill asks for one Opus and one Sonnet runner): the Architect's session had no Agent tool. The independent attack pass ran afterwards and its 8 blocking findings are folded in by this amendment (D13 to D16); a design that has had no arena and one attack pass is the process's floor, not a second design.
- D13. Finding 1: a tree that lists a path twice is refused (`parseTree`, exit 2), not deduplicated, since two entries mean the repository's tree is not one a normal `git` produced and no choice of the two is the pinned content.
- D14. Finding 2: only the protocol's exit codes pass (`select`: 0, 2; `run`: 0, 1, 2); any other code, such as 137 or 139, aborts with the code in the message (exit 2 of `mitos-run`), and an exit code that disagrees with the lines is refused as well. The runner never turns a worker kill into a skipped file.
- D15. Finding 3: `graphPhases` is `gather` (IO) then `assemble` (pure), and `settle` is the one place a worker's answer becomes file rows, so each has a theorem and a fixture; `graphPhases` itself keeps no decision.
- D16. Findings 4 to 8: `graph.md` is pinned by theorems and a golden file; the four validators have `_iff` theorems; marks' tags are tables with a completeness theorem and golden strings; the compiled-code grep is the wider closed list above, with `#print axioms` over every statement; and `check-evidence.sh` compares bytes through files.

### Attack pass
An independent Sonnet attack pass on the merged design (PR #1105) found 8 blocking and 14 minor findings. Where each blocking one is folded in:

| # | Finding | Folded in |
| --- | --- | --- |
| 1 | a crafted git tree with two entries for one path is read twice | `parseTree_eq_ok_iff`'s `Nodup` clause, `parseTree_paths_nodup`, D13, `dup-path-tree`, threat 4 |
| 2 | worker exit codes such as 137 can pass as success | `Called.unexpected`, `calledOfExit` and its `_iff`s, `runExit_consistent`, D14, `worker-killed`, threat 7 |
| 3 | no pure step between the worker call and the report | `settle`, `selectStep`, `Gathered`, `assemble` and their theorems, D15, threat 10 |
| 4 | `graph.md` unpinned | `mdLines`, `renderMd_eq`, `renderMd_ascii`, `renderMd_no_markup`, `mdLines_counts`, `fixture-md`, threat 17 |
| 5 | URL, oid and name validators have no characterizing theorem | `validName_iff`, `validOid_iff`, `validUrl_iff`, `validLicence_iff`, threat 2 |
| 6 | scope tags only round-trip tested | tag tables, `Tag.table_complete`, `parseMark_eq_ok_iff`, golden tag strings, threat 8 |
| 7 | the axiom and compiled-code grep is too narrow | the wider closed grep, `#print axioms` run, threat 20 |
| 8 | `check-evidence.sh` can accept a byte-trimmed key | byte compare through files with `cmp -s`, five new tampered cases, threat 18 |

The 14 minor findings, each folded in where it costs a line (the others are named as such):

- M1 `Report.clean` was true with no plugin: `clean_iff` also needs `r.plugins ≠ []`; `acceptedPlugins` refuses a missing `<workspace>/accepted/` (exit 2); `parseArgs` refuses `--expect` without `--pinned`. Fixtures in `Suite.Readers`.
- M2 The output writes sit inside `graphRun`, so an IO error is `.aborted` (exit 2), not a bare exception (exit 1): `graph.md` first, then `graph.json` written to `graph.json.tmp` and renamed, so a partial `graph.json` never stays.
- M3 `Score.lean` gets a `#guard` of `ingest` on a fixture whose key differs from its span: `.error` with today's message at the first such fact; `ingest_eq_ok_iff` pins the `.ok` side only, as stated.
- M4 `maxMarks` does not bound `admit`'s cost: a blob over `maxBlobBytes` (1 MiB) is skipped as `Skip.tooLarge` and listed, like the other skips. D4's stated reason (the O(marks × file size) cost) holds only with that cap.
- M5 `askPaths` sorts, then drops adjacent equals (`List.mergeSort`, `List.dedup` is quadratic over ~10⁵ paths); `askPaths_nodup` and `askPaths_mem_iff` are the theorems `parseSelect`'s `asked` relies on.
- M6 CI time: `Suite.Graph` runs the real worker pipeline once (case 1) and a second time for cases 4 and 9; cases 5 and 6 are computed from case 1's `Report` through the pure `pinRows` and `pairsDiff`, and cases 7 and 8 stop before any fetch.
- M7 Fixture 1 adds a path with a `\xff` byte (counted in `notUtf8Paths`) and one with a newline (`unaskable`), and a submodule whose path ends in `.toy` so that it reaches `skipped`.
- M8 Case 2 compares the printed span count with a formula the suite states from `graph.json` as written (facts, plus the chain spans of the edges if the script re-reads them), not with "the facts read".
- M9 `graph.json` records, for each plugin, the `sha256sum` of `accepted/<P>.json` beside its name (`plugins : List (String × String)`), so an output names the record it came from.
- M10 Every error message that interpolates a repository's text (a path, a URL, a key) passes through `shown`, as `graph.md` does.
- M11 `argBudget` is `min 1 MiB (ARG_MAX / 2)` with `ARG_MAX` read from `getconf ARG_MAX`, and 128 KiB if that fails; `chunks_bound` is stated for any budget.
- M12 `check-evidence.sh` maps a `jq` failure on malformed JSON to exit 1, so 2 stays "bad arguments"; case `evidence-bad-json` (not JSON, and JSON with no `facts`) exits 1.
- M13 The compiled-code grep is self-reported: already a deferral to the owner (a CI step beside #1034, item 1). Unchanged.
- M14 `Pin.Valid` is weaker than `Pin.ofCells_eq_ok_iff` suggests: `readPins` does not check the repository, revision and licence cells, and `joinPin` compares them against `repos.tsv` later, so a bad pin fails closed there. The docstring and `Pin.Valid` say so.

### Measures the build reports
Over 3 runs of exit criterion 3's command with one shared `--clones` (the first run fetches, so its fetch time is reported apart): wall time; peak memory, stating the tool and what it measures (GNU `time -v` gives the largest single process's resident set, a cgroup's `memory.peak` the whole tree; the Architect's container had no `/usr/bin/time`); facts, readings, refused readings, edges, unresolved requirements, files read per plugin, skipped paths by reason; the time of each phase (fetch, select, worker runs, `admit`, `resolve`, writing); and the machine. A number from one run says so.

## Build notes
PR 1 of the cut line, `Score.ingest` on `Run.admit` (`eval/score/Score.lean` alone):
- `claims` and `ingest` take the reader as a last argument that defaults to `factsOf`, as the sketch's `variable (factsOf ...)` did, and the three theorems hold for any reader, so the statements above are their instances at `factsOf`. No input makes today's `factsOf` give a fact whose key is not its span's text (`GoMod` and `ToyRequire` prove `Anchored`, and the chain and `PROVIDES` readers cut each key from its line at its span), so M3's `#guard` reads its file with a fixture reader, `unanchoredRead`, whose second of three facts is the first that is not anchored. `score` calls `ingest files`, so the scorer reads with `factsOf` as before.
- The scorecard: `mitos-score` built at the base and at the head printed the same bytes for each of `eval/fixtures/{chain,gomod,toy}`, for `--all eval/fixtures` and for `--numbers eval/fixtures`, with nothing on standard error (one run each).

PR 2 of the cut line, `MitosRun` and `run/`:
- Spans are UTF-8 byte offsets and byte lengths (core's `Span`, `splitBytes`), not characters as the design says, so `check-evidence.sh` cuts a blob with `tail -c` and `head -c`.
- `Called.ok` carries the exit code, so `settle` checks it against the lines (`exitConsistent`); `settle_refused` and `settle_unexpected` are exact error strings. `Source` has a `work` field, the work file's path. `Report.plugins` is `List (String × String)` (name, SHA-256 of its record, M9), and `Report.clean` also needs a non-empty plugin list (M1). `Skip.tooLarge` and `maxBlobBytes` (1 MiB) are M4. `identKind` is a free string, with no tag table.
- `parseMark` accepts an absent or null `target` for the kinds without one. `validName` excludes `.`: `[A-Za-z0-9][A-Za-z0-9_-]*`, at most 64 characters. `validName_iff` uses `c.toNat < 128`, as `Char.isAscii` does not exist. `readingsAll` is a `flatMap` over `judged`. `argBudget` is IO (`getconf ARG_MAX`, through `budgetOf`). `parseTree` also refuses a path listed twice.
- `validUrl` allows `https://` and an absolute `file:///`, so that `Suite.Graph` can fetch its fixture repositories (`RunTest/mkfixtures.sh`).
- The worker refuses to run as root, so `lake --dir run test` and the exit criterion 3 runs need a normal user.
- Deferred, in the follow-up issue: a CI step for the compiled-code grep; a table reader shared with the gate; `extract` reading its paths from a file, so one worker build serves a plugin (each call costs 10 to 15 s); a model field naming its identity kinds; shellcheck over `run/*.sh` in CI.

## Done when
- [x] all `checks` pass locally
- [x] no `sorry`, no new axioms; `#print axioms` over every name of `statements:` lists only `propext`, `Classical.choice`, `Quot.sound`, and the wider compiled-code grep prints only its closed list, both in the PR body
- [x] each in-scope function of `threat_model` has its characterizing theorem, proved
- [x] run-log record written (ops/runs/)
- [x] exit criterion 3: exit 0 with `--pinned` and `--expect` on the 13 repositories, the 20 pinned pairs exact, `check-evidence.sh` 0 mismatches, and the measures above over 3 runs in the PR body
- [ ] the `run/RunTest` suites pass in CI (`lake --dir run test` in the run-tests lane alongside lean-tests, #1121)
- [x] the scorecard at the head equals the base's
