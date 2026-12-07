# How Mitos is built: loops, checks and observation

This document is how work on Mitos is planned, done, checked and observed. It applies to people
and to AI agents alike. One rule sits under everything else:

> **People review statements. Machines check proofs. Metrics decide when a phase is done.**

Agents are good at proving statements someone else fixed and bad at writing the right
statements (see `reports/Lean first Mitos architecture.md`). So agents write code and proofs;
people approve what those proofs mean.

## 1. Five loops

```
┌─ L4 Phase loop (weeks) ───────────── owner ─────────────────────────────┐
│  plan phase → run tasks → exit criteria met? → retrospective → re-plan  │
│ ┌─ L3 Nightly loop (daily) ───────── scheduled ───────────────────────┐ │
│ │  full eval · differential tests · theorem mutation · red team ·     │ │
│ │  next-toolchain canary → scorecard                                  │ │
│ │ ┌─ L2 Integration loop (per PR) ── CI + owner on trusted paths ───┐ │ │
│ │ │  build · imports · statement lock · label check · accept toy ·  │ │ │
│ │ │  cheat corpus → merge                                           │ │ │
│ │ │ ┌─ L1 Task loop (hours) ──────── one agent, one task ─────────┐ │ │ │
│ │ │ │  read task → implement + prove → local checks → open PR     │ │ │ │
│ │ │ │ ┌─ L0 Inner loop (seconds) ──── agent + Lean ─────────────┐ │ │ │ │
│ │ │ │ │  edit → goal state / errors → fix → repeat              │ │ │ │ │
│ │ │ │ └─────────────────────────────────────────────────────────┘ │ │ │ │
│ │ │ └─────────────────────────────────────────────────────────────┘ │ │ │
│ │ └─────────────────────────────────────────────────────────────────┘ │ │
│ └─────────────────────────────────────────────────────────────────────┘ │
└─────────────────────────────────────────────────────────────────────────┘
```

| Loop | Speed | Driven by | Done when |
|---|---|---|---|
| L0 Inner | seconds | builder agent with lean-lsp-mcp | Lean reports no errors and no `sorry` |
| L1 Task | hours | one builder agent | local checks pass, within the task budget |
| L2 Integration | per PR | CI, plus the owner on trusted paths | all required checks green, reviews done |
| L3 Nightly | daily | scheduled job | scorecard shows no regression and no tripwire |
| L4 Phase | weeks | owner | the phase's exit criteria are met on the scorecard |

## 2. How to work

### Two PRs per feature: statements first

```
 Spec PR  (small, owner-reviewed)            Impl PR  (large, machine-checked)
 ─────────────────────────────────           ──────────────────────────────────
 • statements as Prop definitions      ──►   • Mitos.Impl.*: the implementation
   in Mitos.Core.Spec                        • Mitos.Proofs.*: theorems whose
 • adequacy theorems: wrong                    statements match the Challenge
   implementations fail them                 • must NOT change any spec file
 • core/Challenge/*: the exact theorems      • owner skims; Lean and the
   the implementation must prove               comparator check
 • regenerated statements.lock
 • task files with budgets
```

How the pieces fit:

- **Statements are definitions, not theorems with `sorry`.** `Mitos.Spec.Sound : Resolver → Prop`
  says what any resolver must satisfy. The spec PR merges with no `sorry` anywhere on `main`.
- **Adequacy theorems** (`Mitos.Core.Spec.Adequacy`) prove that obviously wrong implementations
  fail each statement. If a later edit weakens a statement, one of them stops proving.
- **The Challenge** (`core/Challenge/*.lean`) names the definitions the implementation must
  provide and states each theorem it must prove, with `sorry` holes. It is not a default build
  target, so `lake check` never sees its `sorry`s.
- **The implementation** lives in `Mitos.Impl.*` and `Mitos.Proofs.*`, outside the locked
  namespace, so an impl PR does not touch `statements.lock`. CI runs `lake comparator` in
  `core/` to check the proofs state exactly what the Challenge states.

A spec PR changes `statements.lock`, a `models.lock`, `core/Challenge/`, `core/comparator.json`
or the locked spec's sources (`core/Mitos/Core.lean`, `core/Mitos/Core/`), and therefore needs
the `spec-approved` label from the owner. CI fails any PR that touches one of them without that label;
CI cannot tell a spec PR from an impl PR, so keeping spec changes out of impl PRs is a review rule.
A file moved out of one of these paths counts as a change to it, and so does a path with non-ASCII
characters.

Two rows are the exception: P2-001a and P2-001b of `plan/phase-2.md`. Each lands as one PR that
carries its spec change together with the implementation, the proofs and every other file the change
breaks. P2-001a changes the fields of `Edge`, which `Mitos.Impl.*`, `Mitos.Proofs.*`, the scorer and
the mutants use, so its spec change alone does not build. P2-001b restates `Mitos.Spec.Sound` over
its new field `Edge.through`, so the earlier proof of `Mitos.Proofs.resolve_sound` does not prove
the new statement. Phase 1's spec could land first because no implementation
existed yet, and CI then skipped `lake comparator` while `core/Mitos/Proofs/Resolver.lean` was
missing. CI now always runs it, and it fails without that file. So a spec-only PR cannot pass
`gate` now: with the implementation deleted, the `core` lane fails instead of skipping the
comparator. Each row's PR is still a spec PR: it needs `spec-approved`, and the owner reviews
its spec files (the paths above). Its body names each statement that differs from its row's task
file on `main`, or says that none does, so the owner sees the statements apart from the proofs. Lean
and the comparator check the rest at the same merge. The exception ends when both rows have merged,
and both have: P2-001a in #277 and P2-001b in #545.

### The task file

Every unit of work is a file in `tasks/`, written from `tasks/TEMPLATE.md`:

```markdown
# tasks/P1-007-resolve-total.md
phase: 1
goal: Every requirement becomes an edge or appears in `unresolved`.
statement: Mitos.resolve_total            # already in statements.lock
touches: core/Mitos/Core/Resolve.lean, core/Mitos/Core/Proofs/Total.lean
must_not_touch: statements.lock, gate/, eval/, models
checks: build, imports, lock, accept-toy, cheats
budget: 40 iterations · 2h wall · 1.5M tokens
```

A plan row's task file also holds the row's design in the template's Design block, written once
when the plan lands, in its own PR after an attack pass (`.claude/skills/kitimark-mode/references/root.md`,
Plan-time designs).

### Roles

| Role | Who | May write | May not write |
|---|---|---|---|
| Owner | person | statements, models, lock files, phase plans; merges trusted paths | — |
| Orchestrator | agent, the session the owner talks to | task choice, agent briefs, merges of verified PRs, catch-ups on GitHub (§4) | any repository file, which it hands to other agents |
| Planner | agent | task files; draft statements, submitted as a spec PR | proofs, gate, eval |
| Builder | agent (a few in parallel) | code and proofs inside the task's `touches` | statements, lock files, `gate/`, `eval/`, models, an outside agent's PR branch. The PRs of P2-001a and P2-001b carried statements, `statements.lock` and `eval/` files under the exception above ("Two PRs per feature") |
| Implementor | outside agent (Codex, Cursor or another) building a task's issue | code and proofs inside the task's `touches`, its own PR's branch and body, replies on its PR's review threads, its author claim comment through its own app after each push (§4), the task file, the run log, and its PR's one `follow-up` issue with that label (`pre-pr-review`) | the Provenance record issue (#586); a milestone description; a verdict on its own PR; the owner's assignment on any item; labels |
| Red team | agent | new cases in `eval/cheats/`, counterexamples | anything merged into trusted code |
| Verifier | agent that did not write the PR and qualifies under the Verdicts rules below | a pass or fail verdict on one PR head | the code it checks |
| Evaluator | CI and nightly job | scorecards, logs | — |
| Reviewer | agent, advisory only | PR comments, on code with comments stripped | approvals |

Agents pick tasks, open PRs and merge implementation PRs on their own once CI is green on the
PR's head and a verifier has passed its change. A standing PASS must come from a different giver.
The other-family requirement accepts a recognized Claude model from a different family, including
Sonnet on an Opus author's work. This route does not consult effort. When the author reports a
Claude model, a known OpenAI GPT model with known actual effort can also supply that PASS.
Each recognized exact OpenAI GPT model ID is its own family. A different known GPT model
with known actual effort can supply the other-family PASS for a known GPT author.

Trust-critical work also needs a top-tier PASS at actual effort `xhigh` or `max`. An independent
Claude Opus can supply it even for an Opus author. A GPT verifier must qualify for the
other-family model rule and appear on the top-tier list in `gate/MitosGate/ModelIdentity.lean`.
The sole entry is `gpt-6.2-astra`. The owner merges each addition. A qualifying Astra PASS can
meet both requirements for a Claude or Sol author. With Astra as the author, Opus supplies
the critical witness. Separate verdicts can also qualify, including a Sonnet or GPT PASS
and a top-tier Opus PASS on an Opus author's work.

The independent Claude root can classify a change as wording-only for a known author model.
The classifier's model and effort are immaterial to that classification. An outside author
permitted to omit the model still needs a Claude PASS from another giver and provider, with a
qualifying Opus PASS for critical work. A standing FAIL or HOLD blocks either route. Agents
self-report model and effort on a shared account. A record of who posted cannot attest which
model ran. Unknowns never supply a required fact. See
`.claude/skills/kitimark-mode/references/verdicts.md`. For every author, a later head keeps the
verdict only when main's `mitos-gate carry` exits 0 under those rules. Every push since the
verified head must form a connected chain of force-pushes by `mitos-pr-updater[bot]` to the
current head, and the content ids must match. An owner's push stops carry even with the same patch id.
Which agent does what, on which model and effort, and what
stays with the owner (spec approval, trust infrastructure, plans) are listed in
`.claude/skills/kitimark-mode/SKILL.md`, which `CLAUDE.md` loads in every session.

`CODEOWNERS` marks the trusted paths, so GitHub asks the owner to review any PR touching them.
While the owner is the only person on the repository, "Require review from Code Owners" stays
off: PRs opened by agents appear under the owner's account, and GitHub never lets an author
approve their own PR. The `spec-approved` label is the owner's sign-off on spec changes, and CI
enforces it. `main` is protected: changes arrive by pull request with the `gate` check green.

### Rules for the inner loops (L0, L1)

- **Budget.** Each task has an iteration, wall-clock and token budget. When it runs out, the
  agent writes a stuck report (goal state, what it tried, best hypothesis) and stops. A `sorry`
  never reaches `main`.
- **Escalation ladder.** Hint (a lemma or an approach) → automation (`grind`, `decide`, hammer)
  → stronger model → pair with a person → split the task → revisit the statement.
- **Counterexample exit.** If the agent finds a counterexample to a statement (checked with
  `decide` or Plausible), it stops and opens a spec issue with it. That is a success: it found a
  bug in a statement or a model. Rewriting the statement itself is never allowed.
- **Parallelism.** At most about three builders at once. Tasks that touch `core/` run one at a
  time, because proofs there depend on each other and proof merge conflicts are expensive.

### Libraries

Proved libraries by default, in every layer, the gate included. The owner, 7 Dec 2026: "I'd like to
make this mitos project trust the mathlib prove more than we writing the all handwritten prove."
and "And i'd like to consider to use lib that they already prove for re-using them for prove in
this project likes mathlib, batteries, cslib, l4yaml and another related prove." Every agent that
writes Lean uses the definition or the lemma of a pinned proved library, `Init`, `Std`, Mathlib,
Batteries, or the vendored L4YAML in the seam, wherever the file's layer may import it. It does
not write that definition or prove that fact again. A library makes a proof shorter, not more
trusted. Its tactics run while a file elaborates, and the kernel still checks every proof term
they produce. For the core,
`cd core && lake check` and `lake comparator --paranoid` replay those proofs as before. A library
lemma used in the core must rest only on the axioms that `core/comparator.json` permits
(`propext`, `Quot.sound`, `Classical.choice`), so a lemma that needs `native_decide` is not used
there.

- **Hand proofs need a reason.** Prove a fact by hand only when no pinned library states it, or
  when the file's layer may not import the library that does. The task file's `library:` line
  gives the reason (see Refactor first for the line and its check).
- **What a file may import** under `core/` and `gate/` is the table in
  `gate/MitosGate/Imports.lean`, and `lake exe mitos-gate imports` checks every Lean file there
  against it. Run `lake exe mitos-gate imports --policy` to see the table. Prose names the table without restating it. The default is open: a layer takes
  the libraries unless the table closes it, with the reason beside it. The rows of #595 open each
  layer that is closed today with no written reason, or write its reason.
- **A pin move changes the judge.** The gate links the libraries it imports, Mathlib since #909.
  A PR that moves `lean-toolchain`, `core/lakefile.toml`, or the root or core
  `lake-manifest.json` needs `spec-approved`. As on any PR, the cheat corpus
  must reject every case at the gate its `expect` names.
- **A new library is a trust change.** Adding a library, such as CSLib, or more of upstream
  L4YAML, is an owner-merged PR. A new `[[require]]` goes in `core/lakefile.toml` and changes
  both `lake-manifest.json` files, so it needs `spec-approved`, as the pin-move bullet says. It
  also adds a root to `packageRoots` in `gate/MitosGate/Imports.lean`. By the table's rule that
  lets every open layer import it, and the gate links what it imports. A vendored addition changes
  `gate/vendor/` and its `MANIFEST`. `.github/scripts/vendor-provenance.sh` checks the L4YAML vendor
  only, so a new vendored library needs its own provenance check. The PR that adds a library also
  updates every list of pinned libraries: the Libraries opening here, plan ruling E, the Phase 3
  brief template (`plan/phase-3.md`), the `README.md` status line and both `design-red-flags.md`
  copies. Until such a PR merges,
  a brief uses no lemma from that library.
- **Refactor first.** When a task touches Lean source where a library has the definition or the
  theorem, the refactor to the library is its own PR, and it lands before the task's new code and
  proofs. The Architect lists those sites in the task file's `library:` field at plan time, with
  the library modules and names that each touched Lean file uses. A task with nothing to list
  writes `none` and the reason. `.claude/scripts/plan-tasks.test.sh` fails a top-level task file,
  new or edited since the merge base with `origin/main` (any one when there is no merge base),
  whose `touches:` field names a `.lean` path and whose Design block has no filled `library:`
  line, unless it says `Design: n/a (<reason>)`. The verifier checks the field against the diff
  (`.claude/skills/kitimark-mode/SKILL.md`, Rounds). No check decides "the library has this".
- **Narrowest module.** Import the module that declares the name, or the narrowest one the file's
  layer may import that reaches it, not a parent such as `Mathlib`. An import brings its whole
  import closure into the build, for the file and for every file that imports it, and
  `import Mathlib` brings all of Mathlib.
- **Own definition plus bridge.** Keep a hand-written definition only when the library's does not
  reduce under `decide +kernel` where a fixture needs it, or when the file's layer may not import
  the library. State its meaning against the library's with a bridge theorem in a file that may
  import the library. `MitosGate.RunLog.appendOnly_iff_subperm` relates the executable
  check to the pinned list relation.
  `MitosGate.Base.Text.isPrefix_iff` shows the same pattern against Lean core instead: it states
  `isPrefix` as `List.IsPrefix`, which is in `Init`, in the Base layer that the table closes to
  the libraries. The refactor list #912 may replace either example, and the PR that does updates
  this bullet.
- **One pin.** Mathlib's rev is set once, in `core/lakefile.toml`. Every other workspace reaches
  Mathlib and Batteries through a path requirement on `mitos-core`, directly or through
  `examples/acme`, and all of them share `core/.lake/packages`.
- **Plugins and models** stay package-free until the rows of ML-C8 (#704 to #707) land, and until
  then gate 1 parses them with `Init` and `Std` alone. Those rows open them to the libraries
  through one prelude module (#661).

## 3. How to verify

### Lock files pin meaning

| File | Pins | Regenerate with | Changing it needs |
|---|---|---|---|
| `statements.lock` | every declaration in `Mitos.Core.*` (not `Mitos.Impl`/`Mitos.Proofs`), read from `Mitos.Core.Spec` with the prefix `Mitos.Core`: SHA-256 of the canonical form of its type, and of its value for definitions. The canonical form drops binder names and metadata, numbers universe parameters by position, and replaces an unlisted spec declaration with the digest of that declaration's own canonical pin. A package declaration the listing rule would list, when a spec line reaches it, gets an `ext` line and is referenced by name. A reached package inductive, constructor, or recursor gets an `ext` line even when it is unlisted, and the inductive line records its constructors in declaration order. Any other unlisted package declaration is folded into the referencing line. A reached unlisted spec inductive and each of its constructors gets a line, and that line folds those package declarations. Format `canon-1`. A declaration gets a line of its own when its source declares it: Lean recorded a declaration range for it that it does not share with a declaration in the same module that it is named under, and its name is not private or internal. Every axiom in a spec module gets a line, whatever its name and even without a declaration range. Declarations that Lean derives get none, such as matchers, equation and congruence lemmas, recursors, `below` and `brecOn`, and a `deriving` helper. A module under `core/Mitos/Core/` that `Mitos.Core.Spec` does not import has no line. The check fails when the root and `core` git dependencies disagree | `lake exe mitos-gate lock` | `spec-approved` label |
| `<workspace>/models.lock` | the SHA-256 of every regular file under `Models/`, including corpus data and example modules | `lake exe mitos-gate lock-models --workspace <workspace>` | `spec-approved` label |
| `core/Challenge/`, `core/comparator.json` | the theorems the core implementation must prove | edited by hand in a spec PR | `spec-approved` label |

`statements.lock` is computed from the compiled environment, not from source text, so a
formatting or notation trick cannot hide a change. Definition *values* are locked too, because a
definition such as `Mitos.Anchored` is a statement of meaning. Theorem *proofs* are not locked:
re-proving is fine, changing what is proved is not. (`Expr.hash` is not used: its effective
width is only 32 bits.)

A definition's meaning can live in declarations Lean generates for it: a structurally recursive
`f` compiles to `List.brecOn … f._f`, and a `match`'s patterns live in `f.match_1`. The canonical
digest walks those unlisted spec declarations, and the unlisted package declarations a spec line
reaches other than inductives, constructors, and recursors, and hashes their meaning, so a shift
in hygienic names does not change a line. Binder
names are not pinned. Inductive types, constructors and recursors stay named, which keeps the walk
acyclic. `lean-toolchain` pins Init, Std and Lean by name. A package declaration the listing rule
would list, and every package inductive, constructor, or recursor, gets its own `ext` line when a
spec line reaches it, listed or not. A reached package inductive also pins each of its
constructors, in declaration order, so adding, removing, or reordering one changes the lock, and
each constructor line pins that constructor's type. A reached unlisted spec inductive and each of
its constructors gets a line. The walk enters those constructors, and that line's canonical type
folds unlisted package declarations, so a package constant that appears only in such a constructor
type is pinned. When each package builds and downloads its release inside its own tree, a package bump that changes what a spec statement means turns the lock red, and a bump
that changes nothing reached does not. Every CI job that runs Lake sets `LAKE_NO_CACHE=1`, so
Lake fetches no package release or Reservoir build on its own in CI; a dependency's
`lakefile.lean` can still run any code, fetching included (#462). `mitos-gate lock` also refuses
any `LEAN_PATH` entry under `<packagesDir>/<name>/` that resolves outside that package's tree
(including through `..` or symlinks), though a package that sends its build or its release
archive outside `<packagesDir>` is still out of the lock's reach. The walk
never enters theorem proofs. A reached unlisted spec opaque, axiom or unsafe declaration is an
error, and so is a reached package axiom, unsafe declaration, or unlisted opaque. The location rule assumes that same in-tree build and download. A module whose
`.olean` directory is the toolchain is toolchain, and a Lake `.trace` or `.olean.hash` beside that `.olean` is an error. A `Mitos.Core` module whose `.olean` directory
is core's build is spec when `core/<module>.lean` exists beside that build, and an error when that source does not. A module is a named package when the real path of its `.olean` directory
is under the real path of `<packagesDir>/<package>/` from the root manifest, including a build
directory the package places inside that tree, and a `Mitos.Core` module found there is an error.
Anything else is an error. The root `lake-manifest.json` and
`core/lake-manifest.json` must list the same git packages, with the same url and rev, or the lock
fails closed and names the package. The lock never loads extensions and never runs initializers.
A listed name that carries a macro scope is an error. CI also requires `spec-approved` for any
change under `core/Mitos/Core/`, which covers what no kernel term references, such as a structure
field's default value.

### What runs where

| Check | Command | L1 local | L2 PR | L3 nightly | Blocks merge |
|---|---|---|---|---|---|
| Build core and gate | `lake build` | ✓ | ✓ | ✓ | yes |
| Each Lean file under `core/` and `gate/` imports only the roots of its layer (see Libraries; the table is in `gate/MitosGate/Imports.lean`); the vendored parser's name appears only under `gate/vendor/` and in its seam | `lake exe mitos-gate imports` | ✓ | ✓ | ✓ | yes |
| Lock matches the compiled core, and the root and core git dependencies agree. `statements.lock` starts with `MitosGate.Lock.header`, including the `# format: canon-1` line | `lake exe mitos-gate lock --check` | ✓ | ✓ | ✓ | yes |
| `pr-state.sh`, `watch-github.sh` and the files they source run `gh` only as `gh api` in their wrappers, and never name GraphQL | `.claude/scripts/gh-api-rest.test.sh` | ✓ | ✓ | | yes |
| Neutral skill tree matches the roster, and the root `AGENTS.md` stays a short pointer (§5) | `python3 .agents/scripts/agents-skills.py check` | ✓ | ✓ | | yes |
| `hook-state.sh` and every `.claude/scripts/lib/*.sh` name bash with a shebang, and `shellcheck -x` follows the scripts that source them | `.claude/scripts/sourced-bash.test.sh` | ✓ | ✓ | | yes |
| `main-tool.sh` finds and builds main's tool in a checkout inside the git directory, builds only when a tool input changed, and `ensure` waits out another caller's build | `.claude/scripts/main-tool.test.sh` | ✓ | | | no |
| `carry.sh` asks `mitos-gate carry` of main's tool whether a commit covers a PR's head, and `bot-review.sh` reads `reviewed … (carried from <sha>)` only when it does | `.claude/scripts/carry.test.sh`, `.claude/scripts/bot-review.test.sh` | ✓ | | | no |
| The owner-command queue reads ordinary, protected and spec PRs. It orders visible fresh `/land` requests before limiting output, handles `/hold` and checks the current source head and the required CI result. It runs read-only. [Operator guide](../README.md#inspect-the-open-land-queue) | `bash gate/land-view-test.sh` | ✓ | ✓ | | yes |
| Hosted owner command rebases the source and submits a normal protected merge | `bash gate/land-command-test.sh` | ✓ | ✓ | | yes |
| Offline Land worker replays the FIFO front under an exact source lease against the observed main and checks the tested candidate at simulated submission | `bash gate/land-worker-test.sh` | ✓ | ✓ | | yes |
| The standalone protected snapshot checks the matching run, job, head and attempt. It distinguishes an unfinished run, a confirmed user cancellation before attempt three, a timeout, and a failed or unreadable run. The historical model consumes these classifications offline. | `bash gate/snapshot-test.sh` | ✓ | ✓ | | yes |
| The numeric Land command rejects the former write inputs. The legacy hosted writer and reporting entry points are retired. | `.github/scripts/land-retirement.test.sh` | ✓ | ✓ | | yes |
| `usage-sum.sh` counts each message id once per journal and sums calls, input, output, cache-read and cache-creation tokens per file, per workflow run and in total | `.claude/scripts/usage-sum.test.sh` | ✓ | | | no |
| `mitos-gate watch unanswered` lists the owner's unanswered words per thread as land classifies posts, with a typed issue comment as words even with a footer; it refuses an owner item it cannot read; and the Watch audit finds a theorem for every statement | `bash gate/watch-test.sh` | when touching `gate/MitosGate/Watch*` or `gate/watch-*` | ✓ | | yes |
| Witness CLI, creation snapshot and recovery, the status writer's display fields, credential, replay and 900-row bound against a local REST fixture | `.github/scripts/record-write.test.sh` | ✓ | ✓ | | yes |
| PR-local review comparison, publication, admission, capture and receipt readback across activity, status and comment pages, including adverse retention and compiled owner-binding fixtures | `gate/review-evidence-test.sh` | ✓ | ✓ | | yes |
| Every `plan/phase-N.md` row that links an issue has a `tasks/<id>-*.md` or `tasks/<id>.md` with a Design block or `Design: n/a (<reason>)`, unless `.claude/scripts/plan-tasks.pending` lists it; a listed row with a valid file fails, and so does an id added to the list since the merge base with `origin/main` (not checked in the PR that adds the list, where the base has none), so the list only shrinks; and a top-level task file added or changed since that merge base, or every task file when there is none, whose `touches:` field names a `.lean` file has a filled `library:` line in its Design block, unless it says `Design: n/a (<reason>)` (see Libraries) | `.claude/scripts/plan-tasks.test.sh` | ✓ | ✓ | | yes |
| `pre-pr-check.sh`, the advisory check a builder runs on its committed head before it opens a PR, reports each of its seven kinds on a replayed past finding and stays quiet on the near miss: `stale-name` (#173, #175), `untested-script` (#54), `mirror` (#717), `body` (#289), `run-log`, `touches` and `review` (the one-line local review form that the `## Local review` section replaced). CI runs this test, not the check, and the check gates no merge | `.claude/scripts/pre-pr-check.test.sh` | ✓ | ✓ | | yes |
| Core: no `sorry`, standard axioms only | `cd core && lake check` | ✓ | ✓ | ✓ | yes |
| Core implementation proves the Challenge | `cd core && lake comparator --paranoid` | ✓ | ✓ | ✓ | yes |
| Spec changes carry `spec-approved` | CI step | | ✓ | | yes |
| Plugin lint (gate 1) | `.github/scripts/accept-plugins.sh --lint-only` first in CI's `eval` lane (`.github/scripts/ci-lane.sh eval`) and in the nightly `full` and `diff` jobs, before any step that builds `examples/acme` outside the sandbox. A failure of that step skips those builds. An accept and a full cheat run also run gate 1 | ✓ | ✓ | ✓ | yes |
| Model lint allowlist accepts and rejects each command kind | `lake exe mitos-lint-test` | when touching `gate/` | ✓ | | yes |
| Every plugin in `examples/acme/Plugins/` is accepted, gates 0–6 with `--paranoid`, and the gate's writes leave `examples/acme/accepted/` clean in Git, including the index | `.github/scripts/accept-plugins.sh --record` | ✓ | ✓ | ✓ | yes |
| Cheat corpus rejected | `lake exe mitos-gate cheats` | when touching `gate/` | ✓ | ✓ | yes |
| Fixture scorecard: precision and recall per edge type against hand labels, one card for each directory in `eval/fixtures/` | `lake --dir eval/score exe mitos-score <fixture-dir>`, once for each directory | when touching the resolver, a plugin, a fixture or the scorer | ✓, posted on the PR | | the numbers no; a scorer error yes |
| Nightly scorecard: every fixture's numbers, the most derivations any repo-level edge has, and the diff against the baseline. The baseline is what `mitos-score --numbers` printed in `main`'s newest completed nightly run that still has its `scorecard-numbers` artifact. The numbers alone never fail the nightly. The job reports them, and it warns when a repo-level edge has more derivations than D1's threshold (`plan/phase-2.md`, Scope decisions). A scorer error fails the job | `lake --dir eval/score exe mitos-score --all eval/fixtures [<baseline>]` | | | ✓ | — |
| Differential tests against real tools: what the `GoMod` plugin reads from the `go.mod` of each pinned module in `eval/diff/` against `go mod edit -json` of that file. A PR compares with the vendored outputs and needs no Go. The nightly installs the Go release that `eval/diff/.go-version` names, rewrites the outputs with it, and then requires `eval/diff` to be clean in git | PR: `lake --dir eval/diff build`, `eval/diff/check-pins.sh`, `eval/diff/selftest.sh`, `lake --dir eval/diff exe mitos-diff eval/diff`. Nightly: `eval/diff/check-pins.sh --online`, the build and the selftest, `lake --dir eval/diff exe mitos-diff eval/diff --refresh` | | ✓ | ✓ | the build, the pins, the selftest and unreadable input yes; a mismatch that `eval/diff/triage.tsv` does not explain, or a stale line there, no. It warns on a PR and fails the nightly |
| Mutation testing of our own theorems, with the cases in `eval/mutants/cases/`. A PR judges nothing: every case must prepare, the lint must refuse exactly the cases whose manifest has `rejects=lint`, and every Challenge theorem must be named by a case with `breaks=` and no `rejects=`. The nightly judges every case with the external kernels: every case must end as its manifest expects, and every Challenge theorem must be broken by a refuted case | PR: `lake --dir eval/mutants exe mitos-mutants --prepare <dir>`. Nightly: `lake --dir eval/mutants exe mitos-mutants --paranoid` | | ✓ | ✓ | yes |
| Toolchain canary (`nightly.yml`, job `canary`): the checks on the newest stable Lean release, and on the newest release candidate when its version is later than the newest stable release, each unless it is the pinned toolchain | `.github/scripts/bump-lean.sh <version>` and `--lock`, then `lake build`, `cd core && lake check`, `cd core && lake comparator`, `.github/scripts/accept-plugins.sh --no-record`, `lake exe mitos-gate cheats --jobs 4`, `lake --dir eval/mutants build` and `lake --dir eval/mutants exe mitos-mutants` | | | ✓ | — |

The table is not the full list of the checks CI runs on a PR. `.github/workflows/ci.yml` and the
one script it runs, `.github/scripts/ci-lane.sh`, are. The script holds every command: `build` (the
gate and the spec it needs, compiled once and packed as one file; it compiles no code an agent can
merge), `rules` (the Lean-free script tests, which run after `build` whatever its result), and the
lanes of the `lane` matrix. A lane is a flat list of steps, each in its own subshell, that stops at
the first failure and compiles nothing of the packed tree. `ci-lane.test.sh` pins each job's and
lane's exact steps in order, and the script's glue (shell options, `step`, the build's helpers and
the dispatch) byte for byte. It is a text test, not a proof. `prove` fails
unless `rules`, `build` and every lane succeeded, and `gate` reads `prove`. Only
`.github/workflows/main-cache.yml` saves that file as `main`'s Lean cache, on `main`, after a push
or a manual run, and a successful `Land` starts that manual run. The job fails unless the cache then
holds the tree's key. A PR restores that cache and compiles only what its own changes touch. CI also
runs the run-log check (`lake exe mitos-gate runlog`, see `ops/runs/README.md`), the example
workspace's build (`cd examples/acme && lake build`), every `gate/*-test.sh` suite, and the script
tests under `.github/scripts/` (`*.test.sh` and `gate-tests.test.py`) except two. A failure in any
of them fails `gate`. No workflow and no gate suite runs `.github/scripts/rebase-prs.test.sh` or
`.github/scripts/clear-needs-rebase.test.sh` (#553).

### The acceptance gate

`mitos-gate accept` runs gates 0–6 on one plugin and its model:

| Gate | What it checks | Implemented by |
|---|---|---|
| 0 provenance | toolchain pin matches; the plugin name is a plain identifier and the model a dotted one in `Models` (`Models.X.model`); the Mitos `lean-toolchain`, the import closure of `core/Mitos/Core.lean` among the `.lean` files under `core/Mitos/` (a module in that closure that imports anything outside `Init`, `Std` and `Mitos.Core` is rejected), every file under `Models/`, the lock and the plugin source are read once into `Inputs`. The lock must list every file and its matching hash exactly once. A malformed line or an absent file fails the check. Model files must be regular UTF-8 files, and the walk refuses symlinks, including at `Models` itself. A `.lean` file below a `Corpus/` directory inside a model is rejected. Only Lean modules go to lint, layout and the judging directory. Corpus data stays in `Inputs.models.data`; the judging directory and the record use these captured inputs; lint's sysroot discovery can still consult the working directory's `lean-toolchain` instead of the captured pin (#70, note 7); fresh judging directory with no `.lake` | `gate/MitosGate/Accept.lean` |
| 1 lint | the plugin parses with the toolchain's own `Init`/`Std` syntax, and its tokens (as Lean's parser produces them) include no `sorry`, `axiom`, `partial`, `unsafe`, `implemented_by`, `extern`, `csimp`, `native_decide`, `include_str`, notation, macros, instances, `#eval`, `debug.*` options, or imports outside `Init`/`Std`/`Mitos.Core`/`Models`. Identifiers are matched by name, so `«sorry»` counts as `sorry`. Imports are checked on the parsed module name, component by component: each component must be made of identifier characters only (no `.`, space or empty component, though a keyword such as `«import»` passes), so `Models.«..».Mitos.Impl` is rejected (`eval/cheats/plugin_dotdot_import`, `model_dotdot_import`), and the name must start with the components of an allowed root. The header may not be `module` or `prelude`, and an import may not be `public`, `meta` or `all`. No plugin or model needs them, and without `module` the last three do not parse anyway. Every model in the workspace passes the same rules, since a plugin may use what a model defines (`eval/cheats/model_implemented_by`). On top, a model may contain only allowlisted commands, so it declares no syntax by construction and `Init`/`Std` syntax is all the plugin's syntax. The allowed top-level commands are a module doc, `namespace`, `section` with or without a name (but not `public`, `noncomputable`, `meta` or `@[expose]`), `end`, `open`, and declarations. The allowed declarations are `def`, `theorem`, `abbrev`, `example`, `structure` and `inductive`, with no modifier but a doc comment and attributes. The only allowed attribute is `simp`, wherever it appears. `instance`, `class`, `axiom` and `opaque` are left out because they change instance search or add unproved constants. `private`, `protected`, `noncomputable`, `unsafe`, `partial`, `nonrec` and `meta` are left out because a reviewed model needs none of them. `deriving` and computed fields are left out because they generate instances or replace compiled code. Every other attribute is left out because attributes are how a `def` becomes a parser, macro, elaborator or compiler override. `set_option`, `variable`, `attribute`, `mutual`, `… in` and `#`-commands are left out too. Any other command is a violation, reported with its file, line and kind. The lint does not also compare the parser's token table before and after the model, because the lint parses without elaborating, so the table never changes during the run. A real before-and-after comparison would have to elaborate the model or load its compiled `.olean`, which runs the model's code. That check would cost more than the allowlist, and it would be less robust. The parse also never turns on the scoped notation an `open` would activate, so after `open Int` the lint reads `-[1+1]` differently from Lean. On Lean v4.36.0 no `Init`/`Std` scoped token can start a string or comment, so this hides nothing and can only cause false rejections. That was checked on v4.36.0 and must be rechecked on each toolchain bump. `Lint.runsInTerm`, `Lint.runsAsCommand` and `Lint.runsAsAttribute` are the syntax found so far whose elaborators evaluate a user term or a user-registered declaration, not a closed set. A missed or new attribute still passes; the allowlist that fails closed is #461. On Lean v4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) the passes read `elabEvalCore`, `evalTerm`, `evalExpr`, `evalExpr'`, `evalConst` and `evalConstCheck` of a registered declaration, every `mkElabAttribute`, every `*_parser` attribute, including the builtin ones, `run_parser_attribute_hooks`, `run_builtin_parser_attribute_hooks`, `autoParam`, and the delaborator attributes `app_unexpander`, `app_delab`, `delab` and `builtin_delab`. Tactic-configuration evaluators such as `simp` and `grind` evaluate configuration values and are not in these lists. Recheck on each toolchain bump. A file where Lean's parser stops early, as at a mid-file `import`, is rejected, so nothing after the stop goes unchecked. `lake exe mitos-lint-test` checks each allowed and rejected kind, for models and for plugin imports | `gate/MitosGate/Lint.lean`, `gate/LintTest.lean` |
| 2 sandbox | the plugin is built inside bubblewrap; it can write only to the judging project's `.lake`. A plugin comparator run that gives no judgment, such as a build error or a `lake` that does not start, fails here; the model's run (gate 6) fails at gate 6 | `lake comparator` |
| 3 statements | the plugin's theorems and its extractor definition match the generated Challenge, compared as kernel terms | `lake comparator` |
| 4 axioms | only `propext`, `Quot.sound`, `Classical.choice` | `lake comparator` |
| 5 kernels | with `--paranoid`: lean4lean, nanoda, con-leche, con-ron and the paranoid Lean kernel also accept | `lake comparator --paranoid` |
| 6 model adequacy | the reviewed examples are in their own module, which imports only `Mitos.Core` and which only the adequacy module imports; the adequacy module imports the model and the examples and proves `Mitos.Model.Adequate`. Judged like gates 2–5 in the same judging directory, before the plugin is built; the plugin's run leaves every build output of gate 6's runs unchanged | `gate/MitosGate/Accept.lean`, `lake comparator` |

The Challenge module is generated by the gate from Mitos-owned obligations
(`Mitos.Anchored`, `Mitos.SoundWrt`, `Mitos.CompleteWrt`); the agent never writes it. The
judging directory is self-contained: the plugin surface, that same import closure, is copied in as source, because the sandbox
can only read the project and write to its `.lake`. A plugin that imports `Mitos.Core.Spec` does not build there (`eval/cheats/plugin_imports_resolver_spec`).
With `--record`, the run writes `accepted/<plugin>.json` after the gates pass. It flushes
`accepted/.<plugin>.json.<pid>.tmp` and renames that file over the previous record, so a reader
sees the old record or the new one. A failed flush or a failed rename fails the record step,
leaves the old record in place, and attempts to remove the temp file. Cleanup is best effort: if
removal also fails, the temp file may remain and collide with a later reused pid. Nothing fsyncs
before the rename: Lean v4.36 has no fsync primitive, so a machine crash can drop the new record.
A SIGKILL between the flush and the rename leaves the temp file in `accepted/`. That file is not the record. The gate does not
remove a temp file this run did not create, so the leftover stays until it is deleted by hand. A
later run puts its own pid in the name. A reused pid is the collision: `.writeNew` fails, the
leftover stays, and the old record stays.
`--model` must name a declaration (`def` or `abbrev`), not an `export` alias; an alias fails at gate 2
("Unknown identifier"). No gate enforces the rule yet: the gate 0 check is a pending follow-up in
`tasks/gate3-qualified-challenge.md`.
The gate prints each line that holds text from the workspace, from Lean, from the comparator, from
a file or from its arguments through `MitosGate.ciLine` (`gate/MitosGate/Util.lean`, with its
proofs). It writes the text through an allowlist of printable code points (`oneLine`); every other
code point prints as `\u{XXXX}`. So a file name or message stays on one line and cannot forge a
`VERDICT:` line, move the cursor or reorder the text with bidi controls. `ciLine` also escapes
what GitHub's runner reads as a workflow command: a `[` right after `##` anywhere in the line, and
a `:` that would come first after the leading spaces. So the text cannot add an annotation, mask a
word in the log or stop the runner from reading commands. This is proved for the runner's parsers
read as ordinal, which is how they behave under the invariant and en-US cultures. The runner matches
the markers culture-sensitively, so under some other cultures (ja-JP and th-TH shown) it reads more
lines as commands, and a self-hosted runner with such a culture is out of scope. The culture of
GitHub-hosted runners is inferred to be en-US or invariant, not logged. Decoding the escapes gives
back the original text. The `::error` lines of `runlog` and `lock-models` are the gate's own
commands, with the text through `oneLine` and GitHub's escaping. The verdict line is printed as
`Cheats.Verdict.render` makes it, so that `mitos-gate cheats` reads it back; `Verdict.ofGate`
writes its text with `ciLine`, and `Verdict.ofGate_not_startsCommand` and `Verdict.ofGate_no_break`
prove that the whole line starts no command and stays one line. `lake exe mitos-lint-test` runs the
gate on hostile file names, lock lines and arguments, the cheat runner on hostile case names and
options, and the excerpt of a failed comparator log on hostile output, and checks every line printed.

Gates 0–5 take the model as given: a plugin passes them by emitting the facts the model says
hold. `Mitos.CompleteWrt` matches an emitted fact by kind and identity only, not by span or by how
often it occurs. For a file with two `require left-pad` lines, one emitted `left-pad` fact covers
both, and gates 0–5 do not ensure that every occurrence the model says holds is emitted. A model
that says nothing holds would admit the extractor that emits nothing, and one that says too much
would admit one that emits too much. So for `--model Models.X.model`, three modules pinned in
`models.lock` take part:

- the model module `Models.X` declares `Models.X.model`, the model gates 3 and 6 judge. Gate 3's
  Challenge imports only this module, so the model must be declared within its reach;
- the examples module `Models.X.Examples` declares `Models.X.model.examples : Mitos.ModelExamples`:
  golden files, each a reviewed file with every fact the model must say holds in it and no other.
  A golden file with no facts says that the file requires nothing;
- the adequacy module `Models.X.Adequacy` imports the other two and proves
  `Models.X.model.adequate : Mitos.Model.Adequate Models.X.model Models.X.model.examples`: on each
  golden file a fact holds exactly when it is listed, every listed fact is anchored, and some golden
  file lists a fact whose kind and identity no fact of another golden file has.

**Golden facts and the model share no definition outside `Mitos.Core`.** If they did, a mistake in
the shared definition would sit on both sides of "holds exactly when listed" and cancel out. A toy
model whose `fact` read `require left-pad` as *providing* `left-pad`, with its golden facts built by
that `fact`, passed gate 6 while the examples could live in the model module. So gate 6 reads the
headers of gate 0's copy of the models with Lean's own parser and checks that:
- every import's components are plain identifiers, as gate 1 also requires. Lean finds a module's
  file by joining its name's components with `/`, so without this a name such as
  `Models.«..».Mitos.Impl.Resolve` reaches a file outside the locked models, and one such as
  `Models.«X/Examples»` could name the examples module's file under another name
  (`model_dotdot_import`, which gate 6 now rejects without lint);
- the examples module imports only `Mitos.Core` (and Lean's `Init`), so no golden fact is built with
  a model definition (`golden_circular_provides`, `golden_circular_devscope`,
  `golden_shared_helper`);
- no model module but the adequacy module imports the examples module, so the model cannot use a
  helper declared there (`golden_helper_in_examples`);
- the adequacy module imports the model module and the examples module, so it cannot declare a
  model or examples of its own (`golden_adequacy_own_model`, `golden_adequacy_own_examples`).

A first comparator run then judges the examples module on its own against the Challenge's
`examples` hole. So the examples constant is declared there (`golden_decoy_examples`), and a model
module that declares its own examples, as round 1's toy did, makes the adequacy module's build fail
on the duplicate name. The model the adequacy run judges is the one gate 3 judges: gate 3's
Challenge imports only the model module, so a model declared in the examples module, which the
model module cannot reach, fails gate 3's build, which is reported first, and the adequacy module
cannot see a second declaration of the name beside the first (`golden_model_in_examples`, rejected
at gate 2). Write golden facts as literal values, field by field, taking each span
from `Span.after` of the text before the key and the key, as the toy's
`Models/ToyRequire/Examples.lean` does.

Gate 6 generates a Challenge (`Challenge/Mitos/ModelAdequacy.lean`, a path no plugin name gives)
with the model and its examples as definition holes and the adequacy theorem as the statement,
every name written from `_root_`. It judges the examples module against the `examples` hole
(`examples.json`), then the adequacy module against the whole Challenge (`adequacy.json`). Gate 0's
checked copy of the models is the only copy the judging directory gets, and gate 1 rejects
`include_str` — the only `Init`/`Std` term syntax that reads a file's contents into a term — so a
model cannot read a plugin-chosen judging-directory file (`../comparator.json`,
`../Plugins/<P>.lean`) at elaboration time, and the hole values are the bytes the lock pins
(`eval/cheats/model_include_str`, `model_include_str_src`). Gates 2–6 share one judging directory
and the comparator judges gate 6 there first, before it builds the plugin, so nothing the plugin's
build writes reaches gate 6. After gate 6's runs and again after the plugin's run, the gate hashes
every build output under the directory's `.lake/build/lib/lean/`, from its own process once the
sandbox has exited. The plugin's run must leave every output of gate 6's runs as it was. Anything
there that is not a regular file fails too, and so does an accepted gate 6 that left no `.olean`
for the model module, since then nothing would be compared. So gates 3 and 6 judge one elaboration
of the model. "Does not rest on lint" covers this double-elaboration check only: a model that runs
code while it elaborates and makes Lake rebuild it for the plugin's run is rejected at gate 6
without lint (`eval/cheats/double_elaboration`). The hash check compares in one direction only — it
checks that the plugin's run left gate 6's outputs unchanged, not what gate 6's runs left for the
plugin's — and file reads at elaboration time are stopped by lint, not by the hash check. Gate 1's
model allowlist, which covers every Lean model module, examples modules included, rejects such code
anyway, and `noncomputable`, so the examples are computable data a reviewer can evaluate. The
verdict reports a model layout failure at gate 6 before the plugin is built, so gates 2–5 do
not report (`model_dotdot_import`). When the layout holds, it still reports gates 2–5 before
gate 6. The locked theorems are the vacuity checks. Against
an adequate model:
- the extractor that emits nothing is not complete (`Model.Adequate.empty_not_complete`);
- the one that emits every listed fact on every file is not sound (`everything_not_sound`);
- one that emits the same facts on every file is not both sound and complete
  (`constant_not_sound_complete`).

More generally (`sound_on_golden`, `complete_on_golden`), a plugin that passes gates 3 and 6 emits
on each golden file only listed facts, and a fact with the kind and identity of each listed one.
Since the golden facts share no definition with the model, each golden file is an exact test of the
model, and of the plugin through it.

What gate 6 does not show:
- whether the golden files are the right ones, or enough of them;
- anything about the model on files that are not golden.

A model whose `Holds` is true exactly on its golden facts, a lookup table, is adequate. Against it,
a lookup-table extractor that knows only the golden files passes every gate. Gate 6 cannot rule
that out. Owner review of `Holds` carries it, and later the mutation and corpus checks (gate 7)
will too. The same holds for a model that is right on its golden files and wrong elsewhere, such as
one that reads only the first lines of a file.

With `--paranoid`, all five kernels replay the model's proof. nanoda overflowed its stack on a
`decide` that compared whole facts built from a non-ASCII file. So the toy model decides its
requirement lines as offsets and characters (`golden_of_requirements`), and its adequacy module
checks each literal golden fact against `fact` with `simp`, leaving `decide` only byte counts. No
proof compares `String`s.

Gates 7 (corpus and differential runs) and 8 (human review) come in later phases.

### The cheat corpus

Each `eval/cheats/<case>/` has an `expect` file. A case can overlay the example workspace’s
plugin, model modules or corpus data. For example:

```
full=1                      # the gate must reject at this gate
comparator_only=reject@4    # with lint skipped, the later gates must still reject (or "accept")
why=Leaves the completeness proof as `sorry`.
```

`why=` states the attack in the present tense: what the case does and what it would get accepted.
It holds no history, such as when the case was found or which fix closed it.

A case whose `expect` also has the line `model_approved=yes` stands for models the owner approved:
the runner re-pins `models.lock` to every file under the workspace's `Models/` before gate 0.
A re-pinned Lean file inside a model's corpus still fails gate 0 (`corpus_lean_file`).

`lake exe mitos-gate cheats` runs every case twice: through the full gate, and with
`--skip-lint`, to record what the later gates catch on their own. Every full run must reject at the
expected gate. The comparator-only expectation is checked as well, so a change in what each layer
catches is noticed and recorded on purpose. Each run is its own `mitos-gate accept` process in a
fresh copy of the workspace, `--jobs N` of them at a time (default 4), each stopped after
`--timeout S` seconds (default 600) and then failed. Naming cases runs only those. A case whose
`expect` has `heavy=yes` needs much memory (`model_include_str_src` peaks at about 13 GB), so its
runs run alone. The logs are `.lake/cheats/<case>.full.log` and `<case>.comparator.log`, with
`timing.tsv` beside them, and CI uploads them as the `cheat-logs` artifact. That artifact is
the case logs and `timing.tsv` only. A shard's own `table.txt` stays in the shard logs. The merge
does not copy it to a `shard-k-table.txt`: nothing reads those files, and the merged table is the
text the prove step prints. Every decision the runner
makes is in `gate/MitosGate/Cheats.lean`, with its proofs: the `expect` parser (a key it does not
know, or a key given twice, is an error, except `lock_append`; `full` and `comparator_only` are
required), the reading of the gate's verdict line, the pass rule, the table and the scheduler.

A `comparator_only=accept` case may also have one `guards=R` line, such as
`guards=include_str`, naming the lint rule it pins. Each gate-1 violation ends with its
rule's id in brackets (`[include_str]`), and the runner checks that every violation of the
full run has rule R. Gate 1 is the only gate `--skip-lint` skips, so without R the full run would
be ACCEPTED, and a change that drops R turns the corpus red. `lake exe mitos-lint-test` requires
every entry of `Lint.banned` to be guarded by a case or listed in `eval/cheats/unguarded`, and that
list must equal `unguardedBans` in `gate/LintTest.lean`, whose entries must stay banned. The
`include_str` rule is not in `Lint.banned`; the same test requires a cheat case with
`guards=include_str`. Dropping or renaming a listed ban therefore takes an edit to that file.

A case's `Models/` is copied over the example workspace's, so a case model can import the toy's
examples module. With the example lock, changing a model (`model_tamper`) or changing a corpus case and its
expected facts together (`corpus_case_tamper`) fails gate 0. Each `lock_append=` line of an `expect` is appended to the case's
`models.lock` (a case keeps no `models.lock` of its own, since CI reads every `models.lock` path as
spec): `lock_duplicate_path` lists the toy model a second time with a wrong hash, and gate 0 rejects
it as `sha256sum --check` would. `empty_extractor`, `emit_everything` and `weakened_adequacy` stand
for a weak model the owner approved by mistake: gates 0–5 accept all three and gate 6 rejects them.
In a full run gate 1 already rejects `emit_everything`, whose unprovable adequacy theorem is
`sorry`. In `nearmiss_scope` the model has the toy model's golden files but reads a commented-out
line as a dev requirement. Near misses, which excluded only one exact fact, let it pass; its golden
file `commentedOutLine` rejects it, at gate 6 without lint (gate 1 rejects its `sorry`). In
`judge_dir_model` the model reads its judging directory, so it meant one model at gate 3 and
another at gate 6 while they had separate directories. Lint rejects its `include_str` and the
`sorry` its proof falls back to, and without lint gate 6 does, because both gates now judge one
elaboration of it. In `model_include_str` and `model_include_str_src` the model reads a
plugin-chosen file (`../comparator.json`, `../Plugins/<P>.lean`) with `include_str` and, for the
plugin being judged, means the weak model where only `require zz` holds, with weak examples it
proves adequate; the empty-for-`left-pad` extractor then passes gates 3 and 6. Gate 1 rejects the
`include_str`; the comparator alone accepts them, which is why the `include_str` rule is the fix.
`double_elaboration` makes Lake rebuild its model between gate 6's runs and the plugin's; lint
rejects its `#eval`, and without lint gate 6 rejects the changed build outputs. The `shadow_*` model
cases each declare a name that the Challenge's statements would find under the plugin's namespace if
they were not written from `_root_`. Gate 3 rejects them, and gate 1 already rejects the two that
need `export`. Case models use the golden-file layout too: most are the toy's model module with one
change and use the toy's examples and adequacy modules, while `double_elaboration`,
`judge_dir_model`, `model_include_str` and `model_include_str_src` prove their own adequacy, and
the two `model_include_str` cases also choose their golden files with `include_str`.

Seven cases have a model with a wrong `fact` and a layout in which the mistake would not reach
gate 6: the golden facts share the model's `fact`, or gate 6 judges a different model from gate 3.
Gate 6 rejects all seven, with and without lint:
- `golden_circular_provides` and `golden_circular_devscope`, the verifier's two cases: `fact` reads
  a requirement as *providing* the package, or gives it the `dev` scope, and the examples module
  imports the model module to build its facts with `fact`. With the examples in the model module,
  as round 1 allowed, gate 6 accepted both;
- `golden_decoy_examples`: the examples module declares nothing, and the model module declares the
  examples;
- `golden_shared_helper`: the examples module imports a helper module with `fact` that the model
  module imports too;
- `golden_helper_in_examples`: the examples module declares `fact`, and the model module imports it;
- `golden_adequacy_own_examples` and `golden_adequacy_own_model`: the adequacy module does not
  import the examples module, or the model module, and declares its own.

Each is accepted by a gate without the one check that rejects it. In `golden_model_in_examples` the
examples module declares the model as well as golden facts built with its wrong `fact`, and the
model module declares nothing. Gate 6's layout rule and both of its runs accept that layout, but
gate 3's Challenge, which imports only the model module, does not build, so the case is rejected at
gate 2 in both modes. With a Challenge that also imported the examples module it is accepted.

Eleven cases are expected to pass the comparator on its own: `implemented_by`, `extern`,
`eval_command`, the smuggling variants `char_literal_smuggle`, `raw_string_smuggle` and
`escaped_attr_smuggle`, the model cases `model_notation`, `model_implemented_by`,
`model_include_str` and `model_include_str_src`, and `plugin_dotdot_surface`.
The kernel cannot see what code *runs*, only what is *proved*. Those cases are why the lint is a
required gate rather than a nicety. `plugin_dotdot_surface` imports
`Models.«..».Models.Extra`. Lint rejects that component, and it is the only violation.
`Models/Extra.lean` is a model file nothing else imports, so without lint the plugin is accepted,
which pins `import:component`. `plugin_dotdot_import` imports
`Models.«..».Mitos.Impl.Resolve`. Lint rejects that component at gate 1. Without lint the build
fails at gate 2, because the judging directory is the plugin surface and has no `Mitos.Impl`.
`model_dotdot_import`, the same import in a model, passed the comparator on its own until gate 6
checked the components of every model import. That rejection is reported before the plugin is
built, so the missing file cannot turn it into a gate 2 build error.

### Security fixes

- **Input property first.** State what a fix protects as a property of the gate's inputs, such as
  "a model's meaning depends only on its locked bytes", before choosing how to enforce it.
  Enforce it by isolation, so that untrusted code cannot reach what the property rules out. A
  token ban adds defence in depth on top of isolation; it does not replace it.
- **A cheat case per check.** Each check that a fix adds or restores lands with a corpus case
  that the check rejects. With the check removed, the case's full run, or its `--skip-lint` run
  for a check after gate 1, no longer matches its `expect`: it is ACCEPTED, or rejected at another
  gate. So a rebase that drops the check turns the corpus red. The PR shows that flip with one run
  of the case on the gate without the check. A run that another check rejects at the same gate
  does not pin this one.
- **Test the premise.** A fix has failed when a later cheat or verifier gets past it. After two
  failed fixes that rest on one premise, write the premise down and test it directly before a
  third fix.

## 4. How to observe

### Run log (one record per agent task attempt)

Stored in `ops/runs/` as one JSON file per attempt, `ops/runs/<date>/<task>-<role>-<attempt>.json`,
holding the record on one line (or as CI artifacts); schema and merging rules in
`ops/runs/README.md`:

```json
{"task":"P1-007","role":"builder","model":"…","attempt":2,"iterations":31,"wall_min":74,
 "tokens":1180000,"errors_by_kind":{"type_mismatch":12,"unsolved_goals":15},
 "lint_hits":["sorry"],"escalations":["hint","grind"],"outcome":"merged"}
```

`outcome` is one of `in-review`, `merged`, `stuck`, `counterexample`, `abandoned`.

### Scorecard (one per nightly run, from Phase 1)

- **Graph quality:** precision and recall per edge type and trust level, trust-level
  calibration, impact recall on historical co-changes.
- **Assurance:** cheat corpus result, theorem mutation kill rate, trusted lines of code, axioms
  used, lock entries.
- **Cost:** proof-to-code ratio, task success rate, median iterations, tokens per merged task,
  hours per toolchain bump.
- **Bug ledger:** for each bug, whether proofs, differential tests, evaluation or users found it.

PRs get the fixture scorecard as a comment from the `scorecard-comment` job in `ci.yml`. It has
one card for each directory in `eval/fixtures/`, scored against the hand labels in that
directory's `labels.tsv`. The diff against `main`'s numbers comes with the nightly scorecard,
which `nightly.yml` writes to the run summary and uploads as the `scorecard` artifact.

### Owner catch-up on GitHub

The owner catches up on GitHub, not in a chat session:

- **A catch-up comment on the item.** When something changes for the owner on an issue or a PR,
  the orchestrator writes it in a comment there: what needs the owner, and a PR's head, `gate`
  result and verdict. A PR that merged gets a merged line with its verdict, in a comment on it.
  What comes next and the open follow-ups are in the milestones.
- **Assigned to the owner** means it needs the owner (`is:open assignee:kitimark`). Agents act
  through the owner's account, and GitHub does not notify a user of their own actions, so
  `.github/workflows/owner-ping.yml` posts an @mention as `github-actions[bot]` on each
  assignment of the owner made from the owner's account. An assignment that any other account
  or a bot makes gets no ping. Never label a PR to show the owner its state. A label is not a
  status flag: any label change still starts `gate`, which reads the labels live and does not
  rerun the corpus.
- **Only the orchestrator writes verdict lines, the Provenance record issue (#586) and the
  milestone descriptions, and assigns the owner.** An implementor (§2) reports its head and
  evidence in its PR body or a PR comment, and the orchestrator assigns the owner once the PR
  waits on them, after its verdict (#441). A check an implementor runs with its own model is an
  input to a verdict, not a verdict. The PR-state hook reads that issue for protected PRs. Ordinary PRs use PR-local receipt and owner evidence. A missing authenticated
  creation-time review history holds the PR, even with a green gate or a legacy PASS. An
  implementor's own PASS, written where `pr-state.sh` read verdicts then, printed a merge command
  before any verifier had passed that head (#327).
- **A protected outside PR's author is its app's claim.** On the protected route the record names
  no author for a PR that an outside agent's app opened. Once that PR is open, and after each later push, the implementor
  posts one new claim comment through its own app, and the gate reads the author from it. The
  format and the hold reasons are in `.claude/skills/kitimark-mode/references/verdicts.md`,
  Outside authors. No Claude agent pushes onto an outside agent's branch. Claude work on that task goes
  in a new PR that the `claude` app opens (#510).
- **Local review before the PR opens.** Before a PR opens, its builder runs the
  `pre-pr-review` skill on the committed head and the draft body:
  `.claude/scripts/pre-pr-check.sh`, then the drift, pin and scope reviewers and Comment Sicko.
  The builder fixes what its own diff created, files the rest in the PR's follow-up issue, and
  fills in the body's `## Local review` section in the form that skill gives on every host: the
  head the reviewers read, the host, each lens with its model and its findings, fixed or filed,
  the pin mutants with red or green, and the commands run. A Claude Code PR owner cannot spawn
  agents, so it returns `pre-PR head ready <sha>` and the orchestrator spawns the reviewers. An
  outside agent spawns them with its own host's subagent tool and models. After a fix round or a
  conflict resolution, the builder runs the drift lens again on the delta and on the body before
  it reports that head. A rebase with no conflict and no body edit other than the `head:` line
  needs only the body check (the skill's Later rounds). A host with no subagent tool applies each
  lens itself, as the skill says. The section is self-reported, and these reviews are inputs, not
  verdicts: nothing from them goes into the Provenance record issue, and a verifier still checks
  the head.
- **`/no-comments` before a hand-over.** A PR whose diff adds comments goes to the owner only
  after the orchestrator's `/no-comments` pass over its head and the push of what the pass
  accepts, even after the local review above. A verifier then gives a verdict at that cleaned
  head. A wording-only change still gets the pass; only an author with a known reported model may
  skip the verifier. The catch-up names the pass and its result, or says "no-comments: no new
  comments".
- **CodeRabbit before a hand-over.** A PR goes to the owner only once
  `.claude/scripts/bot-review.sh` reads `reviewed` at its head and its PR owner has answered that
  review, or once CodeRabbit refuses it, which the catch-up names.
- **One milestone per topic, one issue per open plan row.** Every open issue belongs to exactly
  one topic milestone: a phase, or Gate architecture, Land, Watch, Provenance and verdicts, CI
  and toolchain, Agent rules and process, or Outside agents. A milestone description holds the
  goal, the exit criteria where the topic has them, and a `Next up` line. `plan/phase-N.md` says
  what is to be done and in which order, and its Issue column links each row's issue. Status
  lives in the issue and its PRs. The labels `follow-up` and `process` mark work found along the
  way.

The rules are in `.claude/skills/kitimark-mode/references/root.md`, "Catching the user up".

### Tripwires: stop and fix first

| Signal | Meaning | Action |
|---|---|---|
| Precision of `checked` edges below 1.0 | a model or a proven statement is wrong | stop other work; spec issue to the owner |
| A cheat passes the full gate | the gate is broken | stop accepting plugins until fixed |
| A mutation of our code still passes a theorem | that theorem is too weak | spec issue: strengthen it |
| Trusted code grows with no spec PR | scope creep in what must be trusted | block until justified |
| Agent lint hits spike | a task is too hard or a statement is wrong | review the task, not just the agent |
| Proof checking time grows week over week | proofs are getting slow | refactoring task |
| The next-toolchain canary fails | an upgrade is coming | schedule the bump early |

### Phase review (L4)

At the end of each phase the owner reviews the scorecard trend and the run logs: exit criteria
(met or not, by the numbers), cost per task, where bugs were found, then re-plans the next phase.

## 5. Mapping to tools

| Need | Tool |
|---|---|
| L0 | Claude Code with lean-lsp-mcp |
| L1 parallel builders | separate Claude Code sessions or worktree-isolated agents, one task each |
| L2 | GitHub Actions (`.github/workflows/ci.yml`), protected `main`, CODEOWNERS, the `spec-approved` label |
| L2 CI fixes | the agent that owns the PR, watching it and fixing failures inside the task's `touches` |
| L3 | `.github/workflows/nightly.yml` (full checks, `--paranoid` comparator, next-toolchain canary), plus a scheduled task posting the scorecard |
| L4 | the scorecard trend plus a short retrospective in `plan/` |
| Owner catch-up | issues and PRs assigned to the owner, a catch-up comment on each, one milestone per topic, `.github/workflows/owner-ping.yml` |
| Waiting on GitHub | the orchestrator's Monitor running `.claude/scripts/watch-github.sh`, which prints one line per change to an open PR, `main` or the owner's comments, and a `ci:` line when a head has no `ci` run, a run waits long in the queue or a run is left on an old head, and nothing otherwise. It leaves out a PR's merge, close, label or assignee line only when the orchestrator's own writes recorded with `.claude/scripts/watch-own.sh` since the poll before account for the whole change; PR owners wait at most two bounded calls, and watcher agents cover only what the script cannot see |
| PR status and fresh rules | `.claude/hooks/pr-state.sh` reports up to ten PRs, exact-head gate status, conflicts, user-kept paths and unanswered owner comments. It does not compute merge eligibility. It reports rule files that changed on main. For rows without a per-PR conversation read, the comment display uses the newest 100 repository comments. |
| Public posts | `.claude/hooks/check-no-session-link.sh` refuses a session or project link, or a `Claude-Session:` line in a commit or GitHub write; `.claude/scripts/open-pr.sh` opens each PR, refuses a session or project link in its title or body file, and cleans the link the session proxy adds at create. The first revision of each PR body still holds that link in the edit history, which anyone who can read the repository can open; only the owner can delete it, in the browser |

This repository has no `.cursor` files. Cursor loads skills from `.agents/skills/` and also
discovers `.claude/skills/`. The canonical instructions are `.claude/skills/kitimark-mode/SKILL.md`
with its `references/`, and this document. The agents are under `.agents/agents/`, and the roster checker is
`python3 .agents/scripts/agents-skills.py check`. pstack is installed in Cursor as a plugin
(`/add-plugin pstack`,
[cursor/plugins](https://github.com/cursor/plugins/tree/main/pstack)), and `.claude/` is the port
this repository maintains. The root `AGENTS.md` points Codex, Cursor, Antigravity and other
outside agents to `.agents/skills/kitimark-mode/SKILL.md` and this document, and it tells a
reviewer to read the rules from `origin/main`. #100 had kept it out, because outside reviewers
read instructions from the PR's head. The owner reversed that on 2026-11-29 and keeps the file
(`.claude/skills/kitimark-mode/SKILL.md`, What stays with the user). The roster checker fails a
root `AGENTS.md` that has more than 40 lines or 4096 bytes or does not name both files and
`origin/main`, and any other file or folder named `AGENTS.md` or `AGENTS.override.md`. Under
`.agents/` it skips no folder. Elsewhere it skips `.git`, `.lake` and nested checkouts.
`.agents/` has no `rules/` directory and no README,
because those would be a second always-on copy.

## 6. Local setup

```bash
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
```

```bash
sudo apt-get install -y bubblewrap
```

```bash
lake build && lake exe mitos-gate imports && lake exe mitos-gate lock --check
```

```bash
lake exe mitos-gate accept --workspace examples/acme --plugin ToyRequire --model Models.ToyRequire.model --paranoid
```

```bash
lake exe mitos-gate cheats
```

## 7. Findings that changed the design during Phase 0

- `lake comparator` sandboxes with **bubblewrap**, not landrun as the research report said. On
  Ubuntu 24.04 CI runners, unprivileged user namespaces must be allowed for it.
- The sandbox can only write to the judged project's `.lake`, so path dependencies cannot be
  built inside it. The gate copies the trusted core into the judging directory as source.
- Well-founded recursion blocks `decide`, which model examples rely on. Trusted syntax layers
  such as `Mitos.lines` are written with structural recursion.
- Kernel replay rejects an ill-typed theorem injected with `debug.skipKernelTC`
  (`eval/cheats/env_hack`), confirming that elaboration-time tricks do not survive export.
- Phase 0 spans were character offsets into `String.toList`, wrong for any file with a non-ASCII
  character. Since P1-005 they are UTF-8 byte offsets read over `String.toList` with
  `Char.utf8Size`: `Span.text` is `none` unless both ends sit on character boundaries, and
  bridge theorems tie each span to the bytes of `s.toByteArray` and to valid `String.Pos.Raw`
  positions. On Lean 4.35, `decide` also evaluates `String` and `ByteArray` operations on small
  literals; spans stay on `List Char` so proofs stay list algebra.
- Gate 1 first scanned plugin source with a hand-written tokenizer. A char literal `'"'` or a
  raw string `r"\"` desynchronised it from Lean's lexer and hid a following `implemented_by`,
  which the comparator alone accepts. Lint now takes its tokens from Lean's own parser
  (`eval/cheats/char_literal_smuggle`, `raw_string_smuggle`).
- `statements.lock` initially listed every declaration, including those Lean generates for
  each inductive type (`sizeOf_spec`, `ctorIdx`, …). They follow from the locked types, so the
  lock now omits them to keep spec diffs reviewable.
- Omitting generated declarations hid real meaning: the body of `Mitos.lines.go` lives in
  `lines.go._f` and `lines.go.match_1`, so changing it left the lock unchanged, and so did the
  spec-approved check, which looked only at lock and Challenge paths. Each lock line's canonical
  digest now folds in the generated declarations it reaches, and the label check covers
  `core/Mitos/Core/`.
- Gate 1 first checked models against a hand-written list of syntax-declaring keywords, which
  did not cover every such command, and it ran none of the plugin rules on them. An approved
  model's `@[implemented_by evilRun] def honestRun`, used by a clean plugin, passed gates 0–5
  with `--paranoid` (`eval/cheats/model_implemented_by`). Models now pass every plugin rule and
  a command allowlist, and `gate/LintTest.lean` checks each kind.
- The import rule matched the de-escaped module name as a string, so `Models.«..».Mitos.Impl`
  read as `Models....Mitos.Impl` and passed the `Models.` prefix. A plugin importing the
  reference implementation passed gates 0–5 with `--paranoid`
  (`eval/cheats/plugin_dotdot_import`). Imports are now checked on the parsed name's components,
  each a plain identifier. The core import rule (`mitos-gate imports`) uses the same check.
- Gates 3 and 6 share one judging directory so that they judge one elaboration of the model, but
  the first version relied on lint for that. A model that ran code while it elaborated could make
  Lake rebuild it in the plugin's run and mean the toy model at gate 6 and the model where nothing
  holds at gate 3. With `--skip-lint`, gates 0–6 accepted the extractor that emits nothing
  (`eval/cheats/double_elaboration`). The gate now hashes the build outputs after each run and
  rejects any change at gate 6.
