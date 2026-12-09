# Rationale: P3-004, the run's admission and evidence in the spec (#665)

## Problem

P3-004 states, in the spec, how the trusted side turns what an untrusted worker prints into
facts, and how each edge then gets the chain of facts it came from. The plan fixes the outline
(`plan/phase-3.md:152-165`, `:289-297`):

- The worker prints marks with no key.
- `Run.admit` reads each key with core's `Span.text`, and refuses a mark whose span does not
  read.
- `Run.graph Impl.resolve` gives each edge its chain.
- The theorems hold for any `Spec.Sound` resolver, and `graph_evidenced_impl` uses the standard
  axioms only (exit criterion 2).

The plan does not fix what a mark or a reading is, what "ids are positions" counts, how strong
`Admitted` is, or what evidence is. These constraints shape the answer:

- **Frozen types.** `Located.id : Nat`, and `Derivation` takes `Nat`s, so ids are plain numbers.
- **`WellFormed` is `Nodup` of the ids**, and `Spec.Sound` asks for it.
- **A `Resolver` is any function**, so a `graph` that takes no proof cannot always find a chain.
- **Cost.** `derivations` is quadratic to cubic in the facts, so evidence must not enumerate it
  per edge.
- **Every definition is locked meaning.** The lock pins each definition's value and each
  theorem's type by digest, and a later change needs `spec-approved`.
- **The plugin surface** is the import closure of `core/Mitos/Core.lean`. The new file stays
  outside it, so no `accepted/*.json` record moves.
- **The Challenge** imports `Mitos.Core.Spec`, so it must still elaborate with the new names in
  scope.
- **Compiled code.** The runner (P3-007) runs what Lean compiles for `admit` and `graph`, while
  every theorem and `decide` fixture reads the kernel definition. The two can differ (the
  **architect** skill, Build depth, item 4).

## Usage (caller's view)

`Mitos.Run`, in `core/Mitos/Core/Spec/Run.lean`, turns a worker's marks into facts, and the
resolver's edges into evidence.

```lean
open Mitos
let fs := Run.admit rs
let g  := Run.graph Impl.resolve fs
```

**The runner (P3-007, `run/`).** It builds one reading per mark from a git blob and the worker's
output. The worker prints the four fields of a `Mark` and nothing else.

```lean
def readingsOf (b : Blob) (record : String) (ms : List Run.Mark) : List Run.Reading :=
  ms.map fun m => { repo := b.repo, rev := b.commit, path := b.path, text := b.text,
                    origin := .extractor record, mark := m }

def refused (rs : List Run.Reading) : List (Run.Reading × Nat) :=
  let ids := (Run.admit rs).map (·.id)
  rs.zipIdx.filter fun (_, i) => i ∉ ids
```

**What `run/check-evidence.sh` rests on.** Every fact of every chain, the binding included, reads
its key in the reading that its id names. The spec states it as `Run.graph_chain_facts_read`:

```lean
example (rs : List Run.Reading) : ∀ x ∈ Run.graph Impl.resolve (Run.admit rs),
    ∀ l ∈ x.chain.requirement :: x.chain.via ++ [x.chain.provision],
      ∃ r, rs[l.id]? = some r ∧ l.fact.span.text r.text.toList = some l.fact.ident.key.toList :=
  Run.graph_chain_facts_read Proofs.resolve_sound
```

With `Span.text_toByteArray`, those are the bytes that `git cat-file` returns.

These call sites type-check against the sketch (`sketch/probe/Usage.lean`), and the probe runs
them with `#eval`:

- On `Run.Examples.readings`, the refused positions are `[1]` and the ids are `[0, 2]`. The graph
  has one edge, `.direct 0 2` from `web` to `sdk`. Its chain facts are `(0, web, a1, go.mod, 3+3,
  sdk)` and `(2, sdk, b2, go.mod, 7+3, sdk)`, the fields that `graph.json` prints.
- On `Run.Examples.chainReadings`, nothing is refused, and the graph is the bound edge
  `.bound 0 1 2` from `web` to `orders` through `deploy`.

**The scorer (P3-007's first step).** `Score.ingest` moves onto `Run.admit`. A plugin's fact
becomes a mark by dropping its key. Its other four fields carry over, `scope` included, because a
mark has no default scope.

## Shape

**Data.**

- A `Mark` is a `Fact` without its key or origin: kind, identity kind, span and scope. No field
  has a default.
- A `Reading` is one mark with its file (`repo`, `rev`, `path`, `text`) and the record that printed
  it (`origin`). It mirrors `Located`.
- `admit` is one `zipIdx`/`filterMap` pass. The reading at position `i` gives the fact with id
  `i`, keyed by the text at its span, or nothing.
- `Evidence` is an edge and its chain. `chainOf` finds a derivation key's facts by id with
  `find?`, and `graph` is a `filterMap` over the resolver's edges.

**One source of truth.** Ids are positions, so `Admitted` relates a fact to its input through one
index, `rs[l.id]?`. Refusals are not a second output. They are the positions that `admit` leaves
out, and `admit_accounts` pins them in order (per single-source-of-truth).

**Encoded in types.** "No key crosses the wire" and "the worker names no origin" are facts of
`Mark`'s type, which has no such fields. A missing scope is a compile error, never `.runtime`
(per encode-lessons-in-structure).

**Validation at the boundary.** It lives in `admit`, between the worker's output and the facts.
Everything downstream takes `Located` (per boundary-discipline).

**Interface depth.**

- The runner calls two functions and sees three plain types and two statements. `chainOf` is
  public only because `graph` is exposed, and it has its own `iff`.
- Behind them sit the reading rule, the id assignment, the chain lookup and the proofs.
- Each in-scope function has one ordered `iff` that states its result on every input the threat
  model puts in scope: `eq_admit_iff`, `chainOf_eq_some` and `eq_graph_iff`. A reviewer of meaning
  reads three statements, not the code.

**What it does not do.** It decodes no bytes, anchors no `binds` target, checks no resolver and
speeds nothing up. It imports no Mathlib module.

## Synthesis decision

**Candidates.** Two runners each wrote a candidate, and both finished, so nothing dropped out.
Candidate A is the `opus` runner's, and candidate B is the `sonnet` runner's. Both stay in the
synthesis's working folder (`665-run-spec-design/candidate-opus/` and `candidate-sonnet/`), which
does not land in the repository.

**Convergence.** Both runners chose the same core, so those parts are taken as agreed:

- a `Mark` with the four fields and no key or origin
- ids that are positions, refused readings counted
- `text : String`
- `Evidence` as an edge and its chain
- a chain lookup by id with `find?` that never enumerates `derivations`
- the namespace `Mitos.Run`
- `graph_evidenced` for any sound resolver, and `graph_evidenced_impl` in `Proofs/Run.lean`

**Divergence.**

- The input: A is flat, one reading per mark. B is one reading per file with a list of marks,
  plus an `Occurrence` layer.
- Refusals: in A they are a complement, and B returns a `refused` list.
- `graph`: A uses a `filterMap`, and B a `map` with `chain : Option Chain`.
- How fully the theorems characterize the functions.

**The cross-judge** recommended A as the base, 24 to 20.

**The pick is A.** I read both candidates end to end and agree, for four reasons.

1. **Characterization.** A states each in-scope function with one ordered `iff`. B's theorems
   about `admit` state membership. Its `admit_admitted` is `l ∈ admit rs ↔ Admitted rs l`, so an
   `admit` that reorders its output satisfies all three of them. Only B's list-equality fixtures,
   `admit_chain` and `admit_accent`, refuse it. Build depth asks for a statement of the result on
   every input, because a fixture pins one input (#756, #759).
2. **One source.**
   - B's `refused` is a second output that has to agree with `admit`.
   - Its `Occurrence` adds a layer between readings and facts.
   - Its `Chain.facts` and `Edge.Backed` add names from a new file to existing core namespaces.

   A has three structures and five definitions. B's cut line lists four structures and eleven
   definitions.
3. **One index.** A's `Admitted` reads `rs[l.id]?`, and B's goes through `∃ o ∈ occurrences rs`.
4. **Proofs that carry to real Mathlib.** Both sketches were checked without real Mathlib.
   - A's proofs use `simp only` with listed sets. Several of B's use plain `simp`, which can stop
     proving once Mathlib's simp set is loaded.
   - B's `admit_accent` compares keys read from `"é sdk"` as `String`s under `decide`. With
     `--paranoid`, nanoda overflowed on that shape (`docs/process.md`, The acceptance gate, gate 6's
     nanoda note).

**Grafts.** Each was folded into A by hand.

1. **Uniqueness from Init (from B).**
   - `admit_wellFormed` now follows from `admit_accounts` with Init's `List.zipIdx_map_snd` and
     `List.nodup_range'`, as B proved its own. A's `public import Mathlib.Data.List.Sigma` goes.
   - A's other Mathlib lemma, `List.filterMap_congr`, which Init lacks at v4.36.0, gives way to
     five Init lemmas in one `rw` (after the attack pass; the synthesis first had a five-line
     private `filterMap_eq_self`).
   - `Run.lean` now names no Mathlib constant (`probe/ExtReach.lean`: 194 `Init` constants, 84
     core constants, none from a package), and the spec's import closure does not grow.
2. **The compiled-code line and the hand mutants (from B).** B's line listed the sources, showed
   with a grep that the sketch has none, and kept every source out of scope. Its reasons were the
   owner's reading and `run/check-evidence.sh`. Adapted here:
   - The grep stays, with `opaque` and the metaprogram commands (`elab`, `run_cmd`, `#eval`,
     `meta`) added. `noncomputable` is dropped from it: a noncomputable definition has no compiled
     code, so `run/` cannot call it.
   - Two checks are added. `probe/Attach.lean` shows that Lean itself refuses `implemented_by`,
     `extern`, `init` and `builtin_init` on `Run.admit` from another module.
     `probe/CompiledCode.lean` walks the closure from `admit`, `chainOf` and `graph`, as
     `MitosGate.WatchAudit` does for the Watch modules. It refuses a `csimp` swap declared in
     another core module, which the grep cannot see (mutants `c2` and `c3`).
   - Neither check runs in CI. The PR owner runs the grep and the probe by hand at the head. A CI
     step is a trust-infrastructure change, deferred to a follow-up that the owner merges.
   - B's mutants `n1`, `n3`, `n4`, `n6` and `n7` were adapted to A. `n4` became `n4′`, because A's
     `graph` already drops an edge with no chain, which is what B's `n4` did. Two reorder mutants
     (`r1`, `r2`) and two compiled-code mutants (`c1`, `c2`) were added.
   - B's `n5` and `n8` edit its `refused` and `occurrences`, which A does not have. `n2` and `n9`
     (a constant origin, and lost fields when a key is empty) were not run.
3. **Fixtures through the real resolver (from B).**
   - B's `graph_resolve_chain` is ported to flat readings in the unlocked `Proofs/Run.lean`. Through
     `Impl.resolve`, its three readings give `Spec.Chains.chain` and its one bound edge. So
     `graph_evidenced_impl` is not true only because a graph is empty.
   - The first mutant pass found no fixture that refused `n3`, a lookup by position. So
     `graph_resolve_gap` was added: a refused reading between two facts, and an edge that finds
     facts 0 and 2 by id.
   - Both fixtures use ASCII text only and plain `decide`. Their module took 638 ms in the
     stand-in.
4. **No default scope (the root's call, as in B).** A's `scope : Scope := .runtime` goes. A
   runner that forgets to read the printed scope no longer compiles, so a missing scope never
   becomes `.runtime`.

**Rejected.**

- From A: the Mathlib import and `filterMap_congr` (graft 1), and the default scope (graft 4).
- From B:
  - Readings grouped per file, the `Occurrence` structure, `occurrences` and
    `occurrences_spec`. Every statement would carry two indexes, and flattening is one `flatMap`
    in the runner.
  - `refused` as an output, because the complement of the admitted ids is the one source.
  - `_root_.Mitos.Chain.facts`, `_root_.Mitos.Edge.Backed` and `sound_iff_backed`. They add names
    to existing namespaces. `sound_iff_backed` is `Iff.rfl`, a guard on `Sound`'s value, which
    the lock already pins.
  - The membership-only statements, the plain `simp` calls and `admit_accent`'s `String`
    compare (reasons 1 and 4).
- Kept open: B's `graph`, a `map` with `chain : Option Chain`. It changes the meaning of a spec
  definition, so it is measured and left to the owner ([`OWNER-CALLS.md`](OWNER-CALLS.md), call 1;
  What stays with the user, Spec approval). The default is A's `filterMap`.

**The attack pass.** A `sonnet` agent that did not write the design ran the attack pass and
edited nothing. Its four blocking findings are folded in:

1. **The grep's filter.** It dropped any line that ended in `:@[expose] public section`, so a
   trailing comment hid a line. The filter now drops a line only when its text is exactly
   `@[expose] public section` (mutant `grepbypass`).
2. **The probe's reach.** It claimed every module that `run/` imports and imported three, so a
   `csimp` swap in `Impl/Impact.lean` passed it (mutant `c3`). It now imports every module under
   `core/Mitos/` and fails on a file there that it does not import.
3. **Two conjuncts of `EveryEdgeEvidenced`.** Neither its `Admitted` conjunct nor the binding in
   it was pinned by a theorem or a fixture. The locked theorem `graph_chain_facts_read` now
   states the reading of every chain fact apart from `EveryEdgeEvidenced`, and the locked fixture
   `forged_chain_not_evidenced` is false if `EveryEdgeEvidenced` drops the conjunct or checks only
   a chain's two ends (mutants `l4` and `via`). Its bound chain is `Spec.Chains.chain` with the
   binding moved to another path, so `Run.lean` imports `Spec.Chains`, and `chainReadings` moves
   from `Proofs/Run.lean` into the locked `Examples`.
4. **`core/Mitos/Proofs/README.md`.** Its one line says the folder proves that `Mitos.Impl` meets
   the Challenge, which is wrong once `Proofs/Run.lean` lands. The task's `touches` now name it,
   with the new line.

Of its minor findings, the task file now lists as out of scope, each deferred to P3-007: the fields
a worker prints beyond the key, a span of length 0, duplicate or out-of-order marks, and a worker
that prints many marks for one large file. `checks:` gains `mitos-mutants --prepare`, which the
check matrix asks for on a change to the proofs. The private `filterMap_eq_self` gives way to Init's
lemmas. The other minor findings are in the PR's follow-up issue,
[#1034](https://github.com/kitimark/mitos/issues/1034).

**The local review.** The drift, pin and scope reviewers read the design PR's head before it
opened. The pin reviewer found parts of the probe and the grep that no case reached. Each part now
has a case that turns its deletion red, or a stated reason why none can (`sketch/CHECK.md`, Which case pins
which check):

- `c4`, a `csimp` swap of `Span.text`, reached only by the walk past the three roots; `c5`, the
  swap of `graph`; `c6`, `@[extern]` on `Span.text`; `c7`, an `@[init]` constant that `admit`
  reads; `c8`, a `partial def` that `admit` calls, which the twin test refuses.
- `emptyMitos`, the probe run from a directory with an empty `Mitos/`, for the run-directory test.
- One plant per word of the grep. `implemented_by`, `extern` and `csimp` left the grep: each is an
  attribute, which `@\[` or `attribute` already catches, so no plant could pin them.
- The probe's own `unsafe` and `partial` tests are gone. The kernel refuses a safe definition
  that uses either, so the walk meets a partial constant only as a twin and never an unsafe one,
  and no case could turn the two tests on.
- `probe/Usage.lean` checks that no field of `Mark` has a default (`scope-default`).

**Verification** ([`sketch/CHECK.md`](sketch/CHECK.md)).

- The build of `Mitos.Core.Spec.Run`, `Mitos.Core.Spec`, `Mitos.Proofs.Run` and
  `Challenge.Resolver` exits 0: 47 jobs, 6.6 s from an empty `.lake`, one run. It ran on core's
  own sources at `23f8268`, where `core/` is as at `1e56275`, with five Mathlib modules as
  stand-ins, because no Mathlib `.olean` was reachable.
- Neither new file has a `sorry` or a `native_decide`. All 18 new theorems use only `propext`,
  `Quot.sound` and `Classical.choice`.
- `statements.lock` gains 51 lines and no `ext` line, and no existing line moves
  (`probe/Listed.lean`, `probe/ExtReach.lean`). The real `lake exe mitos-gate lock` did not run.
- The grep prints no line. `probe/CompiledCode.lean` imports the 23 core modules and passes: it
  walks 52 core constants, with one recursion twin that Lean wrote, `Mitos.splitBytes._unsafe_rec`.
- Thirteen hand mutants were run, as in the table below, and the local review added 18 cases:
  `c4` to `c8`, `scope-default` and one grep plant per word (`g-*`).
  - Each of the nine that change meaning is refused by a spec theorem whose statement is false on
    it. Six of the nine are also refused by a fixture through `Impl.resolve`.
  - The compiled-code mutants `c1` to `c6` pass every theorem and fixture, `c7` and `c8` fail
    only proofs that the kernel cannot see through, and the probe refuses all eight. The grep
    catches `c1`, `c7` and `c8`, the ones in `Run.lean`.
  - The grep's filter prints the line of `grepbypass`, which the synthesized filter dropped.
- B's `graph` shape, applied to this sketch, builds with 0 `sorry`. Owner call 1 gives its cost.

| Mutant | Edit | Spec refusers, false on it | `Impl.resolve` fixtures | grep | probe |
|---|---|---|---|---|---|
| `n1` | dense ids | `admit_admitted`, `admit_accounts`, `admit_readings` | `graph_resolve_gap` | none | pass |
| `n3` | `chainOf` by position, not by id | `chainOf_eq_some` | `graph_resolve_gap` | none | pass |
| `n4′` | `graph` also drops the bound edges | `graph_keeps_edges` | `graph_resolve_chain` | none | pass |
| `n6` | `chainOf` swaps binding and provision | `chainOf_eq_some` | `graph_resolve_chain` | none | pass |
| `n7` | every id is 0 | `admit_admitted`, `admit_accounts`, `admit_readings` | both | none | pass |
| `r1` | `admit` reverses its output | `admit_accounts`, `admit_readings` | both | none | pass |
| `r2` | `graph` reverses the edges | `graph_keeps_edges` | none | none | pass |
| `l4` | `EveryEdgeEvidenced` drops its `Admitted` conjunct | `forged_chain_not_evidenced` | none | none | pass |
| `via` | `EveryEdgeEvidenced` checks the chain's two ends only | `forged_chain_not_evidenced` | none | none | pass |
| `c1` | `@[implemented_by]` on `admit` | none | none | line 30 | refused |
| `c2` | a `csimp` swap of `admit` in `Impl/Resolve.lean` | none | none | none | refused |
| `c3` | the same swap in `Impl/Impact.lean` | none | none | none | refused |
| `c4` | a `csimp` swap of `Span.text` in `Impl/Impact.lean` | none | none | none | refused |
| `c5` | a `csimp` swap of `graph` in `Impl/Impact.lean` | none | none | none | refused |
| `c6` | `@[extern]` on `Span.text` in `Core/Fact.lean` | none | none | none | refused |
| `c7` | an `@[init]` constant that `admit` reads | `admit_accounts`, proof only | none | lines 26, 28 | refused |
| `c8` | a `partial def` that `admit` calls | three, unprovable | both, unprovable | line 26 | refused |
| `grepbypass` | a comment after `@[expose] public section` | none | none | line 5 | pass |
| `scope-default` | `Mark.scope` gets a default | none | none | none | pass; `probe/Usage.lean` refuses |
| `g-*` | one plant per word of the grep | not run | not run | its line | not run |

The probe imports `Proofs/Run.lean`, so on a mutant whose proofs fail it ran with them replaced by
`sorry`. Lean keeps a failed theorem with `sorry` and goes on, so the table lists the first
theorems whose own proofs fail and whose statements are false. `eq_admit_iff` is also false on `n1`, `n7` and `r1`, and `eq_graph_iff` on `n3`, `n4′`, `n6`
and `r2`. `CHECK.md` also lists the theorems that only lose their proof script, such as `mem_graph`
on `n4′` and `r2`, and the witnesses that show `forged_chain_not_evidenced` false on `l4` and `via`.

## Tradeoffs accepted

- **Id gaps.** We accept gaps at refused readings in exchange for ids that name their input
  position whatever else is refused, and a one-index `Admitted`. With no refusal, the ids are
  `0..n-1`, as `Score.ingest` numbers them today.
- **The file's text in every reading.** We accept that each reading repeats its file's text, one
  shared `String` at run time, in exchange for a flat input and one index in every statement.
- **Dropped edges.** We accept that `graph` drops an edge whose key names a missing fact, which
  only an unsound resolver or ill-formed facts can produce. In exchange, evidence always holds a
  chain and the call takes no proof argument. `graph_keeps_edges_impl` shows that the real
  resolver loses no edge. This is owner call 1.
- **Naive speed.** We accept O(marks × file size) for `admit` and O(edges × facts) for `graph`, in
  exchange for definitions read in one screen. Faster ones come with equivalence proofs in the
  deferred resolver-at-scale work.
- **The plugin's key is gone.** `admit` never sees it, so the scorer loses its key compare. In
  exchange, "no key" is a type fact. For an accepted plugin, `Anchored` makes the two equal
  (deferred to P3-007).
- **No default scope.** We accept that every producer of a mark states its scope, in exchange for
  never reading a missing scope as `.runtime`.
- **57 lock lines** at the row's head, 19 of them fixtures, in exchange for fixtures that a
  weakened statement breaks (the sketch had 51 and 13; the row's PR adds six fixtures, Deviations
  3 of the task file). `eq_admit_iff` also breaks if any conjunct of `Admitted` is dropped,
  `forged_chain_not_evidenced` if `EveryEdgeEvidenced` stops checking a chain's facts, and one of
  the six if it drops any other conjunct.
- **A public `chainOf`.** It is a locked definition with its own `iff`, because the module system
  refuses a private definition inside the exposed `graph`.
- **A spec file that imports another's fixtures.** `Run.lean` imports `Spec.Chains` for its
  bound chain, in exchange for one chain that the locked fixture and `graph_resolve_chain` share.
  `Spec.lean` already imports `Chains`, so the spec's closure does not grow.
- **Unlocked real-resolver fixtures.** `graph_resolve_chain` and `graph_resolve_gap` sit in
  `Mitos.Proofs`, outside the lock. A spec file that imported `Impl.resolve` would make the
  implementation part of the spec. `lake build` and `lake check` still check them, and the locked
  `graph_readings` covers every sound resolver.
- **Compiled code checked by hand.** We accept that the grep and the probe run once per head, by
  hand, until a CI step lands, in exchange for keeping this row out of `gate/` and `.github/`.
  Until then, `run/check-evidence.sh` shows a compiled `admit` that misreads a key, but not a
  dropped fact or edge.

## Alternatives considered

1. **`Mark := Fact`, with the key ignored.** It needs no new type, but "no key" would be a
   convention that a builder can break by reading the field. The meaning would live only in prose.
2. **`origin` in the mark.** An untrusted worker could then claim `humanDeclared`. The runner knows
   which record printed the marks.
3. **Grouped input**, a file with its marks and ids as offset plus index. Every statement carries
   two indexes, and uniqueness needs its own proof. Flattening is one `flatMap` in the runner.
4. **Dense ids** (filter, then `zipIdx`). `Admitted` would have to count the readable readings
   before a position, and every id would move when an earlier mark is refused.
5. **An admission result with `admitted` and `refused`.** The refused list is the complement of
   the admitted ids. Returning it adds a second source that must agree with the first, and more
   lock lines.
6. **Proof-carrying evidence**, `graph R hs fs` over `attach`. It contradicts the plan's
   `Run.graph Impl.resolve` and makes every caller pass a proof. `Option` evidence is owner call
   1.
7. **Chains through `(derivations fs).find?`.** It is correct, but it enumerates a quadratic to
   cubic list per edge.
8. **`ByteArray` text, decoded inside `admit`.** It adds a refusal reason (not UTF-8) to the spec,
   and no plugin can read such a file anyway (`Extractor.run : String → List Fact`).
9. **A CI step for the compiled-code probe, in this row.** It is the real check, but it lives in
   `gate/` or `.github/`, which this row must not touch and which the owner keeps. It is a
   follow-up.

## Open questions and risks

The owner's question, with the rule that leaves it to them:

- **Spec approval** (What stays with the user, Spec approval). Is this the meaning you want?
  `spec-approved` on the row's PR settles every definition and statement in it. One choice has a
  measured alternative: should `graph` drop an edge whose key names a missing fact (the default),
  or keep it with `chain : Option Chain`? See [`OWNER-CALLS.md`](OWNER-CALLS.md), call 1.

Risks:

- **The real build has not run.** The sketch was checked against core's sources with five
  Mathlib stand-ins, because the proxy refuses the Mathlib cache host. The risks are a tactic
  difference or instance resolution under Mathlib. Every `simp` is `simp only` with a listed set,
  and `Run.lean` names no Mathlib constant. The builder's first step is `cd core && lake exe cache
  get && lake build`.
- **`--paranoid`.** No spec fixture compares a `String` built from the non-ASCII file, and the
  `Proofs` fixtures use ASCII only. `lake comparator --paranoid` has not run on them.
- **`decide` time.** The `Proofs/Run.lean` module, with its two fixtures, took 638 ms in the
  stand-in (one run). If they are slow against real Mathlib, the PR owner drops them and says so
  in the PR body.
- **Compiled code after this row.** A later PR could add a `csimp` swap in `core/Mitos/Impl/` or
  `run/`, neither of them an owner-kept path. No CI step would refuse it until item 1 of
  [#1034](https://github.com/kitimark/mitos/issues/1034) lands (task file, deferrals).
- **A plan line this row makes wrong.** Plan `:289-293` names Mathlib's
  `List.nodup_zipIdx_map_snd` for ids that are positions, and the proofs now use Init's lemmas.
  The row's PR must not touch `plan/`, so a plan PR opened beside it fixes that line and the stale
  "Waits for" text at `:74-102`. The owner merges it (What stays with the user, Agent rules and
  plans).

## Next implementation step

The attack pass ran, and its findings are folded in (Synthesis decision, The attack pass). The
row's PR starts from `main` with the sketch's four files under `sketch/core/`, and its first
command is `cd core && lake exe cache get && lake build`.
