# The gate from first principles

A design exploration, not a plan. If we wrote `mitos-gate` again from nothing, what would we build?
It starts from the one claim an accepted plugin must carry, derives the trust boundaries from that
claim, and then maps today's gates 0–7 onto the result. The last sections list the spikes that
would decide it and a migration that keeps `main` green throughout.

Written on 16 Dec 2026 against `main` at `0a2c943`.

## 1. Where we are

| Area | Lean lines (`gate/MitosGate/`) | What it is for |
|---|---|---|
| Acceptance: Accept, AcceptAll, Lint, Built, BuiltScan, Corpus, Worker, Outcome, Loaded, Surface | ≈ 6 000 | judging a plugin (the product) |
| Sandbox, SandboxCli, RunBoundary | ≈ 1 400 | isolation |
| Locks, imports, ContentId, IndexMod | ≈ 2 700 | pinning meaning |
| Cheats*, ShardAggregate, Suites*, Parallel | ≈ 5 900 | the test harness |
| Workflow*, Yaml (plus the vendored `l4yaml`) | ≈ 4 000 + vendor | governing CI itself |

That is about 22 000 lines of Lean in one linked binary, plus about 6 400 lines of shell and Python
under `gate/` and `.github/scripts/`, and 103 cheat cases. Every lane runs that one binary, so
any change under `gate/` runs every lane (`docs/process.md`, Lane selection).

One measurement frames everything below. Each cheat case's `expect` has a `comparator_only` line:
how the case ends with gate 1 (lint) skipped. Tallied at `0a2c943`:

| With lint skipped | Cases |
|---|---|
| rejected at gate 0, 2, 3, 4, 5, 6 or 7 | 88 |
| rejected (no gate named) | 1 |
| **accepted** | **14** |

The 14 that only lint stops are `eval_command`, `lib_aesop_add_rule`, `lib_dyadic_interval`,
`lib_dyadic_interval_query`, `lib_qed_try_tactic`, `lib_qed_try_term`, `lib_trace_term`,
`model_lake_config`, `plugin_dotdot_surface`, `plugin_import_all`, `plugin_meta_import`,
`plugin_no_expose`, `plugin_not_a_module` and `plugin_register_try_tactic`. Every one of their
`why=` lines says the same two things: the plugin's theorems are true ("every later gate accepts
the plugin"), and the file either runs code while Lean elaborates it or uses a form outside the
house style. None of them produces a wrong verdict. They are guarded because of one sentence in
`docs/process.md`:

> Gate 2's built check catches compiled code that differs from the kernel-checked definitions by
> any route, but not code that ran during the build, so gate 1's closed lists and bans stay the
> only guard against that.

That sentence is the actual load-bearing problem, and lint is an expensive way to hold it: an
allowlist over the whole Lean language plus every pinned library's spellings (Mathlib's
`dyadic_interval`, core's `∎`, Aesop's `add` clause), which grows with each toolchain or Mathlib
bump. #153's thirty commits are the same pattern in bash.

## 2. The claim

An accepted plugin `P` for model `M` at toolchain `T` must make this true:

> **(C)** The binary that `mitos-run` executes for `P` computes, on every input, exactly the
> function `P.extractor` whose kernel term satisfies `Anchored`, `SoundWrt M` and `CompleteWrt M`;
> those statements are the Mitos-owned obligations with nothing added or weakened; their proofs
> check in independent kernels under the three standard axioms; `M` is the locked model and is
> adequate on its golden files; and `P` agrees with the oracle on `M`'s corpus.

Split it by what can go wrong:

1. **Statement integrity.** What was proved is the obligation, not a look-alike.
2. **Proof integrity.** The proof is a proof (kernels, axioms).
3. **Execution integrity.** What runs is what was proved about.
4. **Model integrity.** The model is the reviewed one and fits its examples and corpus.
5. **Host integrity.** Judging one plugin cannot change the judgment of anything else, or the
   machine, or CI.

Statement and proof integrity are what the comparator and the kernels already do well, and they do
not care how a proof term was produced. Model integrity is gates 0, 6 and 7 plus owner review.
Host integrity is isolation. **Execution integrity is the only one that today depends on what the
source text looks like**, because the worker binary is built in the same Lake build in which the
plugin's own elaboration-time code ran.

## 3. Principles

1. **Two channels, two trust levels.** Code that will run in production is a different thing from
   code that convinces the kernel. Give them different builds.
2. **Isolate, then re-check.** Untrusted work happens in a box whose only output is data. The
   trusted side reads that data with a total parser and re-checks it. Nothing the box wrote is
   believed because the box wrote it. (`docs/process.md` already says this: "Enforce it by
   isolation … A token ban adds defence in depth.")
3. **Closed worlds are enumerated from the source of truth, not written by hand.** A closed list
   of syntax kinds is generated from the pinned toolchain's parser tables, and a test fails when a
   bump adds a kind that is on neither list.
4. **Generate, don't parse.** Where the gate controls both ends (locks, workflows, the Challenge),
   it writes the artifact from a typed value and checks equality, instead of parsing what someone
   committed.
5. **A verdict is a pure function of content hashes.** `verdict : Inputs → Verdict`, where
   `Inputs` is a manifest of hashes (toolchain, spec lock, model lock, plugin bytes, corpus, gate
   component). The IO shell gathers inputs and runs boxes. Everything else is Lean with theorems.
6. **Each property names its enforcer, and the cheat corpus is indexed by property.** A case
   says which property it attacks and which stage must stop it; the ablation rule from Security
   fixes stays.
7. **The product gate and the repository's governance are separate programs.** They have
   different attackers and different change rates.

## 4. The architecture

```
             untrusted                               trusted
  ┌──────────────────────────────┐
  │ Code box (clean)             │   code.export ─┐
  │  Plugin/Code.lean,           │   worker bin ──┼──► Judge (pure)
  │  Models/X.lean               │                │     • parse exports (total parser)
  │  closed grammar, no user     │                │     • replay in ≥2 kernels
  │  code runs while building    │                │     • Challenge := gen(obligations,
  └──────────────────────────────┘                │         code.export, model.export)
  ┌──────────────────────────────┐                │     • compare kernel terms
  │ Proof box (hostile)          │   proof.export ┘     • axioms
  │  Plugin/Proofs.lean,         │                      • adequacy, corpus results
  │  Models/X/Adequacy.lean      │                      │
  │  anything goes; Code oleans  │                      ▼
  │  read-only; no network       │                 Receipt {input hashes, verdict}
  └──────────────────────────────┘
  ┌──────────────────────────────┐
  │ Corpus box                   │ ◄── worker bin from the Code box only
  │  runs the worker per case    │ ──► facts per case → Judge
  └──────────────────────────────┘
```

### 4.1 The Code channel

A plugin is two modules. `Plugin/Code.lean` holds the definitions that run: the extractor and its
helpers. `Plugin/Proofs.lean` imports it and proves the obligations.

The Code module is written in a **closed grammar**: `module`, `public import` of the Code
channel's roots (`Mitos.Core`, the model, the pinned libraries' computational modules), `def`,
`abbrev`, `structure`, `inductive`, `deriving` from a fixed list, `termination_by`, and
`decreasing_by` with a fixed tactic list. No attributes, no commands outside the list, no syntax
declarations, no `meta`, no `set_option`. The grammar is checked by Lean's own parser at the
pinned toolchain (as lint already does through `MitosGate.Loaded`), but the list is small and
generated (principle 3): the gate enumerates every command and attribute kind the Code channel's
imports make reachable and fails if one is unclassified.

The Code box builds that module and links the worker. Because the grammar admits no user-written
elaboration-time code, **no untrusted code runs during the build that produces the worker**. That
removes the caveat quoted in section 1 by construction. Gate 2's built check stays, unchanged, as
a second line: it reads the Code module's `.olean` and refuses `implemented_by`, `extern`,
`unsafe` recursion and extensions off its list, which the grammar should already make impossible.

Models get the same split: `Models/X.lean` (the `Holds` definitions) is Code-channel, and
`Models/X/Adequacy.lean` is Proof-channel. `Models/X/Examples.lean` stays literal data.

### 4.2 The Proof channel

The Proof box elaborates `Proofs.lean` and `Adequacy.lean` with **no lint at all** beyond the
module header and the import table. It may run `#eval`, `native_decide`'s compiled code, `try?`,
`inclusion`, Aesop rules, `trace` with any term. It sees the Code oleans read-only, has no
network, has limits on time, memory and processes, and its only output is an export file.

The judge then does what gates 3–5 do today: replays the export in independent kernels, generates
the Challenge from the Mitos obligations and the **Code channel's** export (so a proof cannot
re-define the extractor it talks about), compares kernel terms, and checks axioms. If the Proof
box ran arbitrary code, the worst it can do is write a wrong export, which fails replay or
comparison.

What lint still has to reject in Proofs: `native_decide` does not need a ban, because its proof
rests on an axiom outside the three and gate 4 already refuses it (the `native_decide` cheat case
ends `reject@4` with lint skipped). `import all`,
`meta import` and a missing `module` header become harmless when the Challenge is generated from
the Code export: the proof may read what it likes. They can stay as warnings for house style.

### 4.3 The judge

One pure function over parsed exports and corpus results, with theorems such as:

- `verdict_accept_iff`: `verdict i = .accept` iff every check holds, each check stated as a
  `Prop` over `i`.
- `challenge_from_code`: the generated Challenge mentions only constants whose kernel terms come
  from `i.code` and `i.model`.
- `verdict_hash_stable`: two inputs with equal hashes give equal verdicts (the function reads
  nothing else).

The IO shell runs three boxes and one comparator call and writes a receipt. Today's `Outcome`,
`Corpus` and parts of `Accept` are already shaped this way; the change is that `Accept` stops
being the place where IO and decisions interleave.

### 4.4 Receipts and caching

A receipt is `{toolchain, statements.lock hash, models.lock hash, plugin hash, corpus hash, gate
component hash, verdict}`. `examples/acme/accepted/*.json` is already most of this. Two things
follow:

- **Incremental CI by content, not by path table.** A lane re-runs a judgment when its input
  hashes changed. The hand-maintained area table in `Workflow/CiSelect.lean` becomes a derived
  fact. The base-selects rule survives: the hashing code comes from the base commit.
- **Cache safety by key, not by ban.** `LAKE_NO_CACHE=1` exists because a cache could carry an
  unjudged build. With the Code box building from a key that includes every input hash, and
  cache entries written only by runs on `main`, a PR can read but not poison. Whether that is
  worth the complexity is a cost question for spike S4, not a principle.

### 4.5 Governance as a separate program

`Workflow/*`, `Yaml/*`, the vendored YAML parser, the land command and the app-token checks
protect "CI checks what it says it checks". They change for different reasons than the acceptance
gate, and today a change to them runs the cheat corpus.

From first principles:

- Move them to their own package and executable, `mitos-ci`, with its own lanes.
- **Generate the workflows instead of parsing them** (principle 4): the workflows are a Lean value,
  a total printer writes the YAML, and the check is `committed = print(value)`. The pin, placement,
  no-cache and shape checks become theorems about the value. The YAML parser then only needs to
  exist, if at all, as a differential test of the printer.
- Prefer GitHub's own controls where they are the source of truth (rulesets, required checks from
  the base branch), and keep in Lean only what GitHub cannot express. This is an owner decision:
  it moves some guarantees from code in the repo to settings outside it.

### 4.6 The cheat corpus by property

Each case gets `property=` (one of the five in section 2, or a named sub-property) and
`stage=` (Code grammar, Proof box isolation, judge check, corpus). Then:

- The question "is every property pinned?" is a query, not a review.
- Spelling variants (another library macro that expands to a banned tactic) stop being cases at
  all for the Proof channel, because the Proof channel bans nothing. For the Code channel they are
  generated from the parser tables: one generated case per reachable kind that the grammar
  refuses.
- 27 of today's 103 cases carry a `guards=` line, a lint rule they pin; 14 of those are the cases
  only lint stops. Those for Proof-channel spellings would retire with the lint they pin.
  Retiring a case weakens a check on paper, so it is a spec change for the owner (kitimark-mode,
  Rounds), and each retirement names the isolation property that now covers it.

## 5. What happens to each gate

| Today | Becomes | Why |
|---|---|---|
| 0 provenance | stays, in the judge's input manifest | pure checks on paths and pins |
| 1 lint | **shrinks** to the Code grammar plus the import table; gone for Proofs | elaboration-time code in Proofs cannot reach the worker |
| 2 sandbox build | **splits**: Code box (clean, builds the worker) and Proof box (hostile, exports only); built check stays on Code | execution integrity by construction, checked twice |
| 3 statements | stays; Challenge generated from the Code export | a proof cannot restate the extractor |
| 4 axioms | stays | catches `ofReduceBool`, `sorryAx` and the rest |
| 5 kernels | stays | |
| 6 model adequacy | stays; model `Holds` moves to the Code channel | model elaboration stops running untrusted code (`core_build_write`, `model_lake_config`) |
| 7 corpus | stays; worker comes only from the Code box | |

The 14 lint-only cases map as follows: `eval_command`, the six `lib_*` cases,
`plugin_register_try_tactic` and `model_lake_config` are elaboration-time code, which is legal in
the Proof channel and a grammar error in the Code channel. `plugin_import_all`,
`plugin_meta_import`, `plugin_no_expose`, `plugin_not_a_module` and `plugin_dotdot_surface` are
form; the first four stop mattering once the Challenge comes from the Code export, and
`dotdot_surface` stays an import-table rejection.

## 6. What it does not fix

- **Lean compiler bugs.** If the compiler miscompiles a kernel-faithful definition, the Code box
  ships the wrong code. Gate 7's corpus and the nightly differential run stay the only guard. A
  stronger guard (evaluating the extractor by kernel reduction on sampled inputs and comparing)
  is possible and slow; spike S5 prices it.
- **Divergence the kernel cannot see.** `runtime_diverges` (stack overflow in compiled code)
  remains a corpus-time and run-time resource question.
- **Model adequacy.** A lookup-table model still passes gate 6; gate 7 and the owner's review of
  `Holds` carry that, exactly as today.
- **Kernel bugs** in all kernels at once.
- **The box itself.** Host integrity rests on `bwrap`, user namespaces and read-only mounts. The
  Proof box is a bigger target than today's sandbox because it now admits arbitrary code by
  design. Its threat model has to be written first (section 8, step 1).

## 7. Spikes that decide it

Each spike has one question and a pass condition. All of them can run on a branch without
touching trusted paths.

| Spike | Question | Passes when |
|---|---|---|
| S1 split | Can acme's `ToyRequire` and `GoMod` plugins be split into Code and Proofs with the proofs unchanged in substance? | both pass today's gate after the split, and Code uses only the proposed grammar |
| S2 grammar | Is the Code grammar enough for real extractors (Phase 3 plugins), especially well-founded recursion with `decreasing_by`? | the Phase 3 plugins written so far fit it, or the missing forms are listed |
| S3 hostile Proofs | Does the Proof box hold against the 14 lint-only cases plus the build-write cases (`core_build_write`, `model_lake_config`, `model_package_override`) with lint off? | every case is rejected or accepted with a correct verdict, and the worker's hash is identical with and without the case's Proof file |
| S4 receipts | What would content-keyed caching save on a typical PR and on a gate change? | a cost table with run count, spread and flags, per Done means verified |
| S5 reduction check | How slow is kernel-reduction evaluation of the extractor on corpus cases? | numbers per case; decides whether it is a nightly-only check |
| S6 generated workflows | Can `ci.yml` be printed from a Lean value with today's checks as theorems? | `committed = print(value)` holds for every workflow |

S3's "worker hash identical" test is the one that would show the central claim: the Proof
channel cannot reach what runs.

## 8. Migration

A rewrite from nothing would throw away 103 cheat cases' worth of hard-won knowledge and months of
green CI. The same end state is reachable as a strangler, one owner-merged PR per step, with
`main` green at each:

1. **Threat model PR.** Write the five properties, the attacker (plugin and model author; the
   Proof box runs their code) and the closed in-scope list, before any check changes. Add
   `property=` to every existing cheat case.
2. **Split acme** (S1) behind a flag: the gate accepts both the one-module and the two-module
   layout; the two-module layout builds the worker from Code only.
3. **Code grammar** as a new lint profile, generated from the parser tables, applied to Code
   modules only. Proof modules keep today's lint for now.
4. **Challenge from the Code export.** Once this lands, the form cases lose their reason.
5. **Drop lint on Proofs**, case by case, each retirement naming the property that now covers it
   and showing S3's run. This is the step that removes the spelling treadmill.
6. **Make the two-module layout the only one.**
7. **Separate `mitos-ci`** from `mitos-gate` and, if S6 passes, generate the workflows.
8. **Receipts and content-keyed lanes**, if S4's numbers justify them.

Steps 1–6 are the product change and touch `gate/`, `eval/cheats/` and `core/`; all of them are
owner merges. Step 7 is independent and can run in parallel.

## 9. Recommendation

Do not rewrite. Adopt the two-channel split (principles 1 and 2), because it is the one change that
turns the gate's open-ended problem, "which Lean spellings run code", into a closed one, "which
forms may a definition file use", and it closes the build-time hole that lint alone holds today.
Start with S1 and S3; if S3 shows the worker hash unchanged under every hostile Proof file, the rest
of the migration is mostly deletion. Treat the governance split and receipts as separate,
optional tracks decided by their own numbers.
