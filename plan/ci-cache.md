# CI verdict cache, per Lean module

**Status.** Design, 24 December 2026. It replaces the first design, which cached whole CI checks. Stage
1 (the nightly and the L4YAML pin) is built in #1514. Nothing below is built. The owner asked for this
version on 24 December 2026: small units linked by their dependencies, as golangci-lint does it.

**Goal.** A pull request re-checks a unit only when the unit, or something it depends on, changed. A
theorem says that the result equals a full run. The nightly uses no cache.

## Answer

Yes, for most of the test time. The rule is the one golangci-lint uses:

| | golangci-lint | Here |
|---|---|---|
| Unit | a Go package | a test suite, cheat case, plugin or mutant case |
| Follows | Go imports | Lean imports |
| Key | hash of own files and the keys of all imports, transitively (`HashModeNeedAllDeps`) | the same |
| Salt: a change re-checks all | linter binary, settings, `go.mod`, Go environment | toolchain, pins, `ci.yml`, `ci-lane.sh`, setup |
| Stored | the package's issues | only "this key passed" |

Source: [`cache.go`](https://github.com/golangci/golangci-lint/blob/main/internal/cache/cache.go),
[`runners_cache.go`](https://github.com/golangci/golangci-lint/blob/main/pkg/goanalysis/runners_cache.go) and
[`run.go`](https://github.com/golangci/golangci-lint/blob/main/pkg/commands/run.go).

There is one real difference. A linter looks at one package and nothing else. Most checks here also run
a program built from this repository, such as the gate, and read files. So a unit depends on three
things: its module's imports, the gate commands it runs, and the files it reads.

Lake already works this way for compiling. This design does the same for checking.

## What it would save

A replay of the last 200 merges to `main`, with each merge's real import graph. Test work is the sum of
the units' own times; all 279 units take 78 minutes.

| | Test work, median | Test work, mean | Runner time, mean | Longest lane, median |
|---|---|---|---|---|
| Today | 72 min | 63 min | 30.8 min | 323 s |
| First design, whole checks | 54 min | 41 min | 18.8 min | 231 s |
| Per module, gate binary as one input | 51 min | 36 min | 17.8 min | 231 s |
| **Per module, following each gate command** | **16 min** | **29 min** | **15.0 min** | **231 s** |

- **The gain is in work, more than in waiting.** Runner time halves, but the longest lane falls only
  28%, because one slow unit still sets it. `Extract` alone takes 191 s. Splitting it, `Packages` and
  `SandboxProbes` brings the median to 196 s, against 280 s for today's rule with the same split.
- **Half of all merges rerun at most 10% of the units.** 9% rerun none, and 20% rerun almost all.
- **Following each gate command matters most.** If the gate binary counts as one input, any gate change
  reruns everything that uses it, and most of the gain is lost.
- **A few files cost the most:** `ci-lane.sh`, `Accept.lean`, `gate/Main.lean` and the root
  `lakefile.toml`. Splitting them later raises the hit rate with no change to this design.

These are estimates. Unit times are medians of 10 green PR runs of 23 and 24 December for suites, and one
run for cheat cases. Some are assumed: 85 s for a plugin (one run, five at once), 150 s for the runner
suites together, and equal shares for mutant cases. I listed by hand which files each suite reads. The
model leaves out queueing, `build` (63 s), `rules` and `prove`. It counts a unit as rerun when its key
differs from the parent commit's.

## Design

### One graph

Every node has a name, a text and a list of what it depends on:

- **Lean module:** depends on the modules its header imports. Mathlib and other packages are in the salt.
- **Data file:** depends on nothing.
- **Gate command,** such as `extract`: depends on its root module and `gate/Main.lean`.
- **Unit:** depends on its module or case folder, the test driver, the commands it runs, the files it
  reads, and the salt.

`key(node) = SHA-256(name, text, dependency names, dependency keys)`. The text
of a file includes its mode. A missing file or a cycle gives no
key, and a unit with no key runs.

### Units

| Units | Count | Depends on, besides the salt |
|---|---|---|
| `lake test` suites | 55 | the suite's imports, its commands, its files |
| Cheat cases | 113 | the case, `ToyRequire` and its model, `Mitos.Core`, the judging commands |
| Plugins (`accept`) | 5 | the plugin, its model and corpus, `Mitos.Core`, the judging commands |
| Mutant cases | 93 | the case, the resolver's or the JSON codec's modules, the mutant runner |
| Core contracts | 2 | the resolver's or the JSON codec's modules, `CoreContract` |
| Scorecard fixtures | 3 | the fixture, the scorer, the resolver, the plugins, the judging commands |

The other 8 units are whole checks (What must stay whole).

`accept` already follows imports: gate 0 keeps only the core files that a plugin reaches
(`Surface.surfaceClosure`).

### Why a command's modules are enough

All commands are linked into one binary, so a change to any module changes its bytes. But a command can
only call code that its module imports. Three things could break that, and each needs a check:

- **Code that runs at start-up.** The `Audits` suite already refuses an initializer in a gate module.
- **Link-level replacement** by `@[export]`, which lets one module supply a symbol that another calls. No
  gate module uses it today, and a new check must refuse it. The one `@[extern]`, in `WorkflowCli`, calls
  Lean's own runtime. The check must keep a list of those.
- **A suite that runs a command it did not declare.** The test helper that starts the gate must refuse it.

So the separate `mitos-judge` program of the first design is no longer needed.

### Keeping the graph honest

- **Files.** A unit runs in a sandbox that holds only its declared files, with no Git objects. A read
  that nobody declared fails in the PR that adds it.
- **Imports.** The selector reads headers with Lean's own parser, not a pattern match.
- **Order.** The base commit's code computes the keys, before any code of the PR runs.
- **Proof of coverage.** `prove` requires, for every unit, a pass in this run or a receipt with the same
  key.
- **Any error** means that the unit runs.

### Receipts

As in the first design. The ledger is an artifact of a `main` run, never the Actions cache, because a PR
could plant an entry there. A `main` run takes a pass from the merged PR's own green run when the keys
are equal, and otherwise runs the unit. Failures are never stored. A receipt expires after 7 days.

### Nightly

It runs every unit from a cold tree with no ledger. If a unit fails and has a receipt for the same key,
the ledger is emptied and the job names the receipt.

## What must stay whole

About 15 of the 78 minutes. These still get one key each, so they are skipped when nothing they read
changed.

| Check | Time | Reruns in | Why it is not split |
|---|---|---|---|
| Kernel replay (`lake check`) | 161 s | 28% | It exports core with the library code it uses and replays that as one file. Replaying single modules works, but it would trust the libraries and skip the sandbox, which is a weaker check |
| `Packages` mutant suite | 283 s | 38% | One scenario on a copy of all of core |
| `run/` suites | 150 s | 52% | They run the whole program end to end |
| Go and Lean oracles | 140 s | 29% | Mostly Go, and one script |
| `Gen` and `Refute` mutant suites | 57 s | 38% | They work on the whole proof set |
| `Audits` and `Reachability` suites | 50 s | 62% | They ask about every module, so every module is an input |
| `run-boundary`, native gate tests | 52 s | 38% | Each checks a whole folder |

Three kinds of check always run, and are cheap: `rules`, `build` and `prove`. So do checks about the set
of units, such as "some mutant breaks every obligation". No single unit can show those.

## What is proved, and what is assumed

Lean 4.37.1 accepts the model below, with only `propext`, `Quot.sound` and `Classical.choice`.

| Theorem | In words |
|---|---|
| `gate_eq_full` | The cached gate and the full run give the same verdict |
| `key_sound` | Equal keys mean that everything the unit depends on is equal, at any depth |
| `changed_misses` | A change re-checks every unit that depends on it |
| `unrelated_keeps` | A change re-checks nothing else |
| `honest_cons` | Storing a pass keeps the ledger honest |
| `red_nightly` | If the nightly is red after a green gate, a receipt was dishonest or a digest collided |

| Assumption | What supports it |
|---|---|
| A unit's verdict depends only on its dependencies (`Check.sees`) | The sandbox, the checks above, and the nightly for the network, clock and runner image |
| The same inputs give the same verdict | The nightly. A flaky test breaks it |
| Every receipt records a real pass | Only a `main` run writes the ledger |
| SHA-256 has no collision among our files | Standard |

`Check.sees` is the weak point. The proof cannot show that a declared list is complete, only that the
cache is right when it is. The shell and YAML around the model are glue, and tests cover them.

### Threat model

In scope: a PR that plants or edits a receipt; a PR that hides a dependency to skip a unit; a unit that
reads an undeclared tracked file or runs an undeclared command; a red `main`; a missing or malformed
ledger; a fork's branch named `main`.

Out of scope: someone who can already push to `main` or change `.github/` with the owner's merge; a
compromised GitHub or runner image; PR code that forges its own run's evidence, which today's `prove`
does not stop either.

## Options I rejected

- **One key per function or declaration.** golangci-lint does not do this either. Lean's tactics, simp
  sets and instances reach across a file, so a declaration's real inputs are its whole module and imports.
- **Ignore comment and proof edits by keying on compiled code.** In seven merges that touched judging
  code, the compiled code changed every time, even for "Correct comments" and "Shorten the hand proofs".
- **Keep the gate binary as one input.** Simpler, but it loses most of the gain (see the table).

## Stages

Each is one PR or a few. All touch paths the owner merges.

1. **Fix the backstop.** Built in #1514. The canary's verdict is still open.
2. **Compute the graph and report.** The keys and their proof in Lean. PRs print what they would skip and
   run everything. This tests the savings table on real PRs.
3. **Isolate units.** Declared commands and files, the sandbox, and the `@[export]` check. Useful alone,
   because it finds hidden dependencies.
4. **Receipts in shadow mode.** Write the ledger on `main`. Go on when 100 PR runs and 7 nightlies show no
   unit that would have been skipped and failed.
5. **Skip on receipts,** suites first, then cheat cases, plugins and mutants. Then split `Extract`.

Tests for stage 5, each of which must make the unit run or `prove` fail: one changed byte in an import
two levels down; a changed file mode; a new import; a missing module; an import cycle; a receipt of
another unit; a receipt from a PR run or from a fork's `main`; a truncated ledger; a base whose unit
failed; a unit with no receipt.

## Decisions

Accepted by the owner on 23 December 2026, and unchanged here:

1. `main` reuses the merged PR's green run as a receipt when the keys are equal.
2. A docs-only PR skips every unit, as today, even with no receipt. `gate_eq_full` does not cover this.
3. A receipt expires after 7 days.

Accepted on 24 December 2026:

4. There is no second trusted program. The first design split out `mitos-judge`. This one keeps one gate
   binary, with the three checks in Design instead.

## The Lean model

It imports only `Init`. Save it as a file and run `lean -DwarningAsError=true <file>`.

```lean
module

public section

/-! Prototype: when may CI take a unit's earlier pass instead of running it? Imports only `Init`. -/
namespace MitosGate.Workflow.UnitCache

/-- What the checkout holds under a name: a text, and the names it depends on. A node is a Lean module
(its imports), a data file (nothing), or a unit (its module, its commands, its data, the salt). -/
abbrev Repo := String → Option (String × List String)

/-- `x` is `m`, or something that `m` depends on, directly or not. -/
inductive Reach (r : Repo) : String → String → Prop where
  | refl (m : String) : Reach r m m
  | step : r m = some (src, deps) → d ∈ deps → Reach r d x → Reach r m x

/-- A digest of a node: its name, its text, its dependencies, and their keys. -/
abbrev Digest := String → String → List String → List String → String

/-- The assumption about SHA-256: no two nodes share a digest. -/
def Injective (h : Digest) : Prop :=
  ∀ m s d k m' s' d' k', h m s d k = h m' s' d' k' → m = m' ∧ s = s' ∧ d = d' ∧ k = k'

/-- Every element, or nothing when one is missing. -/
def every : List (Option String) → Option (List String)
  | [] => some []
  | none :: _ => none
  | some k :: ks => (every ks).map (k :: ·)

/-- The key of a node. A missing file, or an import chain longer than the fuel, gives no key. -/
def key (h : Digest) : Nat → Repo → String → Option String
  | 0, _, _ => none
  | n + 1, r, m =>
    match r m with
    | none => none
    | some (src, deps) => (every (deps.map (key h n r))).map (h m src deps)

/-- Lists of keys that agree come from keys that agree. -/
theorem every_agree {f g : String → Option String} : ∀ {l : List String} {ks : List String},
    every (l.map f) = some ks → every (l.map g) = some ks → ∀ x ∈ l, ∃ k, f x = some k ∧ g x = some k
  | [], _, _, _, x, hx => nomatch hx
  | a :: l, ks, hf, hg, x, hx => by
    cases ha : f a <;> simp only [List.map_cons, ha, every, reduceCtorEq] at hf
    cases hb : g a <;> simp only [List.map_cons, hb, every, reduceCtorEq] at hg
    obtain ⟨as, h1, rfl⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨bs, h2, e⟩ := Option.map_eq_some_iff.mp hg
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, ha, hb⟩
    · exact every_agree h1 h2 x hx

/-- **Equal keys, equal inputs.** Everything the node depends on is the same in both checkouts. -/
theorem key_sound (inj : Injective h) : ∀ {n n' : Nat} {m k : String},
    key h n r m = some k → key h n' r' m = some k → ∀ x, Reach r m x → r x = r' x
  | 0, _, _, _, hk, _, _, _ => by simp [key] at hk
  | _, 0, _, _, _, hk, _, _ => by simp [key] at hk
  | n + 1, n' + 1, m, k, hk, hk', x, hx => by
    cases e : r m with
    | none => simp [key, e] at hk
    | some p =>
    cases e' : r' m with
    | none => simp [key, e'] at hk'
    | some p' =>
    obtain ⟨s, d⟩ := p
    obtain ⟨s', d'⟩ := p'
    simp only [key, e] at hk
    simp only [key, e'] at hk'
    obtain ⟨ks, h1, rfl⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨ks', h2, eq⟩ := Option.map_eq_some_iff.mp hk'
    obtain ⟨-, rfl, rfl, rfl⟩ := inj _ _ _ _ _ _ _ _ eq
    cases hx with
    | refl => rw [e, e']
    | step hm hd hr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans hm))
      obtain ⟨c, a, b⟩ := every_agree h1 h2 _ hd
      exact key_sound inj a b x hr

/-- **A change re-checks what depends on it.** -/
theorem changed_misses (inj : Injective h) (hk : key h n r m = some k) (hx : Reach r m x)
    (ne : r x ≠ r' x) : key h n' r' m ≠ some k :=
  fun hk' => ne (key_sound inj hk hk' x hx)

/-- **And nothing else.** A node keeps its key when nothing it depends on changed. -/
theorem unrelated_keeps : ∀ {n : Nat} {m : String}, (∀ x, Reach r m x → r x = r' x) →
    key h n r m = key h n r' m
  | 0, _, _ => rfl
  | n + 1, m, same => by
    simp only [key, ← same m (.refl m)]
    cases e : r m with
    | none => rfl
    | some p =>
      have : p.2.map (key h n r) = p.2.map (key h n r') :=
        List.map_congr_left fun d hd => unrelated_keeps fun x hx => same x (.step e hd hx)
      simp only [this]

/-- A unit: its node, and its verdict on a checkout. `sees` is the assumption that CI enforces by
removing every other file: the verdict depends only on what the node depends on. -/
structure Check where
  node : String
  body : Repo → Bool
  sees : ∀ r r', (∀ x, Reach r node x → r x = r' x) → body r = body r'

/-- A unit has a receipt when it has a key and the ledger holds that key. -/
def hit (h : Digest) (n : Nat) (ledger : List String) (r : Repo) (c : Check) : Bool :=
  match key h n r c.node with
  | some k => ledger.contains k
  | none => false

/-- The units a run executes. -/
def todo (h : Digest) (n : Nat) (ledger : List String) (cs : List Check) (r : Repo) : List Check :=
  cs.filter fun c => !hit h n ledger r c

/-- The gate: every unit without a receipt ran and passed. -/
def gate (h : Digest) (n : Nat) (ledger : List String) (cs : List Check) (r : Repo) : Bool :=
  (todo h n ledger cs r).all (·.body r)

/-- The nightly: every unit runs. It takes no ledger. -/
def full (cs : List Check) (r : Repo) : Bool := cs.all (·.body r)

/-- Every key in the ledger that names a unit was stored after that unit passed. -/
def Honest (h : Digest) (ledger : List String) (cs : List Check) : Prop :=
  ∀ k ∈ ledger, ∀ c ∈ cs, ∀ n r, key h n r c.node = some k →
    ∃ n' r', key h n' r' c.node = some k ∧ c.body r' = true

/-- A hit stands for a pass on the checkout at hand. -/
theorem hit_sound (inj : Injective h) (ok : Honest h ledger cs) (hc : c ∈ cs)
    (hh : hit h n ledger r c = true) : c.body r = true := by
  unfold hit at hh
  split at hh
  · next k hk =>
    obtain ⟨n', r', hk', pass⟩ := ok k (List.contains_iff_mem.mp hh) c hc n r hk
    rw [c.sees r r' (key_sound inj hk hk'), pass]
  · contradiction

/-- **The main theorem.** The cached gate and the full run give the same verdict. -/
theorem gate_eq_full (inj : Injective h) (ok : Honest h ledger cs) :
    gate h n ledger cs r = full cs r := by
  rw [Bool.eq_iff_iff]
  simp only [gate, full, todo, List.all_eq_true, List.mem_filter, Bool.not_eq_true', and_imp]
  refine ⟨fun g c hc => ?_, fun f c hc _ => f c hc⟩
  cases hh : hit h n ledger r c with
  | true => exact hit_sound inj ok hc hh
  | false => exact g c hc hh

/-- With no receipts every unit runs, so the nightly is the cached gate on an empty ledger. -/
theorem todo_nil : todo h n [] cs r = cs := by
  simp only [todo, List.filter_eq_self]
  intro c _
  unfold hit
  split <;> simp

/-- Two nodes never share a key, so a receipt cannot serve another unit. -/
theorem key_name (inj : Injective h) (a : key h n r m = some k) (b : key h n' r' m' = some k) :
    m = m' := by
  cases n <;> cases n' <;> simp only [key, reduceCtorEq] at a b
  split at a <;> try contradiction
  split at b <;> try contradiction
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp a
  obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.mp b
  exact (inj _ _ _ _ _ _ _ _ e).1.symm

/-- Storing the key of a pass keeps the ledger honest, when each node belongs to one unit. -/
theorem honest_cons (inj : Injective h) (ok : Honest h ledger cs)
    (uniq : ∀ a ∈ cs, ∀ b ∈ cs, a.node = b.node → a = b) (hc : c ∈ cs)
    (hk : key h n r c.node = some k) (pass : c.body r = true) : Honest h (k :: ledger) cs := by
  intro k' hk' d hd n' r' e
  rcases List.mem_cons.mp hk' with rfl | hk'
  · obtain rfl := uniq c hc d hd (key_name inj hk e)
    exact ⟨n, r, hk, pass⟩
  · exact ok k' hk' d hd n' r' e

/-- What a red nightly after a green gate proves: a digest collided or a receipt is not honest. -/
theorem red_nightly (g : gate h n ledger cs r = true) (f : full cs r = false) :
    ¬(Injective h ∧ Honest h ledger cs) := by
  rintro ⟨inj, ok⟩
  rw [gate_eq_full inj ok, f] at g
  contradiction

/- `A` imports `B`; `C` imports nothing. A change to `B` changes the keys of `A` and `B` only. -/
private def show' : Digest := fun m s d k => toString (repr (m, s, d, k))
private def base : Repo
  | "A" => some ("a", ["B"]) | "B" => some ("b", []) | "C" => some ("c", []) | _ => none
private def edit : Repo
  | "B" => some ("b2", []) | m => base m
private def loop : Repo
  | "A" => some ("a", ["A"]) | _ => none
#guard ["A", "B", "C"].map (fun m => key show' 9 base m == key show' 9 edit m) == [false, false, true]
#guard (key show' 9 base "A").isSome && (key show' 9 loop "A").isNone && (key show' 9 base "D").isNone

#print axioms gate_eq_full
#print axioms changed_misses
#print axioms unrelated_keeps
#print axioms honest_cons
#print axioms red_nightly
end MitosGate.Workflow.UnitCache
```
