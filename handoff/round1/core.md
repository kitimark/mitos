# Slice `core`: `cli/Mitos/`, `cli/proofs/`, and where the shell calls them

ISSUES. Revision `ab4599a426faf61a95c8ead25517a8cfb4500dd0`.

The proofs are right and small. The problem is at their edge: each theorem has hypotheses that the shell meets without saying
so, one of the files is never compiled by CI, and no theorem speaks about what a command prints. Three prototypes close most of that
edge for the real shell functions, with no `sorry` and only the three standard axioms.

Files next to this one: `core-lead.lean`, `core-ask.lean`, `core-checks.lean` (theorems), `core-split.py` (the split, by moving
lines), `core-split.patch` (its result), `core-dump.lean` (compares all constants), `core-bugs.sh` and `core-bugs.txt` (findings by a run),
`core-facts.lean` (`Solid`).

## 1. Which hypotheses the shell has to meet

| Hypothesis | Needed by | Who meets it | Provably? |
|---|---|---|---|
| `q.skip x = false` | `Takes.flip`, `Reach.back`, `back_iff`, `hole_matters`, `complete_iff`, `leads_no` | `Wired.lean:180`, `Lead.lean:24`, `Rules.lean:44`, `Facts.lean:20` never set `skip` | Yes, `fun _ => rfl`. Nobody uses `skip` or `Query.without` (`Walk.lean:33,41`): no command asks "is there a way around this?". Without the field six theorems lose a hypothesis. This changes statements, so the owner decides |
| `near`, `far`, and what is in `A` and `B` | `leads_no` (`Leads.lean:42`) | `Wired.lead` (`Lead.lean:26-28`) through `Wired.unlisted` (`Wired.lean:164`), `find` (135), the filter in `Main.lean:155-156` | **Only by comment until now. Now proved** (`Wired.decide_no`, `lead_eq`), if `Listed` holds |
| `Listed`: both ends of each followed link are in `spots` | nothing states it. `find` and `unlisted` rest on it | `Wired.lean:114-123`, inside the `do` block of `wired` | Proved for the same fold as a function (`listed_spotsOf`). For `wired` itself only after it is pulled out |
| `Accounted`, from `Part.True` for each given part | all "complete" theorems | the readers (trusted) **and the parts that the shell makes up** (`Wired.lean:70,71,77,109,110,112`, `Facts.lean:124-129`) | By luck, below |
| `u ∈ L.units`: "`units` is all of the code" (`Ledger.lean:83`) | `true_of_given`, `Ledger.accounted` | `Wired.lean:120`: the units that a reader printed, and `mitos.toml` | **No.** Code that no reader reads is no unit (finding 4) |
| `Solid`: each side of each hole has a name | `complete_iff`, `hole_matters` | nobody. `"under": []` passes `Found.parse` and makes a group with no name in it | **False in general** (`core-facts.lean` prints `complete: false; a name in the group: false`). The harm is only an answer that is open for no reason. README says "exactly when", which needs this condition |
| `ask` is not `none` | each `throw "the search did not pass its check"` | `ask_isSome` | Yes, but CI does not check that file (finding 1) |

**Parts that nobody signs.** A part with an empty `who` still counts as trusted, and the answer does not name it
(`Answer.given` has it, `givenOf` prints only `who`). These parts say "in this unit there is no link of `r`". For the reason
"a reader knows one language" (`Wired.lean:73-77`) that is an assumption about the code, not a fact. `walk_sound` below has it as a hypothesis of its own, so it can be read.

**The part `reads` of `checks` is not true as it stands.** `Facts.lean:101-104` keeps only links to changed files, and `Facts.lean:125` says
that `reads` was read. The answer is still right, because only a wire from `changed` follows `reads`. That argument was nowhere.
`reach_matters` in the prototype is it. Say it in the code, or a later wire from `file` by `reads` makes answers wrong.

## 2. One theorem for each command

Statements in short. All three are about the real functions, not copies. They use `import all`, so no name has to become public.

**`mitos ask A`** (`core-ask.lean`, 57 lines, compiled)

```lean
theorem Wired.walk_sound (w : Wired) (start : State) (back : Bool) : ∃ out : Walked, w.walk start back = pure out ∧
    (out.answer.complete = true → ∀ T : String → World,
      (∀ p ∈ w.graph.ledger.parts, (∃ who ∈ p.who, who ∈ out.given) → p.True w.graph.ledger.inGroup (T p.unit)) →
      (∀ p ∈ w.graph.ledger.parts, p.who = [] → p.True w.graph.ledger.inGroup (T p.unit)) →
      ∀ t, t ≠ start → t ∉ out.reached → ¬ Reach (w.query back) (fun l => ∃ u ∈ w.graph.ledger.units, T u l) [start] t)
```

The command never stops at its own check, and if the sources that it *prints* tell the truth, what it does not list is not reached.
Missing: from `Found` to `w.graph.ledger` (each part of a reader is in the ledger with all its links and holes). That needs `wired` as a pure
function. Then `Walked.text`: it can drop lines (`--all`), and a test is the better tool there.

**`mitos ask A --to B`** (`core-lead.lean`, 188 lines, compiled). The most valuable bridge.

```lean
theorem Wired.decide_no (h : w.decide asked goal A B back = some (.no g)) (hs : Listed w.spots w.graph.ledger.links w.config.wires)
    (hA : ∀ s, s ∈ A ↔ Meant fits asked A s ∧ (s.point, s.name) ∈ w.spots) (hB : …the same for goal and B…)
    (ha : Accounted w.graph.ledger (w.config.wires.map (·.rel)).eraseDups W) :
    ∀ s t, Meant fits asked A s → Meant fits goal B t → s ≠ t → ¬ Reach (…the question…) W [s] t
theorem Wired.lead_eq (h : w.decide asked goal A B back = some r) :
    ∃ out, w.lead asked goal A B back = pure out ∧ ∀ g, out.result = .no g ↔ r = .no g
```

`Meant` is every name that the pattern fits, **listed or not**. So this is the sentence of the help text: "a name with a * stands for all that it fits, also
in a file that cannot be read". `mem_find` proves `hA` for `Wired.find`, unless a listed name is the pattern letter by letter: then `find` gives only that one.
`s ≠ t` is needed: two patterns can fit one name that nobody listed, and then nothing is said.
Missing: `ha` trusts parts that the printed `given` does not have (finding 3), and `Listed` for `wired`.

**`mitos checks`** (`core-checks.lean`, 161 lines, compiled)

```lean
theorem checks_sound (h : reply f passed u = some r) (hc : r.complete = true)
    (ht : ∀ p ∈ f.ledger.given checksQuery.rels, p.True f.ledger.inGroup (Matters f.changed (T p.unit)))
    (hr : Reach checksQuery (fun l => ∃ u ∈ f.ledger.units, T u l) (f.changed.map (⟨"changed", ·⟩)) ⟨"check", c⟩) :
    ∃ n ∈ r.needs, n.run = c ∧ (n ∈ r.plan.all ∨ ∃ m ∈ r.plan.all, m.covers n = true)
```

`plan.all` is the list that `mitos run` runs. The hard half is `plan_all`: `covered` leaves out a build for one that may be left out itself, and there is no circle.
Missing: that `Need.covers` means "a pass of one is a pass of the other" (it rests on the options of Lake: differential test), and that `gather` fills the ledger truly
(`buildOf`, `resolver`: tests).

**`mitos rules`** has no bridge yet. `Wired.judge` (`Rules.lean:19-53`) is `Id` work in `IO`. I read it against `never_holds` and `must_broken` and found
no wrong verdict except finding 5. As `judge : Wired → Rule → Option Judged` it can have:
`verdict = .holds → r.must = [] → Accounted … → ∀ s fits start, ∀ t ∈ targets, s ≠ t → ¬ Reach [s] t`, from `never_holds`, `listed_of_link` and `leads_no`'s far half.

### Rank: a wrong decision here makes a wrong answer

1. `wired`: which made-up part says `read` (`Wired.lean:67-77, 107-113`). Wrong once already (finding 2). Not proved, not pure.
2. `unlisted`, `near`, `far` in `Wired.lead`: a false `NO`. Proved in the prototype.
3. `covered` and `Reply.plan`: a check left out. Proved in the prototype.
4. `judge`: a false `[holds]`. Pull out, then prove.
5. `spots`: a name that is not found, and with it 2. Proved for `spotsOf`.
6. `Found.inside`, `globMatch` (`partial`), `spelling`: what a group has. Strings: the test `Contract` and small `#guard`s are better.

## 3. Definitions, algorithm and proofs in separate files

Yes for `Answer.lean`: it has five things (index 21-82, the check 84-100, the search 102-125, holes 127-195, soundness 197-302, exactness 304-346). `Views.lean` has
two that do not meet (ways 17-37 and 88-131, verdicts 39-86). `Extension.lean` has what a reviewer reads (19-82) and JSON with IO (84-129).
I did the split with a script that only moves lines. It builds.

| File | One responsibility | Lines | Imports |
|---|---|---|---|
| **`Ledger`** | **Spec**: links, holes, parts, and `Part.True`, the sentence that is trusted | 113 | Std |
| **`Walk`** | **Spec**: wires, `Takes`, `Reach` | 58 | Ledger |
| **`Extension/Basic`** | **Spec**: what an extension and its proof are | 81 | Ledger |
| `Accounted` | From true parts to "no link is lost", and `slip` | 73 | Ledger |
| `Reach` | Walks join, and backward is the same question | 74 | Walk |
| `Graph` | The index of links | 76 | Walk |
| `Answer` | The small check (`rooted`, `grounded`, `closed`), and the holes that open an answer | 113 | Graph |
| `Find` | The search. Not trusted | 41 | Answer |
| `Search` | Why the search always passes. **Do not split** (230 lines, one argument about one invariant) | 230 | Find |
| `Sound` | Sound, nearest, complete | 130 | Answer, Accounted, Reach |
| `Exact` | `complete_iff` and `Solid` | 60 | Sound |
| `Ways` | Ways, hops, dead ends, `way_shortest` | 84 | Sound |
| `Verdict` | Rules | 63 | Sound |
| `Leads` | Yes, no or unknown. **Do not split**: `leads` and its two theorems are read together | 101 | Find, Ways |
| `Extension` | JSON and `main`. It keeps its name, because projects import `Mitos.Extension` | 61 | Extension/Basic |

`Views.lean` goes away. `Wired`, `Facts` and `Lts` change one import. No `private` name has to become public. The graph has no circle.

**Keep together:** `holes`, `holesOnce`, `holes_eq_once` and `complete`. The `@[csimp]` theorem only acts on code that is compiled after it. With `complete` in a file that does not import it,
the program is right and slow again (#1798). I found no test that would see it. In the split `complete` calls `holesOnce` in the C code (checked).

**What a person has to review** is then `Ledger`, `Walk`, `Extension/Basic` (252 lines, no proof), and the statements of the theorems for the commands. Put those in one new file
`Cli/Claims.lean` (about 80 lines): `walk_sound`, `decide_no`, `leads_way`, `checks_sound`, later `judge_holds`, each with `#guard_msgs in #print axioms`.
Everything else (`mark`, `parent_mem`, `followed`, `rels_sub`, `least'`, `back_chain`, `Grown`, `Fits`, `missing`) is plumbing. Do not make a file that only repeats statements.

**How it was checked.** `core-dump.lean` prints the name, type and value of each of the 760 constants before and after: the same, but for the numbers of generated
`_simp_` lemmas and `Verdict.noConfusion`. Suites Written, Names, Acme, Cheats and Holes: 210 checks, 0 failed. `cli/proofs` builds with it (1993 jobs). The three prototypes compile on both layouts.

For the shell, from this slice: `Cli/Names.lean` (from `Wired.lean:114-119, 125-145, 162-170`: `spotsOf`, `names`, `fits`, `find`, `unlisted`, about 80 lines) with
`Cli/NamesProof.lean` (`core-lead.lean` without `decide`), `decide` in `Lead.lean`, and `Cli/Plan.lean` (from `Show.lean:99-197`) with `Cli/PlanProof.lean`.

## 4. Order

| PR | What | How to show that nothing changed | Conflicts |
|---|---|---|---|
| 1 | `cli/lakefile.toml`: `needs = ["mitos", "Mitos"]` for `mitos-cli-test`, so CI compiles `Search` | A false theorem in `Search.lean` now fails the build of CI (tried) | none |
| 2 | The split of `Mitos/` | `core-split.py`, `core-dump.lean`, the suites, `cli/proofs` | One import line in `Wired` and `Facts`. No open work is in `Mitos/` |
| 3 | `Cli/Names.lean`, `Wired.decide`, and their proofs | `lead_eq` is a proof by `rfl` that the command is unchanged | `Lead.lean`: after #1808. `Wired.lean`: #1749, #1753 |
| 4 | `Cli/Plan.lean` and its proof | Moves only | `Show.lean`: little |
| 5 | `wired`: a pure `ledgerOf : Config → List Found → List (Wants × Found) → Wired`, called by a thin `IO` | JSON of each suite's questions before and after | High with #1797 and #1749. Alone, and quick |
| 6 | `judge` without `IO`, `Cli/Claims.lean`, the table in README | Rules cases of Acme | low |
| after | Findings 2 to 6, each alone, since they change behaviour | a case for each | |

PR 1 has to be first: with the split `Exact` too would be compiled only through `cli/proofs`. If proofs go into `Cli/`, add `"Cli"` to `needs`.

## 5. Findings, each by a run (`core-bugs.sh`, output in `core-bugs.txt`)

1. **CI never compiles `Mitos/Search.lean`.** Nothing imports it, and CI builds only `mitos-cli-test` and `cli/proofs` (`ci-lane.sh:247-249`). With `theorem wrong : 1 = 2 := by decide` in it,
   `lake --dir cli build --wfail mitos-cli-test` says "Build completed successfully". So `ask_isSome`, its `#print axioms` and its `#guard` are not checked. Today they hold.
2. **A reader that does not say `read` gets a `COMPLETE`.** `readers/README.md` says that this opens the answer. `apart` (`Wired.lean:74-77`) takes a relation that no unit of the reader has for one of another language,
   also if it is the reader's own (`foreign` has the relations of all readers). With the real reader for Go behind a filter that drops its `read` line for `can-be`: `COMPLETE, given Go's type checker`.
   The readers of today always print the line, so no answer is wrong now. Fix: leave out the relations of the reader itself.
3. **A `NO` for a pattern does not name each source that it rests on.** `ask 'ord*' --to code:shape.Price` says `NO, given mitos.toml.` Without `go` on the PATH it is `OPEN`. `unlisted` looks at the holes of all relations, and `leads` gives only `a.given`.
   Fix: with a pattern, name the parts of `q.rels`.
4. **`COMPLETE` because the list of units is empty.** A project of Python files with two `[[link]]`, `use = ["grpc"]` and no `complete = …`: `COMPLETE, given mitos.toml.` One unrelated Go file makes it `OPEN: nobody read "starts"`.
   The suite `Written` wants the first, so this is a decision for the owner. The README says that `complete` is how a person vouches.
5. **`must = ["b", "c"]` holds if only `b` is reached** (`Rules.lean:25,30`, one set of goals). No document says "one of them", and `never` means all. Either say it or ask for each.
6. **`mitos run` exits 0 though no check reads one of the changed files** (`Main.lean:204`). README line 40: "it exits 3 if no check builds or reads one of the files". The text does say `NO CHECK BUILDS OR READS 1 file`. The words can also mean "none of the files".
   Another slice owns it.

Not a bug: `Solid` is false for a group with `"under": []` (section 1). I did not find a reader that prints one.
Not tried: whether an answer changes for a large project with the split. The constants are the same, so it should not.
