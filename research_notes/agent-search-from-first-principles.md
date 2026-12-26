# Agent search from first principles

A design exploration, not a plan. Coding agents search the Mitos source with `rg` and `sed`. Can
Mitos answer those searches better, and what would it look like if we designed it for them from
nothing?

Written on 25 Dec 2026 against `main` at `2206300` and #1620 at `2ed9e17`. All timings come from one
cloud container, and all agent runs used one model. Section 7 lists the limits.

**Short answer.** Do not build a better grep. Agents find names and places well already, and no tool
we tried made that cheaper. Build one answer that text search cannot give: *what must I look at again
if I change this declaration?* It helps only if it misses nothing and can say so. Our prototype cut
an agent's output tokens by about 45% when it was complete and saved little when it was not, because
every agent rechecked it. So completeness comes first, and a spike with a stop rule comes before the feature.

**Result, 26 Dec.** Spike 1 ran and hit its stop rule. The answer missed uses without saying so.
Section 9 has the numbers. A smaller claim then passed on 20 fresh names (section 10). Spike 3 then hit
its stop rule: agents without the answer already found every place that a changed definition affects, and the
answer names few of them (section 11). **So the advice is now to build none of this.** The short answer above
and sections 3 to 6 stand as they were written before the spikes.

## 1. What agents do today

From 16 past Mitos Lean sessions (1,840 tool calls, 8.67 MB of tool output; three sessions are cut
at 1,500 events):

| Measure | Value |
|---|---|
| Calls that only search or read source | 200 (11% of calls), 2.54 MB (29% of output) |
| Source searches | 642 |
| … for a declaration, by name or pattern | 38% |
| … for a module or file name | 9% |
| … for an import | 3% |
| … for text in docs, CI, scripts or Go | 21% |
| … for other text | 29% |
| Search calls combined with, or followed by, a read of a file they hit | 284 of 393 |
| Pure read calls | 107, median 13.8 KB |
| Pure search calls | 7, 72 KB in all |
| Sessions where the agent walked Lean's environment itself | 3 of 16 (5 walks) |
| Calls with a Lean error in a file the agent had not edited | 15 of the 65 with a Lean error |

- The bytes are in the reading, not the searching.
- Import questions, which `mitos impact` and `mitos path` answer, are 3% of searches.
- The dependents of a declaration are the question behind the last two rows. It is rare in this
  sample. The compiler answers part of it for free: a change that no longer type-checks shows up in
  the next build. The part left over is a change of meaning that still compiles.

## 2. What we tried

Each row compares three runs per arm on the same questions. Every run was a fresh agent.

| Comparison | Arm | Right | Calls | Time (s) | Tool output (KB) |
|---|---|---|---|---|---|
| 1. Six lookups: where is it, what does it say, what imports it | plain | all but one reading of Q6 | 4–6 | 28–56 over all arms | 36, 48, 49 |
| | `mitos` from #1620 | all | 5–6 | | 55, 35, 44 |
| | `locate`, a declaration finder | all | 5–10 | | 58, 35, 38 |
| 2. Direct dependents of four names, told that some are not spelled | plain | all | 7–9 | 76–94 over both arms | |
| | `depends`, 115 of 142 modules | all | 8–11 | | |
| 3. Direct dependents of a definition and a field, no hint | plain | all | 8–15 | 118–158 | 65–100 |
| | `depends`, 115 of 142 modules | all | 7–12 | 147–154 | 62–67 |
| | `depends`, all 142 modules | all | 4–6 | 41–46 | 48–51 |
| 4. The same for two names drawn at random | plain | all | 13–16 | 115–132 | 108–141 |
| | `depends`, all 142 modules, but it misses two uses | all | 9–12 | 71–134 | 93–156 |

- **Lookups save nothing.** An agent checks a location by reading it, and it needs the text anyway.
- **Nobody was wrong in 2, 3 or 4.** Without a hint, plain agents wrote a small Lean program that
  walks the compiled environment, compared it with `.ilean` data and with grep, and got every
  dependent. We had expected them to stop at the spelled names. The gain on offer is work, not
  correctness.
- **Comparison 3 shows the size of the gain.** With full coverage no agent wrote its own scan, and
  output tokens fell from 9,100–11,800 to 5,500–6,100. Part of the time gain is not the
  tool's: plain agents also compiled the 15 modules that had no build output. Without the time spent
  inside tools, it is 46–87 s against 39–44 s. The tool was also corrected on these two names.
- **Comparison 4 is the fair test, and the gain mostly went away.** The names were new and both arms
  got a full build. The tool missed two uses. All three agents that had it found both, because each
  checked it against its own scan and the source. Output tokens were 7,900–10,200 against
  10,700–12,000, and the times overlap.
- **Agents are right not to trust it.** Three versions of the prototype each claimed more than they
  knew: one blamed the wrong declaration for a shared matcher, one left out 27 modules, one lacked
  the two uses above. An agent caught every one.

The same pattern showed in comparison 1. `mitos impact` gave the right 28 files, and all three agents
recounted them with a script.

### Where text search goes wrong

Over the 115 modules built at the time, counting each constant in a type or body:

- For named definitions and theorems, 27% of direct dependencies (2,202 of 8,232) never spell the
  name in the dependent's text, and 587 of 2,141 declarations have such a dependent. They come in
  through unfolding, `simp`, instances, destructuring and `{ T with … }`.
- 71% of the text hits on a name mean something else.

### Where the compiled term goes wrong

The term alone is not enough either. Comparison 4's two misses:

- `Mitos.Proofs.Respond.form_of_reaches` unfolds `Step.gapped` in a `simp only`. The proof depends on
  the body, but the compiled proof does not mention it. #1392's labels call this case `unkept`.
- `Mitos.Impl.Rules.LeanImport.instHashableLoc.hash` reads `Loc.repo` by matching on the constructor,
  so it never mentions the field.

And when the *meaning* of a field changes, the declarations that set it matter as much as those that
read it: `Grpc.table` sets `restsOn`, and `⟨repo, path⟩` sets `Loc.repo` with no name at all. Every agent
in comparisons 3 and 4 listed these unasked.

### What the current commands cost an agent

- **First answer.** In a fresh container: 67 s for the cache, 192 s to build `mitos`, 139 s to build
  `mitos-gate` and 134 s to scan, so about nine minutes (one run). The scan also needs `bwrap` and a user other
  than root. A query then takes 0.35 s.
- **Subject.** It answers about a pinned commit. An agent asks about the files it is editing.
- **Output.** Paths start with the scan's repository name (`mitos/core/…`), so they do not open.
  Imports are located by byte offset, not by line. Non-ASCII letters print as `?`, which breaks names
  such as `forall₂`.
- **Coverage.** The answer ends with "none confirmed" and a list of what was not seen, with nothing that
  says whether the part asked about is complete.

## 3. The claim

Working backwards from what made agents stop checking, an answer is worth having only if it carries this:

> **(C)** For the declaration `d` and the files in scope, **as they are on disk now**, this list holds
> every declaration that uses `d` directly, says how each one uses it, and names every file for which
> that is not known.

It splits by what can go wrong:

1. **Collection.** The records hold every kind of use. This part is trusted, and tested against labels.
2. **Freshness.** Each record was made from the bytes now on disk.
3. **Answer.** The rows are exactly the edges of the records, and nothing is dropped in silence. This
   part is proved.
4. **Reading.** An agent can open each row and see why it is there.

(C) stays a diagnostic under the [trust boundary](../docs/architecture.md#trust-boundary). It cannot
become a premise, close a gap or prove absence for an admitted relation. "Every" is a claim about the
records, never a verified answer.

## 4. Principles

1. **Answer only what the asker cannot cheaply check.** A location checks itself. "Nothing else uses
   this" does not.
2. **Complete, or say exactly where not.** A blanket hedge costs as much as an omission: both send
   the agent back to its own scan.
3. **The subject is the tree being edited.** Pinned commits serve answers across repositories.
4. **Two sources, joined.** The compiled term and the source references each miss uses that the other
   has.
5. **Speak in the reader's units.** `path:line` from the current folder, UTF-8 as written, one line per
   row, and a count for everything left out.
6. **Pay for the proofs in CI, not in the agent's first query.** The query program must not need
   Mathlib, a scan, a sandbox or root.
7. **Subtract first.** Leave out what agents already do well.

## 5. The design

```
 lake build ──► .olean (types, bodies)  ┐
            ──► .ilean (references)     ├─► collect ──► index, one record per module,
 source files ─► bytes, hashes          ┘   (trusted     keyed by source and artifact hashes
                                             inputs)              │
 files on disk now ── hashes ───────────────────────────► answer (pure, proved)
                                                                  │
                                                         typed result ─► text, --json
```

### 5.1 One question

`mitos impact <declaration>` lists what uses the declaration directly. The full name of a declaration
is the main subject. A module or a file stays as a subject for imports, and is the fallback when there
is no compiled data. Today's `impact <file>` changes its meaning, which is a breaking change.

The rows are grouped by what the reader has to do, because agents built this grouping themselves in
every run:

| Group | Found by |
|---|---|
| Uses it, and its text says so | term and reference |
| Uses it, but its text never says so | term only |
| Names it, and the compiled proof kept no trace | reference only (`form_of_reaches`) |
| Sets it: by name, by position, by default, or by copying with `with` | constructor and default (fields only) |
| Takes the structure apart | `casesOn`, matchers and projections (fields only) |
| Other declarations with the same last name | names, so that text hits can be ruled out |

A dependency on a helper that Lean shares between declarations, such as `lookScope.match_1`, is not a
use of its first owner. #1392's labels already call this case `shared`.

### 5.2 Example

```
Mitos.Rules.Step.gapped  core/Mitos/Core/Spec/Rules.lean:211
11 declarations use it directly.

Its name is in their text (8)
  core/Mitos/Core/Spec/Rules.lean:222  Mitos.Rules.Gap.stands
  …
Its name is not in their text (2)
  core/Mitos/Proofs/Rules/Indexed.lean:81  Mitos.Proofs.Rules.stands_eq  proof
  …
Named, but the compiled proof kept no trace (1)
  core/Mitos/Proofs/Respond/Said.lean:61  Mitos.Proofs.Respond.form_of_reaches  simp only, line 67

Complete for core/Mitos and run/MitosRun: 142 of 142 modules match the files on disk.
Not looked at: gate/, eval/, examples/. Unnamed examples: text only, no hit.
```

When a file has changed since the build, the line about completeness goes and that file is named, with
its text hits:

```
Not complete: 1 of 142 modules changed since the build.
  core/Mitos/Impl/Rules/Index.lean  "gapped" on line 68
```

### 5.3 What is proved

The answer is a pure function of the records and the hashes of the files on disk. Its theorems:

- **Exact.** A declaration is in a group if and only if the records hold that kind of edge.
- **Fresh.** "Complete" is printed only when each module in scope has a record whose source hash is
  the hash of the file on disk. Otherwise each such file is listed.
- **Counted.** The rows shown and the count of rows left out add up to the total, in each group.
- **Separate.** Removing the index leaves every admitted answer, witness, assumption and gap unchanged.

Collection cannot be proved this way. It is tested against the hand labels in
[`eval/oracle/leandecl`](../eval/oracle/leandecl/README.md) and against the two misses above.

### 5.4 Two programs

- **The local program** collects and answers. It needs core and Std only. Collecting reads the
  output of the user's own `lake build`. That keeps the rule that an offline query never builds or runs project
  code: collecting is a separate step on trusted inputs, and the query reads only the index.
- **The scanner** keeps pins, the sandbox, plugins and replay. It answers questions across repositories,
  where no compiler has the whole picture. Nothing here weakens it.

This changes "Keep one `mitos` executable" in `docs/architecture.md`, so it is the owner's decision.
The proofs about the shared answer stay in `core` and run in CI.

For scale, one collection over 142 built modules took 5.6 s in the prototype, and its index is 74,000 lines
of text. The prototype missed uses, so the real one will take longer.

### 5.5 What we would not build

- **A declaration finder or outline.** Our `locate` prototype answered in 0.1–0.3 s and found 97% of
  the declarations in `core` and `run`. Agents still saved nothing with it.
- **More on import impact.** Keep what #1620 has, and fix its paths, lines and letters. It answers 3% of
  searches. A limit on files per build matters less when the default answer lists declarations.
- **An MCP adapter for this.** The CLI already reaches every agent that we measured.

## 6. The spikes that decide it

Each spike can end the work.

1. **Can it be complete?** Join `.olean` and `.ilean` data, add constructor and match uses, and run it
   on the `leandecl` labels. Then draw 20 names at random and compare with two independent scans.
   *Stop* if any use is missing that the answer did not disclose.
2. **Does completeness pay?** Repeat comparison 4 with that tool: five new random names, five runs per arm, and a
   full build for both. *Go on* only if no agent misses a use, at most one tool run in five writes its own
   scan, and the median output tokens and time fall by 30% or more.
3. **Does it matter in real work?** Replay ten past commits that changed what a definition means while
   its type stayed the same. Count the places the agent failed to revisit, with and without the
   answer. *Stop* if plain agents already revisit them all. Section 1 says that this question is rare, so this
   spike can end the work even if the first two pass.

If spike 1 passes and spike 2 fails, publish the collector as a short script in a skill. Agents write
that scan themselves today, and a correct one to copy may be all they need. That would be the cheapest
result, and it should be a third arm of spike 2.

### Migration if all three pass

1. Fix the paths, lines and letters in the text output of `impact` and `path`.
2. A spec PR for the declaration subject, the kinds of use and the statements in 5.3.
3. The collector with its label tests, then the answer with its proofs, as #1392.
4. Change `impact` to take a declaration by default, and delete the old meaning in the same PR.

## 7. Limits of this evidence

- Three runs per arm, one model, one repository. The ranges are the spread, and small differences mean
  nothing.
- I wrote the questions, the prototypes and the prompts. The prompts named the tool, so nothing here
  shows that an agent would reach for it unasked.
- Runs of a comparison shared the container and ran at the same time, so the times are noisy.
- Comparison 3 was the tool's own test bed. Comparison 4 is one definition and one field.
- "Right" means that it agrees with the exact scan plus every use that any run found. A use that nobody
  found would not show.
- Agents were asked for a list. None had to make the change, which is what spike 3 is for.
- The sessions are from work on Mitos, by agents that know Lean well. A Go or TypeScript codebase has
  no `.olean`, and nothing here says how agents search one.
- The prototypes are not in the repository. `depends` walked every constant's type and value with
  `importModules` at the private level, folded generated names into the declaration with a source range,
  and printed the groups of 5.1 without the third.

## 8. Decisions for the owner

1. Run spike 1, or stop here. *Done: it hit its stop rule, and a smaller claim then passed. Spike 3
   hit its stop rule too, so the advice is to build nothing (section 11).*
2. Whether #1392 should lead with this question. Its labels already cover most of the kinds of use. *Section 11 speaks
   against it.*
3. Whether a separate local program is acceptable (5.4). *Section 11 leaves it nothing to answer.*
4. #1620 can land on its own merits. Nothing here depends on it.

## 9. Result of spike 1

**Verdict: stop.** Claim (C) does not hold for the tool as designed. On 20 names drawn at random, it
missed 14 direct uses of 3 names and warned about none of them. The other 17 answers were complete.

### How it was tested

- The code was #1620 at `2ed9e17`: all 142 modules of `core/Mitos` and `run/MitosRun`, on Lean 4.37.1.
- The collector joined `.olean` terms, `.ilean` references, constructors and matches. It also warned where
  it knew of a blind spot: simp lemmas proved by `rfl`, and names inside a tactic macro.
- What counts as a use, the sampling rule and the tool were all fixed before the draw. Seed 20261226
  drew ten names from all declarations and ten from those whose last name part is in the text at least
  five times.
- Two agents then each built their own scan, without seeing the tool or each other. Both recompiled every
  file with Lean's diagnostics on, to see what tactics used.

### What passed

- **Labels.** Every labelled dependency that we ran was found: all 67 in the small cases and 95 of the 99 in
  the Mitos set. The other 4 are in cheat and mutant files that we did not build. One use in the small cases
  was credited to a structure instead of its field.
- **Freshness.** `lake build --no-build` named the one module whose source had changed, and ignored a file
  that was only touched. It took 1.5 to 1.9 s for 1,109 jobs (four runs).
- **Cost.** Collecting took 11.3 s after a build (one timed run).

### What failed

| Cause | Uses missed | Names hit |
|---|---|---|
| A structure's fields and constructor were not counted as uses of the structure | 5 | `Modules.Routes` |
| A tactic unfolded the definition, and neither the text nor the finished term shows it | 9 | `Modules.Routes`, `Placed.obs`, `Shape.fields` |

The first is a plain bug. After a fix, the tool found all five. That is not a pass, because the fix was
made after seeing the answer.

The second is a limit of the design. In `routes_exact`, `exact this` makes Lean unfold `Routes.listed`,
and nothing in the `.olean` or `.ilean` files records it. Lean's diagnostics do record it, so we counted such
pairs over the whole repository:

| Unfolded while elaborating, and absent from the collector | Pairs |
|---|---|
| All | 15,623 |
| Where the user's text has no `decide` | 1,016, over 315 definitions |

So this is common. A warning on every affected name would be the blanket hedge that principle 2 rules out.
Listing the pairs needs a build with diagnostics on (126 s, against 107 s for a plain one, one run each).
Even then 94% of them are in declarations that use `decide`, which computes through many definitions.

### How sure the scans are

The scans had 454 and 448 rows, and they agree on 442. Of the 18 other rows, 8 are the same four
`deriving instance` uses under different names. Eight are unfoldings that only the first scan counted; the
second saw this kind and left it out. The other 2 are only in the second scan, reach the target through
another definition, and so are not direct uses. The rule fixed before the draw counts "a definition it
unfolded", so we count them. Without them the tool still misses the 5 uses of `Routes`.

Both scans also left out a further kind: a target reached only because `decide` computes through another
definition. The first scan listed 357 such pairs for these names. Counting them would make the result worse.

### What this leaves

A smaller claim may still hold: *every declaration whose source or finished term uses `d`*. The fixed tool
agreed with both scans on that for all 20 names, but only after the fix. Testing it needs 20 fresh names and
two new scans. The answer would have to state that tactics can also unfold `d` unseen. When a change breaks
such a proof, the build fails there, so an agent hears about it another way. In the 1,016 pairs, 965 users are
theorems. That is an argument, not a measurement.

**Recommendation.** Do not start spike 2, and do not build `mitos impact <declaration>` on claim (C). The
owner then asked to try the smaller claim, which section 10 reports.

Limits: one repository, one Lean version, one model for both scans, and 20 names. The collector is not in this
repository, as it was only a probe.

## 10. The smaller claim

> **(C′)** The list holds every declaration whose **source or finished term** uses `d`, and it always says that a
> tactic can also use or unfold `d` without a trace in either.

**Verdict: it held.** On 20 fresh names, two blind scans each found the same 221 uses, and the tool listed
all 221. It listed nothing that is not a use.

### How it was tested

1. **Whole repository first.** The first scan's own walk over the compiled terms gave 46,760 pairs of user and
   target. Comparing all of them with the tool found two more gaps that the first 20 names had not shown:
   matches inside the statement of a type, and helpers shared by mutually recursive definitions. Both were fixed,
   which also removed 123 wrong pairs that credited a definition with what its mutual partner uses. The 50 pairs still missing come only from what Lean generates for every type, such as recursors and `sizeOf`.
2. **Then freeze, then draw.** The definition of a use and the tool were fixed before the draw. Seed 20261228 drew ten
   names from all declarations, five from structures and inductives, and five whose last name part is in the
   text at least five times. No name from an earlier draw could come up.
3. **Two new scans.** Two agents who saw neither the tool nor the earlier work built their own. Both also
   recompiled every file and read the terms of the unnamed examples.

The definition is narrower than in section 9. A use that only a tactic made no longer counts, and neither
does what Lean generates for every type.

The tool splits a derived instance into its parts, and names two uses differently from the scans: one instance
by its method, and one `variable` command by its next line. Those rows were matched by hand.

### What the answer still cannot see

- **Tactics.** The 1,016 pairs of section 9 stay invisible. The answer says so once, not per name.
- **Unnamed examples.** Lean keeps no finished term for them, so only the names in their text are seen. There are
  50 in 4 files, and the answer gives that count. No scan found one that uses a drawn name.
- **Macros.** A name inside a tactic macro can leave no trace where the macro is used. The answer warns on the
  names that this or a simp lemma proved by `rfl` can hit: 23 of 4,699 declarations.

Collecting took 10.2 s after a build, and two runs gave the same output (one of them timed).

### What it does not show

Whether an agent trusts (C′) enough to stop checking is not tested. In comparison 4, all three
agents checked the prototype against their own scan, and (C′) carries a fixed hedge. The limits of section 9 also apply here.

**Recommendation.** Run spike 3 before spike 2, and build nothing yet. Spike 3 asks whether agents miss places in real
changes. It can end the work, and it needs about 20 agent runs, where spike 2 needs 50 or more.

## 11. Result of spike 3

**Verdict: it hit its stop rule, so there is nothing to build.** Ten past commits had changed what a definition means.
With only that one change applied, plain agents found every place that had to follow: 109 of 109, including the 92
that the normal build does not point to. Agents that also got the list found the same 109. The list itself named 7 of those 92.

### How it was tested

1. **Pool.** The commits on `main` since 21 Dec (the current toolchain) that change the body of a definition, keep its
   signature, name nothing new in it, and also change a declaration that names it: 75 commits, shuffled with
   seed 20261229.
2. **Rules, fixed before the diffs were read in detail.** A commit counts when the definition gives a new result for some input, a direct
   user changed because of that, and at least one such place raises no build error. The first 38 commits gave the ten. The other 28
   failed because the change could not stand alone (8), did not change the meaning (7), or no direct user had
   to follow (13).
3. **The task.** Each agent got the parent commit with only the new definition applied, no later history, and the
   request to make the repository consistent with it. One arm also got the frozen tool's list of direct uses. The rest of the prompt
   was the same. There was one run per arm and commit, so 20 runs, all with one model.
4. **The answer key.** Before any run, the author's own diff was turned into a list of 109 places that follow from the
   change. A place counts as revisited when the agent changed it, or named it in its report as checked and
   left alone.

| Commit | Definition | Reported by the build | By a test or another package | By nothing | Silent places in the list |
|---|---|---|---|---|---|
| `d6937394` | `MitosRun.parseArgs` | 0 | 3 | 15 | 2 |
| `5bc44bcd` | `LaneResults.Run.green` | 1 | 2 | 5 | 2 |
| `1d1adbb9` | `Workflow.Pins.check` | 1 | 1 | 7 | 1 |
| `b74629f4` | `MitosRun.decodeGraphJson` | 2 | 6 | 3 | 0 |
| `67f06a17` | `Workflow.Pins.check` | 1 | 1 | 7 | 1 |
| `f5b6f2b3` | `Mitos.Rules.version` | 6 | 6 | 3 | 0 |
| `b5533065` | `Arguments.Typed.question` | 1 | 1 | 7 | 0 |
| `f1bdd4c9` | `Mitos.Snapshot.version` | 2 | 9 | 4 | 0 |
| `92a6149f` | `MitosRun.decodeGraphJson` | 2 | 3 | 3 | 0 |
| `b394a716` | `CiSelect.ciLanes` | 1 | 4 | 2 | 1 |
| **All** | | **17** | **36** | **56** | **7** |

"Silent" is the third and fourth columns together: 92 places. In both arms the agents changed 80 of them, and named
the other 12 as checked. Most of those 12 are judgement calls, such as keeping a workflow file required after its text is no longer pinned.

| Median of the ten runs (range) | Plain | With the list |
|---|---|---|
| Tokens, as the harness reports them | 161k (104k–244k) | 175k (98k–240k) |
| Tool calls | 22.5 (8–36) | 29.5 (7–41) |
| Wall time (min) | 30 (8–54) | 26 (5–56) |

The list saved nothing that one run per arm can show. The times are rough: up to six runs shared four cores.

### Why the list does not help

**The places that must follow a change of meaning are mostly not users of the definition.** They are the writer of a
format whose reader changed, a shell script that repeats a number, a nightly job that passes a removed flag, a test
with a literal, or a paragraph in a guide. They share a fact with the definition, not a name. For
`decodeGraphJson` the one place that mattered most was the writer's default version. Left alone, every new report would
have been refused by its own reader. The list does not name it, and all four agents found it.

A list of indirect users would not reach a script, a document or a copied number either. Text search does, and agents
already use it well.

### What it does not show

- **Ten changes in one repository, one run each, one model.** A weaker model or a larger repository could miss more.
- **The task was explicit.** The agent was told that one definition had changed and that the rest had to follow. In
  everyday work an agent may not notice that it changed a meaning. That is a different problem, and a list that
  has to be asked for does not solve it.
- **The answer key is the author's diff.** A place that the author missed is not in it. One line that the author
  did change was left out of the key by mistake: a sentence on the report format in `docs/architecture.md`, for `92a6149f`. Both agents changed it.
- **"Named as checked" rests on the agents' reports.** The edits were compared with the key by script, and the reports by
  hand by one reader who had also written the key. The builds and tests of the 20 runs are as the agents reported them.
- The transcripts were searched for reads outside each agent's own folder, and none turned up.

### Recommendation

Stop here. Spike 2 asks whether the list makes agents cheaper, and it has no case left: the list does not find
places, and it did not save work. The compiler reports some of the places, tests and other packages catch more, and
agents found the others by searching.
