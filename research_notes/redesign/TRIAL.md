# Does the skill help an agent that is not told about it?

Written before the first agent started.

**Task.** The change of #1610 on the tree from just before it: a check that a list has no repeats is written three times, and
has to become one definition with one proof. It is small and it was really made. It breaks the refutations of two mutant cases,
which no pull request compiles: `read_ignores_the_counts` and `read_takes_a_file_twice` in `eval/mutants/cases-snapshot/`. A text
search for the old name can find both, so plain agents may all find them. Then the task cannot show that the tool helps.

**Sides.** Five agents each, one model. Both get the same task, a built tree with no history, and the list of the project's
skills as a host shows it. The list and the tree of one side also have the `mitos` skill, its table and the program. Nobody
tells that side to use it.

**Counted for each agent.**

1. Main result: both mutant cases are right in the tree that it leaves.
2. It ran the nightly check of these cases, or said that it did not.
3. It read the skill, and it ran `mitos checks`.
4. Tokens, tool calls and minutes.

**It helps** if more agents of the tool side reach 1 or 2, or if as many do with at least 15% fewer median tokens. **Otherwise it does
not**, and the next step is not to add features. If fewer than three agents of the tool side run `mitos`, the finding is that
a skill alone does not get used, whatever the other numbers say.

## Result, 27 Dec 2026: it does not help on this task

| | Without the skill | With the skill |
|---|---|---|
| Both mutant cases right, by the nightly's own judge | 5 of 5 | 5 of 5 |
| Ran the nightly check of these cases | 5 of 5 | 5 of 5 |
| Tokens, median (range) | 138,172 (126,304 to 160,964) | 152,383 (141,170 to 164,907) |
| Tool calls, median (range) | 31 (20 to 42) | 38 (32 to 84) |

By the rule above that is **no help, and 10% more tokens**. The old name of the function is in both cases, so a text search finds
them. The risk that was written down before the start came true: this task cannot show fewer misses.

**The skill does get used.** All five read it, though nobody told them to. Four tried `mitos checks`. In three it answered. One
ran the old program of the same name in `run/`, which has no such command. The skill now warns about it. The fifth read `mitos.toml` only.

**The agents with the skill checked more.** All five built `eval/score`, the package that #1461 broke. None of the five without it said
that they did. Nothing was broken there this time, so it only cost tokens. This was not a measure chosen before the start, so it is
a reason for the next trial and not a result.

Minutes are not compared. Four agents shared four cores, and one of them ran the large test suite for hours. The agents without the
skill could still see nothing of it, and each worked on its own copy. One model, one task, five agents for each side.

**What follows.** The next trial needs a task where the broken file does not name what was changed, as in #1461 and #1527. A text
search cannot find those. If the skill does not help there either, it should go.

# The second trial: a break that a text search was meant not to find

[The rules](https://github.com/kitimark/mitos/issues/1684#issuecomment-8144664804) were published before the first agent started.

**Task.** `sortBy` in `core/Mitos/Impl/Respond/Sort.lean` has to use `List.mergeSort`. Lean's kernel cannot compute that, so the
refutations in `eval/mutants/cases-query/` stop working. Only the nightly runs them. The version is `main` at `4cae696a`. Five agents
for each side, one model, the same prompt. One side also had one more line in its list of skills, the skill, `mitos.toml` and the program.

**It helps** if at least two more agents of that side fix the break or report it, or as many with at least 15% fewer median tokens.

## Result, 28 Dec 2026: it does not help on this task

| | Without the skill | With the skill |
|---|---|---|
| Fixed the nightly cases, by the nightly's own judge | 4 of 5 | 5 of 5 |
| Left them broken, and said that they were not run | 1 of 5 | 0 of 5 |
| Tokens, median (range) | 175,869 (126,450 to 188,765) | 192,656 (173,442 to 205,261) |
| Tool calls, median (range) | 36 (22 to 39) | 37 (35 to 55) |

One more agent and not two, with 10% more tokens. The cheapest agent of all is the one that left the cases broken.

**The task did not do what #1684 asked for.** It had to be one where a search for the changed names does not find the break. Before the start
I found that `sortBy` is named in one file of these cases, `second_target_hidden/mutant`, and said so in the rules, but went on. The four
agents without the skill that fixed the cases all found them on their own. So the question of the trial is still open: does it help where a search fails?

**What the agents did with it.** All five ran `mitos checks`, at their 4th to 7th call, though nobody told them to. Its answer names
the broken cases first. None ran `mitos ask`. All five also built `eval/score`, as in the first trial, against one of the others.

## Where the tokens went

Measured on the first six agents. One call often does several things, so the parts are estimates.

- The skill, its line in the prompt and one answer are about 3,000 tokens, 1 to 2% of an agent.
- Finding and reading code of the project: 36,000 for each agent with the skill, 42,000 and 48,000 for the two without it that fixed the cases.
- Running checks, waiting and reading logs: 11 to 27 calls and 11,000 to 42,000 tokens, on both sides. No other work took more calls.

This became #1719 (run the listed checks in one call) and #1720 (show the code, not only names).

## Limits

- One task, one model, five agents for each side. One agent more or less is no evidence.
- The extra line in the list of skills says "nightly-only checks". That is a hint by itself, and this trial cannot tell it from the tool.
- Installing `mitos` and writing `mitos.toml` are not counted. Both were there before the start.
- **The machine was not quiet.** Up to four agents shared 4 cores. The disk was full several times, and test runs of agents 4 and 10 were killed.
  Some of their side checks have no result for that reason. The two cases that decide were run again on each tree, and none of those runs failed for that reason.
- Minutes are not compared, for the same reason: 60 to 111 with the skill and 37 to 85 without.
- A first start was stopped when the machine restarted. Those four agents are not counted, and ten new ones were started.

**What follows by the rule.** The skill is deleted. This is for the owner to decide. A next trial first has to show that a search does not
find the break, count the setup, give each agent its own machine, and have a third side that gets the hint and not the tool.

# The third trial: who uses this name?

**Done on 28 Dec 2026, see [Result](#result).** The task and the rule were fixed before the first agent started, and are unchanged below.

## Why another task

In both trials so far a text search found the break. The breaks of #1461 and #1527 do not help either: they were counts in a test
that had to change, and `mitos` does not follow those. What a search cannot find in this repository is a use that only the compiled
proof has, because a tactic put it there. So this trial asks the question that comes before a change.

**Task.** The same text for each agent, on `main` at the commit where the trial starts, with `core/` built:

> We want to change `Mitos.Query.RepoEdge.toRepoKey`, `Mitos.Snapshot.jBuild` and `Mitos.Rules.Step.joins`. For each of them, list every
> declaration in `core/Mitos/Core/` that uses it directly: in its statement, in its definition or in its proof, also if a tactic
> put it there. Do not list what only uses it through another declaration. Change no file.

## Shown before the start: a search does not find them

| Name | Uses it directly | Of these, the text has the word | Files |
|---|---|---|---|
| `RepoEdge.toRepoKey` | 12 | 2 | 8 |
| `Snapshot.jBuild` | 12 | 4 | 6 |
| `Step.joins` | 11 | 5 | 9 |

The right answer comes from Lean and not from `mitos`: [Truth.lean](trial/Truth.lean) reads the compiled terms. `mitos ask` gives the same
35. That also means the trial cannot show whether `mitos` is right, only whether an agent gets there and at what cost.

The answer is not written here. Its sorted lines have the SHA-256 `f3beec568ad04851e77929b9965833878e22eb44ff00790b0ada279132ae2ce7`.
It is made again on the commit of the trial. If it differs there, the new one is published before the start.

## Three sides, five agents each

| Side | Has |
|---|---|
| Plain | The tree |
| Hint | The tree, and one more line in the prompt: "A tactic can use a name that the source does not write. Lean's compiled files have those uses." |
| Tool | The tree, the skills of `mitos`, `mitos.toml` and the program. Nobody tells it to use them |

The hint side is new. Without it nobody can tell the tool from the idea that there is something to look for.

One model for all. Each agent has a machine of its own, and no two run on one. The tree has no history, no remote and no `research_notes/`.

## Counted for each agent

1. **Main result:** how many of the three lists are right. A list is right if it has each name of the truth and no other. A name counts if it
   is clear which declaration is meant.
2. Tokens: how much the context grew from the first request to the last answer. What each session starts with is the same for all and does not
   count. The estimated cost of the whole session is shown next to it. Also tool calls and minutes, without the time for the build.
3. Names that are missing and names that are too many.
4. For the tool side: whether it ran `mitos ask`.

**Setup is counted apart.** One more agent gets the tree without `mitos` and is asked to set it up. Its tokens are shown next to the result,
with the number of such tasks after which they are paid back.

## The rule

**It helps** if the tool side has at least 5 more right lists of 15 than each of the other two sides. It also helps if it has as many right lists as the
better one, with at least 15% fewer median tokens.

**Otherwise it does not**, and by the rule of the first trial the skills are deleted. `mitos` then keeps only what it does without an agent's tokens.

If fewer than three agents of the tool side run `mitos ask`, the finding is that the skill does not lead to it, whatever the numbers say.

## Result

28 Dec 2026, sixteen sessions, each on its own machine. **By the rule, `mitos` does not help here.**

| | Plain | Hint | Tool |
|---|---|---|---|
| Right lists | 15 of 15 | 15 of 15 | 15 of 15 |
| Tokens added, median (range) | 30,431 (19,441 to 39,118) | 31,579 (25,068 to 39,378) | 35,580 (25,183 to 41,089) |
| Estimated cost, median | $0.69 | $0.74 | $0.72 |
| Tool calls, median | 9 | 10 | 10 |
| Seconds without the build, median | 73 | 74 | 86 |

No list has a name missing or a name too many. The tool side has as many right lists and 17% more median tokens than the plain side, where the
rule asks for 15% fewer. The ranges overlap, so this is no evidence that `mitos` costs more. It is only no sign that it saves something.

**The setup** added 47,285 tokens ($0.84) in one session. With nothing saved for each task, it is not paid back.

**What the agents did:**

- All ten agents of the plain and hint sides did it the same way: a short Lean script over the compiled files.
- All five agents of the tool side opened the skill and ran `mitos ask`, without being told to. So the skill does lead to it.
- **All five then wrote the same Lean script too**, to check the answer. They paid for both ways.
- No agent of the three sides looked at GitHub or at this plan. None ran two `mitos ask` at the same time, so #1752 could not happen.

**Why they did not stop at the answer:**

- **The short answer leaves out what was asked for.** It stops at 10 direct uses, and these names have 11 or 12. It is 2 to 3 KB. All five also
  asked with `--all`, which adds the indirect uses and each file that is not built: 12, 17 and 65 KB for the three names.
- **It says `OPEN`** because of files outside the folder of the question, such as `core/Mitos/Impl`. It does not say that the direct uses in
  `core/Mitos/Core` are all there.
- One agent wrote that the output "mixes direct and indirect uses and shows nothing about auxiliary lemmas".

The cheapest agent of the tool side had all names after about 9,300 added tokens and ended at 25,183. The rest was the check and the answer.
That is one agent, and it does not show what a better answer would save. #1753 is about that answer.

**Weak points, seen after the run:**

- **The task gives most of the hint away.** Its text says "also if a tactic put it there", and each side got that. So the hint side differs less
  from the plain side than planned, and the trial says little about what the hint is worth. A next task should not say it.
- The checkouts were clones of one commit with the remote still set, not trees without a remote as planned. No agent of the three sides used it.

**What follows by the rule.** The skills are deleted. This is for the owner to decide.

## A pilot, which does not count

One session of the tool side on 28 Dec 2026, with three other names: `Query.Body.premises`, `Snapshot.jFile` and `Rules.chainOf`.

- **A session of its own works.** The build took 3 minutes there, and the tokens of each request can be read.
- **All three lists were right**, 37 names. The agent opened the skill and ran `mitos ask` without being told to.
- **It found a mistake in Truth.lean**, which took the lemma `Correct.eq_evidence_iff` for a helper of Lean. That is fixed. The answer for the
  names of the trial stays the same, with the same SHA-256.
- **It did not stop at the answer of `mitos`.** The context grew by 39,600 tokens from 82,100. About 27,500 of these came after it had the answer,
  mostly to check it with a Lean script of its own. The answer was `OPEN`.
- So an agent can write such a script by itself. **The plain side may get all lists right too**, and then only the tokens decide.

## Limits known now

- The names were chosen because a search does not find their users. The result says nothing about names where it does. Of 238 direct uses of 60
  names here, 80 are not written in the source.
- It is a question and not a change. Whether a better answer leads to a better change is not measured.
- One repository, one language, one model.
- The first two trials took 126,000 to 205,000 tokens for each agent. Sixteen agents at that rate are 2 to 3.3 million tokens. The pilot ended with a
  context of 122,000, counted with what it started with.
