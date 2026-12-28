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
