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
