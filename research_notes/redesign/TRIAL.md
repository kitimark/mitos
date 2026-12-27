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
