# mitos

**I changed this file. What do I have to build and test?** `mitos` answers that for a Lean project. It follows imports
across every Lake package of the repository, and says which checks no pull request runs.

This is an experiment: step 1 of [the redesign](../research_notes/redesign/README.md). It is the new `mitos`. The
old one in `run/` goes away as its questions move here. Nobody uses either yet, so names and files can change without notice.

## Use it

```bash
cli/install.sh             # builds in seconds, without Mathlib, into ~/.local/bin
cd <your Lean project>
mitos setup            # drafts mitos.toml from CI, and installs a skill for agents
mitos checks           # everything that changed since the main branch
mitos checks A/B.lean  # one file, also before you edit it
mitos run 'lake test'  # run a check, and remember that it passed on these files
mitos doctor           # what it cannot read, and the Lean files that no check builds
```

An answer starts with `COMPLETE` or `OPEN`. An open one says why. A new project starts open, until a person has read the
drafted `mitos.toml` and deleted `draft = true`. [The skill](skill/SKILL.md) explains the rest, and
[Mitos's own table](../mitos.toml) is an example.

## Where each fact comes from

| Fact | Read by | If it cannot be read |
|---|---|---|
| Which file imports which | Lean (`lean --deps-json`), with no build | The answer is open |
| What a build starts from | Lake's parser. A `lakefile.lean` is translated by `lake`, which runs it | The answer is open |
| When a check runs, and what it reads | `mitos.toml`, written by a person | A `lake` command of `.github/`, or a program under `.lake/build/bin/`, that the table lacks opens the answer |
| What changed | Git | Error |

It runs your own project's `lake` and `lean`, like any build. Run it on other people's code only where you would build that code.

## What is proved

`Mitos/` holds the types and the walk, with proofs in [`Mitos/Answer.lean`](Mitos/Answer.lean): an answer is true if its
links are (`ask_sound`), it leaves nothing out if the reports are true (`ask_complete`), and it says "complete" exactly when
nothing that the readers left open can add a step (`complete_iff`). `Cli/` holds the readers and the printing. They are
tested by [`test.sh`](test.sh) and not proved.

The proof needs only Lean's own library. Where Mathlib or CSLib would save real work, use them in a package of proofs that
the program does not import, so that an install stays small.

## What it does not do

- Follow a path that is only named in text. Use `rg`.
- Say that something is broken. It says what can be.
- See a CI command of another kind, such as a script, unless the table has it. So `COMPLETE` is only as good as the table.
