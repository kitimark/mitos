# Improvements found while building and using mitos

Each entry is written to become one issue. None is open yet.

## Found in Mitos

1. **No check compiles `eval/score/GoImportProbe.lean` or `GoImportProfile.lean`.** They are optional diagnostics that
   `GoImportProfile.md` explains, so a change to what they import can break them unseen. Build them in a lane, or delete them.
   Found by `mitos doctor`.
2. **No pull request compiles a mutant case.** #1656 broke one, and #1667 repaired it after the nightly. `mitos checks
   core/Mitos/Core/Snapshot/Record.lean` names that very file first. A pull request could run only the cases that it reaches.
   Measure the time first: the snapshot cases took 1,044 s together in #1667.

## In the tool

3. **Scripts of CI are not seen.** The scan of `.github/` knows `lake` commands and programs under `.lake/build/bin/`. A
   script such as `run/check-evidence.sh` is known only if a person lists it. In a trial, two agents with plain search found
   nightly steps that the tool had left out of an answer that said `COMPLETE`. The programs are now seen, and scripts are not.
4. **Mathlib stays open.** `lake translate-config toml` writes a key twice for its `lakefile.lean`, and Lake refuses its own
   file. Ask Lake for the targets in another way, or report it to Lake.
5. **A wide change gives a long answer.** Of 148 recent commits, 42 get more than eight checks. Leave out a check that another
   one contains, such as `core build` when `lake check` is listed.
6. **A program from a dependency** (`lake exe mk_all` in Cslib) opens the answer, until the table ignores it.
7. **Paths in text.** In 45% of past co-changes the only link was a path in a script or a document.
8. **Names, not files.** A change to one lemma marks every file that imports its module. Lean's `.ilean` files have the uses of
   each name, but only after a build.
9. **Releases.** `install.sh` builds from source. A download for each platform needs a release workflow, and the program has
   93 MB, since it contains Lean's parser.
10. **One tool call.** An MCP server would save the agent the shell call and the reading of the skill.
11. **`mitos ask`: a name that only an extension knows.** If a routes file names `web.Chekout`, which no code has, the walk stops
    there and the answer says `COMPLETE`. A reader could list every name that it knows, and a name that nobody knows would open it.
12. **`mitos ask`: a proved extension can still run other code** than what was proved, with `@[implemented_by]` or `@[extern]`. The
    gate of Mitos has tests for such cheats.
13. **`mitos ask`: an answer repeats the start of each way.** On Argo CD ten operations take 4 to 7 KB. Print the ways as one tree.
14. **`mitos ask`: another language with types.** TypeScript needs its own type checker as a reader, as Go has. The form of an extension
    would let its author work on resolved calls there too.
15. **The old `mitos` in `run/` has the same name.** In the trial an agent ran that one and got no answer. Delete it with its questions.
