# Improvements found while building and using mitos-next

Each entry is written to become one issue. None is open yet.

## Found in Mitos

1. **No check compiles `eval/score/GoImportProbe.lean` or `GoImportProfile.lean`.** They are optional diagnostics that
   `GoImportProfile.md` explains, so a change to what they import can break them unseen. Build them in a lane, or delete them.
   Found by `mitos-next doctor`.
2. **No pull request compiles a mutant case.** #1656 broke one, and #1667 repaired it after the nightly. `mitos-next checks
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
