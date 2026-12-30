# Mitos on Batteries

Batteries at `22e7ff97` (Lean v4.38.0-rc2), the newest Mitos download of 2026-12-28. One run of each, on 4 cores. Mitos is built with
Lean v4.37.1, and both `ask` and `checks` worked. `lake build` and the tests took 1.5 minutes first.

## What a person has to do

`mitos setup` drafted 5 checks. The `config` of `batteries.toml` has 6, each change with a comment:

- Add `lake lint` (lean-action runs it) and `lake env lean scripts/check_imports.lean`. The draft had neither.
- Add `--wfail`, which the draft dropped. Also on `lake test`, see below.
- The draft ran `lake build Batteries:docs` at the root and lost CI's `working-directory: docs`.
- Add `reads = ["Batteries/**"]` to the two checks that find files by themselves.
- Delete `draft = true`. The skill says to ask the user first. Here an agent read the list against CI.

## Six questions, chosen from recent commits before the first run

Each cell has lines / bytes. Mitos is one command and 0.6 to 0.8 s (18 s the first time, which builds the reader).
Search is one `rg` of 0.01 s, and then reading. "Right" was checked with a Lean script over the built files.

| Question | Mitos | Missed / too much | Search | Better |
|---|---|---|---|---|
| What breaks if `List.toChunks` changes? | OPEN, 39 / 2418 | 0 / 0 of 14 | 36 / 3647 | Mitos, a little: a list of names |
| What rests on `ByteArray.map`? | OPEN, 36 / 2107 | 0 / 0 of 11 | 30 / 2989 | Mitos: `.map` means many things |
| What does `data_mapM` rest on? | OPEN, 15 / 870 | 0 / 2 of 4 | 9 / 444 | same |
| What calls `HexFloat.parse`? | OPEN, 24 / 1434 | 0 / 0 of 2 | 45 / 3554 | search: it shows the test |
| What uses `Nat.le_sqrt`? | OPEN, 15 / 962 | 0 / 0 of 3 | 4 / 365 | search |
| Checks for `MersenneTwister.lean`? (`mitos checks`) | COMPLETE, 16 / 936 | 0 with this config | 4 / 362, and `build.yml` | Mitos |

## What Mitos got wrong or did not help with

- **All five `ask` answers are OPEN**: a script that no target builds, and files with an `example` or a command. Still so
  with #1784, with fewer reasons. Of 100 declarations taken evenly, 29 answers are COMPLETE and 71 open.
- `data_mapM` also lists `mapMUnsafe` (`implemented_by`, not in the proof) and `ByteArray.size.eq_1` (made by Lean).
- `HexFloat.parse`: `BatteriesTest/hex_float.lean` reaches it through `hexf!`. The answer hides it in
  "[3 more like this]" and says that no such file has the word `parse`. `--all` names the file.
- `checks` left `lake build --wfail` out for a plain `lake test`, so a `sorry` passed `mitos run`. #1783 repairs that.
- `mitos setup` dropped `--wfail` and the folder `docs`. #1788 keeps both and drafts `lake lint`.
- Before the `reads` rows: a new `Batteries/Data/MitosProbe.lean` gave COMPLETE, `NO CHECK BUILDS OR READS` and
  `PASSED 0 of 0`, but `check_imports` fails on it. A trailing space passed `mitos run` and fails CI.
- The CI steps that are `grep` in the workflow (long lines, `import Lean`) are in no list.

Check: `lake --dir cli exe mitos-coverage project batteries`, with the Lean of the project on PATH
