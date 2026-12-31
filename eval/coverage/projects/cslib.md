# Mitos on CSLib

CSLib at `9d63f629` (Lean v4.38.0-rc2, with Mathlib), the newest Mitos download of 2026-12-28. One run of each, on 4 cores. `lake exe cache
get` took 75 s, then `lake build` and the tests 4 minutes. The checkout was 7.8 GB after the download of Mathlib.

**Now** (30 Dec 2026, `cli-683f0e3e8c27`): each question is answered again. All 53 names are reached, and the five answers as a whole are `OPEN`. The reader takes
4 s. From `cli-252c05b18ab7` on each question had ended with an error, `the group lean: unfolded in … is described twice`: a later file had an equation that Lean
made of a declaration of an earlier one.

## What a person has to do

`mitos setup` drafted 4 checks. The `config` of `cslib.toml` has 6, each change with a comment:

- **The draft had `lake exe mk_all` without `--check`.** `mitos run` then rewrote the tracked file `Cslib.lean`.
- `mk_all` needs `targets`, or every answer is open: "names mk_all, which no lakefile defines". A guess.
- Add `--wfail --iofail`, which the draft dropped, and `lake lint` and `lake shake`, which it did not have.
- Add `reads` to the three checks that look at files which no module imports.
- Put a script of `weekly-lints.yml` in `ignore`. Delete `draft = true`: an agent read the list against CI.

## Six questions, chosen from recent commits before the first run

Each cell has lines / bytes. Mitos is one command and 2 to 3 s (7 s the first time). Search is one `rg` of 0.01 s,
and then reading. "Right" was checked with a Lean script over the built files, and the `example` by reading.

| Question | Mitos | Missed / too much | Search | Better |
|---|---|---|---|---|
| What breaks if `IsIntegral` changes? | OPEN, 23 / 2036 | 0 / 0 of 24 | 31 / 3801 | Mitos: 4 are indirect |
| What rests on the instance `isIntegral_ofGroup`? | OPEN, 17 / 1432 | 0 / 0 of 4 | 1 / 121 | Mitos: no file writes the name |
| What reaches `onlyAtomicAxioms`? | OPEN, 24 / 1612 | 0 / 0 of 4 | 26 / 2654 | same |
| What does `toMarkingLTS_enabled_iff_exists_tr` rest on? | OPEN, 22 / 1727 | 0 / 0 of 8 | 13 / 659 | Mitos: full names |
| What rests on `WeightedNet.firingResult`? | OPEN, 30 / 2410 | 0 / 0 of 13 | 17 / 1841 | Mitos: 5 are indirect |
| Checks for `RelationAlgebra/Basic.lean`? (`mitos checks`) | COMPLETE, 22 / 1951 | 0 with this config | 14 / 672, and CI | Mitos |

The long answers show 10 names and need `--all` for the rest. A part of a structure counts as the structure.

## What Mitos got wrong or did not help with

- **All five `ask` answers are OPEN.** The five lists were complete. Still OPEN with #1784. Of 100 declarations taken
  evenly, 28 answers are COMPLETE and 72 open.
- **COMPLETE missed uses through `@[to_additive]`.** #1796 repairs this.
- `mitos setup` dropped `--check`, `--wfail` and `--iofail`. #1788 keeps them. `mk_all` still needs `targets`: #1799.
- Before the `reads` rows, `checks` for a new file that nothing imports did not list `mk_all --check`, which fails on it.
- `checks` leaves `lake build --wfail --iofail` out for `lake test` with the same flags. A `sorry` probe still failed.

Check: `lake --dir cli exe mitos-coverage project cslib`, with the Lean of the project on PATH
