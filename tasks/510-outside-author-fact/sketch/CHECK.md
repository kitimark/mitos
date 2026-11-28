# How this sketch was checked

The files sit at their repository paths under `gate/`. Copied over a checkout of main at
357b41f, they replace or add exactly these files:

- New: `gate/MitosGate/Apps.lean`, `gate/MitosGate/Provenance/Outside.lean` and
  `gate/MitosGate/Provenance/OutsideFixtures.lean`.
- Edited: `ModelIdentity.lean`, `Provenance/Decode.lean`, `Provenance/Fixtures.lean`,
  `SnapshotCli.lean`, `ProvenanceCli.lean` and `Snapshot.lean`, all under `gate/MitosGate/`,
  plus `gate/ProvenanceProviderTest.lean`. The last two of those three are the merged files (see
  "Main moved: #599").

## Build

Each module was compiled with plain `lean` from toolchain v4.35.0, the version that main's
`lean-toolchain` pins, with `LEAN_PATH` set to a fresh output directory over main's own build.
A module was recompiled when its source differs from main's, or when it imports one that does.
The targets were `MitosGate.Snapshot` (which runs the standard-axiom audit over every
`Provenance.Fixture` and `Snapshot.Fixture` theorem plus the listed statements),
`MitosGate.SnapshotCli`, `MitosGate.ProvenanceCli` and `ProvenanceProviderTest`. Every module in
that closure compiled.

- `sorry`: 0. `admit`: 0. The sketch adds no axioms.
- `Provenance/OutsideFixtures.lean` has 36 theorems and took 106 s. `Outside.lean` has 19
  theorems and `Apps.lean` has 8. All times are from one run.

## Main moved: #599

#599 merged after 357b41f and changed two of the edited files on main: `SnapshotCli.lean` and
`Snapshot.lean`. The sketch now carries those two files already merged, so copying the whole
sketch over main keeps #599's changes. The merge is a three-way merge (base 357b41f, main at
ed7567d, the sketch) that gave one conflict in each file, and each conflict keeps both sides:

- `Snapshot.lean`: the audit list takes #599's seven names and then the sketch's thirteen, and
  the two imports are #599's.
- `SnapshotCli.lean`: `run` takes the sketch's two loops, and the second loop keeps #599's
  `let mut notes : Array Json := #[]` beside `out`. #599's `notes` push, `noteJson` and its final
  `{"prs": ..., "notes": ...}` line merge without a conflict.

Main's two files have not changed since ed7567d, so the merge still holds at main's current tip.
With that merge over main at ed7567d, `lake build` built all 719 jobs, the Snapshot audit
included (637 s, `OutsideFixtures` 101 s), and `lake env lean gate/ProvenanceProviderTest.lean`
exited 0. Each figure is from one run, made while the design was placed in `tasks/`.

Comments were removed from the sketch files after that build, and the code lines are unchanged.
The files as they now stand were copied over main at f966e9b: `lake build mitos-gate` built 721
jobs and `lake env lean gate/ProvenanceProviderTest.lean` exited 0 (one run each).

## Mutants

Every mutant replaces one guard and was then rebuilt.

**Statement layer.** Seven mutants were applied to the full sketch, and all seven are killed.
Five fail in `Outside.lean`'s own theorems. `task` survives those theorems and is killed only by
the fixture `claimForAnotherPullIsIgnored`. `digit` fails in `ModelIdentity.lean`.

**Fixture layer.** `Outside.lean`'s statements were removed first, so only the fixtures can kill
a mutant. A control with no mutant built (103 s). Eleven mutants were run, and each one fails a
kernel check at a named fixture. The [task file](../../510-outside-author-fact.md)'s Cheat cases
table maps each mutant to the fixture that kills it. The mutants ran at 357b41f only.

## Not checked here

These need the build pull request:

- `lake check`;
- the native tests (`snapshot-test.sh`, `provenance-hook-test.sh`, `pr-state.test.sh`);
- the two shell fetch lines;
- `provenance-provider-mutants.py`.

The [task file](../../510-outside-author-fact.md) lists each of them.
