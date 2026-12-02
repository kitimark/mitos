# Reuse Lean Init for Land's filterMap proof (#787)

goal: Use Lean Init to prove that filtering and mapping words preserves distinct `said` identifiers when retained values equal their word's identifier.
statement: `MitosGate.Land.nodup_filterMap_said`
touches: gate/MitosGate/Land.lean, tasks/787-land-nodup-init.md, ops/runs/2026-12-02/787-land-nodup-init-builder-1.json
checks: Build the gate and FIFO fixtures, run `gate/land-test.sh`, compare the theorem type and axioms against `main`, and check imports and `statements.lock`.

## Design

library: `Init.Data.List.Pairwise` declares `List.pairwise_map` and `List.Pairwise.filterMap`. Both are already available through Land's imports.
reuse: Use `List.pairwise_map` to express distinctness on the input words. Use `List.Pairwise.filterMap` to carry it to the output, with the theorem's hypothesis identifying each retained value.
cut_line: The proof body of `nodup_filterMap_said`.
deferrals: The snapshot and executor follow-ups remain in [#763](https://github.com/kitimark/mitos/issues/763).

## Done when

- The theorem has the same type and axiom dependencies.
- The gate build and Land fixtures pass.
- The import, lock, and run-log checks pass.
