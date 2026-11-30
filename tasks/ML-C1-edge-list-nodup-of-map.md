# ML-C1: Reuse Mathlib for edge list Nodup

phase: 2
goal: The resolver's edge list proof uses List.Nodup.of_map without changing its statement.
statement: none moved
touches: core/Mitos/Proofs/Resolve/Nodup.lean, tasks/ML-C1-edge-list-nodup-of-map.md, ops/runs/
must_not_touch: statements.lock, models.lock, gate/, eval/cheats/, core/Mitos/Core/, core/Mitos/Impl/, core/Challenge/
checks: core build, lake check, lake comparator --paranoid, imports, lock --check
budget: 1 iteration · 1h wall · 60k tokens
escalation: hint → stronger model

## Context

[#652](https://github.com/kitimark/mitos/issues/652), step 1 of #595. This proof-only row has no prerequisite.

## Design

depth: build
revisit_when: none
modules: Proofs/Resolve/Nodup.lean owns the resolver edge Nodup proof.
types: none
statements: none changed
reuse: Use List.Nodup.of_map with Edge.key and the existing resolve_edges_nodup proof.
library: Mathlib.Data.List.Nodup already provides List.Nodup.of_map. Keep the assumptions proofs until ML-C5b changes them.
fixtures: existing resolver proof checks; no fixture changes
cut_line: one proof, no new import or lock entry
deferrals: the assumptions Nodup lemmas belong to ML-C5b (#657)
owner_decisions: none

## Done when

- [x] Compiles on the pinned Lean and Mathlib versions.
- [ ] Comparator, imports and lock checks finish.
