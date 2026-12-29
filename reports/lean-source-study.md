# Investigating Mitos with its own Lean sources

[Goal](../plan/goal.md#lean-source-investigations) · [Pilot](../plan/phase-4.md#lean-source-pilot) · [Evidence rules](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/docs/architecture.md#lean-source-analysis)

The first study used [Mitos at d2a89df9](https://github.com/kitimark/mitos/tree/d2a89df941815ccc16dc913198a3c23cbed9bf1f),
Lean 4.37.1 and the [runner's package pins](https://github.com/kitimark/mitos/blob/d2a89df941815ccc16dc913198a3c23cbed9bf1f/run/lake-manifest.json).
It tested three questions a coding agent could ask. These are diagnostic observations
from one sample. No Lean source extractor was accepted and no agent speedup was measured.

## Before editing the resolver, what should I inspect?

Two modules imported `Mitos.Impl.Resolve` directly. Reverse traversal found 20
downstream modules in the sample. In the selected elaborated environments, 26
source-mapped declarations in nine modules referred directly to the constant
`Mitos.Impl.resolve`. They included ten of the twelve theorem names in the
[comparator configuration](https://github.com/kitimark/mitos/blob/d2a89df941815ccc16dc913198a3c23cbed9bf1f/core/comparator.json). The two counts describe
different relationships. Neither predicts the number of failures.

Start at [the runner call](https://github.com/kitimark/mitos/blob/d2a89df941815ccc16dc913198a3c23cbed9bf1f/run/MitosRun/Graph.lean#L136-L142).
Check the [compiler substitution theorem](https://github.com/kitimark/mitos/blob/d2a89df941815ccc16dc913198a3c23cbed9bf1f/run/MitosRun/ResolveIndexed.lean#L214-L219)
as well as the reference implementation. [Issue #1184](https://github.com/kitimark/mitos/issues/1184)
records how edits to the resolver broke these proofs before mutants could be judged.
The [challenge stub](https://github.com/kitimark/mitos/blob/d2a89df941815ccc16dc913198a3c23cbed9bf1f/core/Challenge/Resolver.lean) deliberately uses the same
qualified name as the implementation. A name-only lookup can take an agent to the
wrong environment.

## Which proofs use a Batteries theorem?

[Tables](https://github.com/kitimark/mitos/blob/d2a89df941815ccc16dc913198a3c23cbed9bf1f/run/MitosRun/Tables.lean#L3)
imports [Mathlib.Data.List.Basic](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/List/Basic.lean#L8),
which publicly imports [Batteries.Data.List.Lemmas](https://github.com/leanprover-community/batteries/blob/18769424d1fbdc9c879be31a1c59d2f3aa5622b1/Batteries/Data/List/Lemmas.lean#L331).
The six source references to `List.mapM_eq_ok_iff_forall₂` matched six proof bodies.

| File at the study revision | Lines | Proofs |
|---|---|---|
| [Tables](https://github.com/kitimark/mitos/blob/d2a89df941815ccc16dc913198a3c23cbed9bf1f/run/MitosRun/Tables.lean#L169-L218) | 171, 180, 218 | `mem_of_mapM_ok`, `mapM_ofCells`, `mapM_cells` |
| [Corpus](https://github.com/kitimark/mitos/blob/d2a89df941815ccc16dc913198a3c23cbed9bf1f/gate/MitosGate/Corpus.lean#L348-L358) | 351, 358 | `mapM_ok_map`, `mapM_ok_mem` |
| [Cheats](https://github.com/kitimark/mitos/blob/d2a89df941815ccc16dc913198a3c23cbed9bf1f/gate/MitosGate/Cheats.lean#L849-L851) | 851 | `mapM_map_ok` |

To test necessity, run this from a disposable, trusted checkout at the study
revision with the pinned toolchain and dependencies. The command changes only a
temporary copy.

```sh
git grep -n -F 'List.mapM_eq_ok_iff_forall₂' -- '*.lean'
cd run
lake build MitosRun
trial=$(mktemp -d)
sed '/^public import Mathlib[.]Data[.]List[.]Basic$/d' MitosRun/Tables.lean > "$trial/NoBasic.lean"
lake env lean -DwarningAsError=true "$trial/NoBasic.lean"
```

The temporary file still elaborated. [Nodup](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/List/Nodup.lean#L8)
also imports Basic publicly. This control tests one file. Removing a public import
could still affect downstream consumers.

## What would a change to CompleteWrt affect?

At the same revision, `git grep -n -F CompleteWrt -- '*.lean'` matched 116 lines.
Of these, 105 were in cheat fixtures, five in example plugins, four in core and two
in the gate. One gate match [generates a challenge](https://github.com/kitimark/mitos/blob/d2a89df941815ccc16dc913198a3c23cbed9bf1f/gate/MitosGate/Accept.lean#L85-L101).
The other is [sample error text](https://github.com/kitimark/mitos/blob/d2a89df941815ccc16dc913198a3c23cbed9bf1f/gate/MitosGate/Accept.lean#L773-L783).

The loaded declaration query found three source-mapped uses in ModelExamples.
It excluded the plugin and fixture builds. A dependency query alone misses strings
that generate obligations. Report those separately and disclose the missing builds.

## What the sample covered

- Lean's header parser read 556 tracked Lean files including fixtures and tooling.
  All 1,501 explicit import names matched their source bytes. The 437 imports in
  30 core, 72 gate and 20 runner modules agreed with the ordered names and flags
  in their `.ilean` files. Both checks share Lean's frontend.
- The module inventory added the two Mathlib modules and one Batteries module above.
  A temporary adapter put module names in repository slots and supplied synthetic
  providers. The Mitos resolver matched 317 of 450 import occurrences. The other
  133 were outside the inventory. A separate join and traversal on the same inputs
  agreed on the matches, unresolved IDs and six reverse closures. Synthetic
  providers have no source spans and cannot enter admission.
- The declaration study loaded `Mitos.Proofs.Resolver`, `Mitos.Proofs.Run.Examples`,
  `MitosGate` and `Product` with private information. It inspected constant references
  in types, bodies and proofs and matched declaration locations by module and name.
  It excluded helpers without matching locations. Compiler metadata alone cannot
  establish source completeness or runtime behavior.
