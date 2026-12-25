# Lean module impact pilot

**Report for [#1391](https://github.com/kitimark/mitos/issues/1391), stage 4B of the [Lean source pilot](../plan/phase-4.md#lean-source-pilot) · 25 December 2026 · Scans of [7971b19](https://github.com/kitimark/mitos/commit/7971b197924e016268b0f401d4b45f60434cad5a)**

`mitos impact` and `mitos path` match every hand label of both fixtures, and they confirm nothing that
the labels leave open. For most files of Mitos the text is short. For the files at the bottom of `core/` it
is not, and [a limit](#how-long-is-the-text) would help there. These results stand apart from the Go oracle
and from the 13 pins of the dependency baseline (#1314).

## Do the answers match the labels?

[`eval/oracle/leanimpact/`](../eval/oracle/leanimpact/README.md) holds the labels of #1419, written before
any of this code. Each of their views becomes a snapshot, which is written and read as a scan's is, and the
function behind the two commands answers it.

A label counts here once for each question that uses it.

| Rows from the labels, all matched with none missed and none extra | `workspace`, 17 views | `mitos`, 14 views |
|---|---:|---:|
| Whether an answer is found, empty or unknown | 93 | 33 |
| Steps from a file to a possible provider, before any view takes something away | 66 | 102 |
| Impact: module, distance, supports, sure | 190 | 125 |
| Routes | 33 | 12 |
| The shortest routes, their length, and whether longer ones exist | 57 | 22 |
| Routes up to a bound, how many, and whether longer ones exist | 43 | 20 |
| Repositories | 17 | 5 |
| Coverage and gaps | 36 | 169 |
| **Impact and steps confirmed where the labels are not sure** | **0** | **0** |

The views withdraw one import, then the last one, and take away files and whole repositories. The fixtures
hold cycles, an isolated root, repeated imports and imports with two possible providers.

The answers also name gaps that the labels do not: 29 in `workspace` and 284 in `mitos`. The step prints
each one. Of the 284, 270 are imports with no known provider in a context where some package is not known.
The labels name such an import only where every package is known. The other 14 say in general words that
packages are not known, beside a label that names one. The gaps of every reply must also be exactly
those of the spec's definition, and its steps those of the labels that the view leaves. The labels of `mitos`
leave some steps out. Those are checked only for not being confirmed.

**What was read, and when.** The commands and the comparison were committed before their author opened a label
table. Until then the author had read the README of the labels, the header line and row count of each
table, and part of its Go test. The first run matched every row. It failed all the same, since three
views printed one gap twice where an import has two reasons for it. The comparison now counts that gap
once. No label changed.

**Does the comparison notice a difference?** One row of each of seven `workspace` tables was deleted or changed,
in a copy. Thirteen of the 14 edits failed the step. A deleted row of `bounds.tsv` passes, since that table
holds the questions as well as the answers. A repeated row is refused when the table is read.

## What does Mitos say about its own code?

One scan holds Mitos, Mathlib and Batteries at the pins of `run/lake-manifest.json`: 10,705 files that were read.

- **A change to `core/Mitos/Impl/Rules/Resolve.lean`** can reach 25 files in `mitos/run`. A Python reader that
  shares no code with Mitos counted 25 too, on an earlier revision.
- **`run/MitosRun/Tables.lean` reaches `Batteries.Data.List.Lemmas`** by four routes and no
  other: one of two imports, two of three and one of four. All four end with the import of that module in
  `Mathlib/Data/List/Basic.lean`, so the file does not reach the lemmas without it in this scan.
- **Nothing is confirmed in these contexts.** Mathlib configures its build in a `lakefile.lean`, which Mitos
  does not run, and other packages of the runner are not in the scan. Each answer says so.

## How long is the text?

Without a limit, the text of `mitos impact` has one line for each file. This counts every Lean file of Mitos that
a build holds, on a scan of Mitos alone. A token is about four bytes here, which is an estimate. No
tokenizer ran.

| `mitos impact` for one file | Files asked | Median | 9 of 10 at most | Longest |
|---|---:|---:|---:|---:|
| Default: every context that holds the file | 440 | 18 lines, 1.3 KB | 121 lines, 7.9 KB | 816 lines, 49 KB, about 12,000 tokens |
| `--context mitos/run` | 160 | 16 lines, 0.9 KB | 72 lines, 4.2 KB | 137 lines, 8 KB, about 2,000 tokens |
| `--all` | 440 | 1,099 lines, 95 KB | 3,326 lines, 285 KB | 7,427 lines, 723 KB, about 180,000 tokens |

| File | Default | `--context mitos/run` |
|---|---:|---:|
| `core/Mitos/Core/Fact.lean` | 816 lines, 49 KB | 137 lines, 8 KB |
| `core/Mitos/Core.lean` | 755 lines, 47 KB | 125 lines, 7 KB |
| `core/Mitos/Impl/Rules/Resolve.lean` | 114 lines, 7 KB | 28 lines, 1.6 KB |
| `gate/MitosGate/Accept.lean` | 58 lines, 4 KB | not in it |
| `run/MitosRun/Cli.lean` | 20 lines, 1.3 KB | 10 lines, 0.6 KB |

With Mathlib in the scan, one lemma file of Batteries lists 7,260 files in 526 KB. In `mitos/run` the four
routes from `Tables` take 21 lines, 1.6 KB.

**Too long for some files.** The default passes 50 lines for 121 of the 440 files. Much of that length is
files that several contexts share: six contexts hold `Fact.lean`. **Suggestion, not part of this change:** list
the 40 nearest files of each context, count the rest by distance and folder, and leave the whole list to
`--all`. The longest default would then be about 260 lines. The answer itself would not change, only its text.
Whether these commands save an agent anything over plain search was not measured here.

## What does it cost?

Whole commands, five runs each, on four shared cores at 2.1 GHz. The time includes reading the
snapshot.

| Command | Scan | Median | Spread | Peak memory |
|---|---|---:|---|---:|
| `impact` of `Resolve.lean` in `mitos/run` | Mitos | 0.49 s | 0.31 to 0.52 s | 123 MB |
| The same | all three | 3.60 s | 3.12 to 4.33 s | 271 MB |
| `impact` of `core/Mitos/Core.lean` in every context | all three | 9.93 s | 7.79 to 12.04 s | 409 MB |
| `impact` of a Batteries lemma file in `mitos/run` | all three | 3.17 s | 2.96 to 3.43 s | 275 MB |
| `impact` of the repository `batteries` in `mitos/run` | all three | 2.98 s | 2.79 to 3.43 s | 283 MB |
| `path` from `Tables.lean`, `--steps 4` | all three | 3.11 s | 2.97 to 3.84 s | 269 MB |

One scan of the three repositories took 51 s, with the workers already in the cache.

## Limits

- The labels cover the function behind the commands. The text itself is checked by the examples of
  `run/RunTest/Suite/Impact.lean`, and so is the JSON, which came after this report.
- The labels have no column for the imports that every route needs, the way through a library, the
  distance, imports and status of a repository, the reason of a gap, the count of imports between two files, or
  the files that import by name only.
  Theorems cover all of these (`MitosRun.Impact.replies_right`). The 313 gaps above are checked
  against the spec's definition and not against a label.
- A question that is deleted from the labels is not asked. The Go test beside the labels guards their number.
- A misreading that the labels and the code share would pass. So would a form that no fixture holds.
- How a scan finds its build contexts is outside this comparison, and so is the hand-read row that gives
  Mathlib its library.
- An importer is a file to inspect. Nothing here says that it breaks.

## To repeat it

```sh
.github/scripts/oracles.sh lean-imports
lake --dir run build mitos
run/.lake/build/bin/mitos scan --repos repos.tsv --out scan
run/.lake/build/bin/mitos impact mitos/core/Mitos/Core/Fact.lean --snapshot scan/snapshot.jsonl | wc -lc
```

`repos.tsv` has a row for Mitos at the commit above. The three-repository scan adds the revisions of
Mathlib and Batteries that `run/lake-manifest.json` pins. No upstream file is stored here.
