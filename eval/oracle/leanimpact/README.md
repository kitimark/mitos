# eval/oracle/leanimpact: Lean import paths and module impact, labelled by hand

These are the expected answers for stage 4B of the [Lean source pilot](../../../plan/phase-4.md#lean-source-pilot)
(#1391), written before any path or impact rule for Lean modules exists. A label says which import
routes lead from one module to another, which modules are downstream of one, what remains when an
import is withdrawn, and what the answer could not see.

```sh
cd eval/oracle && trace/fetch-pins.sh "$PWD/leanimpact/testdata/mitos" && go test ./leanimpact
```

The fetch needs the network once. With `lean` on `PATH`, `LEAN_COMPARE=1 go test ./leanimpact` also
compares every header with Lean's own parser. `eval/oracle/test.sh` runs all of it with the planted
mutants.

**Authorship.** Whoever writes the path, impact or query code does not edit this folder, and nothing
under `Plugins/`, `Models/`, `core/` or `run/` may import or copy its code. Code that disagrees with a
label opens an issue. A label changes only with the source line that shows it was wrong. The labels
are diagnostic: they admit no relation. The counts in the [study](../../../reports/lean-source-study.md)
come from another sample and are no labels.

## What the words mean

- **A module is a file in a context**, written `repository/path`. Its name is not its identity:
  context `wild` holds three modules called `Main`, two of them in one repository, and
  `run/MitosRun/Graph.lean` is in two contexts.
- **A step** goes from a file to one file that can provide one of its explicit imports. Two imports
  of one module are two steps. An import with two possible providers gives a step to each. An
  executable root is a module and provides no import, as in `leanimport/`. The
  modifiers `public`, `meta` and `all` are recorded and stop no step, so a route does not show that a
  name is visible. The implicit import of `Init` is no step, and neither is an import from the
  toolchain, whose modules import nothing of a project.
- **Impact** of a module is every module with a route of one or more steps to it. A module is in its
  own impact only when it is on a cycle. It names modules to inspect. It does not say that
  one breaks.
- **A path** is a list of imports. No file repeats in it, except that a path from a module to itself
  ends where it began. Two imports of one module give two paths.
- **`none` and `unknown` differ.** `none` is a question with no answer in what is pinned, about a
  subject that is there. `unknown` means that the view pins no file of the context for the subject,
  the start of a path or the repository. A file with an unreadable header is there.

## The two fixtures

- `testdata/workspace`: small Lake packages that Mitos owns: `app`, `left`, `right`, `solo`, `wild` and
  `kit`, which is a folder of `wild`. Lake files end in `.fixture` on disk, as in `leanimport/`.
- `testdata/mitos`: real files of Mitos at `d2a89df9`, with the Mathlib and Batteries revisions of its
  `run/lake-manifest.json`. The contexts are `core`, `run` and `eval/score`. Every file that a target
  of these packages or of `examples/acme` maps is pinned, so an importer with no label fails the test.
  Of Mathlib and Batteries only the three modules on the paths and two Lake files are pinned.

## The files

Every table is tab-separated, starts with a `#` header, and uses `-` for an empty field. Lists use
commas. The order of rows has no meaning. Supports stand in the order of the header, and gaps in
this order: `unexamined` and `part` together as `packages.tsv` lists the packages, then `unpinned`,
`unreadable`, `no-provider` and `outside`. Offsets are zero-based UTF-8 bytes.

| File | One row is |
|---|---|
| `contexts.tsv` | One build: the folder that Lake opens, and whether `steps.tsv` holds all its steps or only those that its questions use. |
| `packages.tsv` | One package of the context, with its files pinned as `whole`, in `part` or `none`. |
| `targets.tsv` | One library or executable, its source folder and the modules it holds. `A.*` is `A` and all below it, `A.+` only what is below. |
| `imports.tsv` | One import with an ID, its modifiers and the `byte:text` of its name. The number in the ID is its place in the header. |
| `steps.tsv` | One import and one file that can provide it. `unique` is `yes` only for one provider in a context whose packages are all `whole`. |
| `views.tsv` | One change to a context: imports withdrawn, and files or whole repositories that are not pinned. `base` changes nothing. |
| `coverage.tsv` | What a view cannot see. Every gap counts for every question of the view. This is the cautious reading. |
| `outcomes.tsv` | One question, answered or not. `of` is the subject, and a path question also has a `from`. |
| `impact.tsv` | One downstream module, with its name, the length of its shortest route, its supports and `sure`. |
| `paths.tsv` | One route, as import IDs in order. |
| `bounds.tsv` | How many routes have at most `bound` steps, and whether others are left out. A bound never changes `found`. |
| `repositories.tsv` | One repository that a repository affects, over the steps in `steps.tsv`. |

**`supports`** are the module's own imports, each once, that have a step to the subject or to a
module of the answer. On a cycle a support can lead back to the module itself, so a support alone
does not keep a module in the answer. `loop-last` is that case. **`sure`** is `yes` when some route,
not always the shortest, has only `unique` steps.

**A view changes `unique` in one way.** A repository that is not pinned makes its packages `none`, so
no step of the view is unique (`no-right`). A file that is not pinned keeps its known name and still
counts as a provider: it takes its own steps away and makes no other step unique (`no-one`,
`no-both`).

| Gap | Meaning |
|---|---|
| `unexamined:<package>` | No file of the package is pinned. |
| `part:<package>` | `packages.tsv` says `part`, so an importer or a route can be missing. |
| `unpinned:<file>` | The view takes this file away. Its name is known and its imports are not. |
| `unreadable:<file>` | Lean refuses the header, which then supports no import, not even one before the error. |
| `no-provider:<import>` | No file provides the import, although every package is whole and it is no toolchain module. A withdrawn import leaves no gap. |
| `outside:<file>` | No target of any context maps this file, so its imports are in no answer. |

## The cases

| Item of the plan and #1391 | Case |
|---|---|
| Alternative paths from Mitos through Mathlib to Batteries | `run`: `Tables` reaches `Batteries.Data.List.Lemmas` by four routes, two of them through `MitosTable` |
| Remove one support, then the last | `run`: `route-1` to `route-4`. `app`: `one-copy` then `twice-last`, `diamond-one` then `diamond-last` |
| One route does not show that an import is needed | `route-1`: without its own import of `Mathlib.Data.List.Basic`, `Tables` still has three routes. `shared-step` cuts the one import that all four use |
| Downstream of `Mitos.Impl.Resolve` | `base` of `core`, `run` and `score` |
| A second support in Mitos | `no-indexed`: `MitosRun.Graph` also imports `Mitos.Proofs.Run`, so only `ResolveIndexed` leaves the answer. `last` removes both |
| Names that are no imports | `Challenge.Resolver` declares `Mitos.Impl.resolve` and imports no implementation. `App.Near` has the import in three comments and a string |
| Same-repository links, repeated imports | `app`: `app-*`, `twice-*` and `flags-1` with `flags-2`, one `public` and one `meta` |
| A cycle | `app`: three modules of `Loop`, one module that enters it, and `Loop.Self`. `loop-open` cuts it. `loop-last` cuts the only way of those three to `Left.Base` |
| A route stops at its target and never returns to its start | `app`: `Loop.Entry` to `Loop.A`, and `Loop.B` to `Left.Base` |
| An isolated root | `app`: `App.Alone` has impact `none` with complete coverage, and no path to itself |
| Missing pins | `no-right`, `no-one`, `no-base`, `no-nodup` and `no-mathlib`. `no-both` leaves one of three providers, which does not make it sure. `no-wild` takes a repository with two packages |
| Ambiguous providers | `wild`: `Shared.Both` is in `left`, `right` and `wild`, whose own file imports that name. `Wild.Long` is nearest by an unsure step and sure by a longer route, until `sure-cut`. `Wild.RingA` and `Wild.RingB` cannot make each other sure. `Twin` is in two packages of one repository, and stays ambiguous although both lead to `Left.BaseExtra` |
| An import that only an executable root or the toolchain has | `wild`: `Wild.Exe` |
| The repository view | `solo`: `left` affects the repository `solo` through `right`, although no module of `solo` is downstream of `Left.Base`. `right-one` and `right-last` withdraw its supports |

The other contexts of the pin that hold `Mitos.Impl.Resolve` (the root package, `examples/acme` and
`eval/mutants`) have no labels. Neither do the `Refute.lean` files of `eval/mutants/cases/`, which import it
in no Lake target. One of them is pinned to show the `outside` gap.

## What the test checks

1. Each pinned file has the pinned blob. The targets are those of each `lakefile.toml`, and the
   packages are those of the manifests.
2. Every import and step is read again from the sources, and none that a question needs lacks a label.
3. Each impact answer is checked as a certificate: every step into it starts in it, its supports are
   exactly those steps, and each distance is one more than that of its nearest support.
4. Paths, bounds, repositories, gaps and outcomes are derived again, and every row belongs to a
   question. The test also fixes the number of questions, so deleting one whose answer is `none`
   fails.

The labels and the check have one author, so the check finds slips and not a shared misreading.
`whole` is not checked offline, because the test sees only the pinned files.

Another agent, which did not write the labels, derived the answers from the sources without this
check and found no wrong row. It then ran about 120 wrong rules against the tables. Some agreed with
every label, and the cases that catch them were added after that.

By hand, once, `lake query <package>/+<module>:transImports` of Lake 4.37.1 gave the same downstream
sets as the `base` rows of `core`, `run`, `score`, `app` and `solo`, apart from `Loop`, which Lake
refuses. CI does not repeat it. A scan of all of Mathlib, Batteries and the other eight packages found
no fifth route from `Tables`.
