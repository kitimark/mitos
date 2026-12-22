# eval/oracle/leanimport: Lean imports and their Lake providers, labelled by hand

These are the expected answers for stage 4A of the [Lean source pilot](../../../plan/phase-4.md#lean-source-pilot)
(#1390), written before any Lean import extractor or provider rule exists. A label says where an
import is, which modifiers it has, which files can provide it and what evidence is missing.

```sh
cd eval/oracle && trace/fetch-pins.sh "$PWD/leanimport/testdata/mitos" && go test ./leanimport
```

The fetch needs the network once. With `lean` on `PATH`, `LEAN_COMPARE=1 go test ./leanimport` also
compares the labels with Lean's own parsers. `eval/oracle/test.sh` runs all of it with the planted
mutants, and in CI it fails without `lean`.

**Authorship.** Whoever writes the extractor or the provider rule does not edit this folder, and
nothing under `Plugins/`, `Models/`, `core/` or `run/` may import or copy its code. A plugin that
disagrees with a label opens an issue. A label changes only with the source line, or the line of
Lean or Lake, that shows it was wrong. The labels are diagnostic: they admit no relation.

## The three fixtures

- `testdata/headers`: small files that each hold one hard case. They have no Lake files.
- `testdata/workspace`: a Lake workspace that Mitos owns, with the packages `app`, `left` and
  `right`. Its inventory is complete, so an answer there can be unique and a file can be absent. Its
  Lake files end in `.fixture` on disk, because the Lean bump finds every `lakefile.toml` and
  `lean-toolchain` by name. The labels use the real names.
- `testdata/mitos`: real files of Mitos at `d2a89df9` and of the Mathlib and Batteries revisions in
  its `run/lake-manifest.json`. `pins.tsv` gives each commit and Git blob. The files are fetched into
  `repos/`, which Git ignores.

## The files

Every table is tab-separated, starts with a `#` header, and uses `-` for an empty field. A token is
`byte:text`, with a zero-based UTF-8 byte offset in the original file. The parts of a module name are
joined by `|`, because an escaped part can hold a dot.

| File | One row is |
|---|---|
| `files.tsv` | One Lean file: its role, the state of its header, the `module` and `prelude` tokens, its implicit imports, and the byte where the header ends. When the state is not `ok`, that byte is where the problem starts. A missing name is placed at its `import`. |
| `imports.tsv` | One explicit import, in source order, with an ID, the `public`, `meta`, `import` and `all` tokens, the name as written and the module that it spells. |
| `targets.tsv` | One library or executable of a Lake file, with the bytes of its name, `srcDir`, roots and globs. |
| `contexts.tsv` | One build context: the folder that Lake opens, whether the inventory is complete, and the files whose imports are asked about there. That is a chosen subset: a file of `modules.tsv` that is not asked about in a context has no label there, which does not mean that it has no answer. |
| `packages.tsv` | One package that the context can see, in the order of its manifest. |
| `modules.tsv` | One provider: a file, the target that maps it and the module name that follows. It has no span, because a file does not spell its own module name. |
| `answers.tsv` | One witness: an import, a target and the file. Two targets that map one file are two rows. |
| `outcomes.tsv` | One question: which file provides this import in this context. |

An outcome is `one`, `conflict` (several files) or `unresolved`. It counts files, not witnesses.
**`unique` is the column for false unique answers.** It is `yes` only for one file, with no reason
against it, in a complete inventory whose packages are all `toml`.

| Package mapping | Meaning |
|---|---|
| `toml` | Every library and executable of its `lakefile.toml` is labelled. |
| `code` | Its Lake file is a Lean program. A person read the one declaration that is labelled, and nothing ran it. Another declaration could also match, so no answer is unique. |
| `unexamined` | No file of the package is pinned. This too leaves every answer of the context provisional. |

| Reason | Meaning |
|---|---|
| `not-pinned:<file>` | A target maps the module to this file, and the pins do not hold it. |
| `no-file:<file>` | The same, and the complete inventory has no such file. |
| `no-target` | No examined target maps the module. |
| `executable-root:<target>` | Only an executable has this root. Lake does not resolve an import to it, so a clean build fails. The import can still load when the root was built before. |
| `toolchain` | The module is under `Init`, `Lake`, `Lean` or `Std`, which Lean ships. No toolchain source is pinned. |
| `unsupported-component` | A part of the name is `..`, `.`, empty or holds a slash. It can stand next to `no-context`. |
| `no-context` | No target of the three contexts maps the importing file. |

A file's role comes from its path in its own repository: `cheat` for `eval/cheats/` and
`eval/mutants/cases/`, `vendored` for `gate/vendor/`, `test` for the test folders, `generated` for a
"Generated by" first line, and `source` otherwise. No tracked Lean file of the pin has such a first
line, so the workspace holds the generated case.

## The cases

| Item of #1390 | Case |
|---|---|
| Ordinary and meta import of `Score.GoImport` | `mitos`: `bench-1` and `bench-4` |
| Nested comments | `headers`: `comments.lean`, with nine decoys |
| Escaped identifiers | `headers`: `escaped.lean`. `«A.Plain»` is one part, and `A.«..».Secret` keeps its `..` |
| Unicode | `headers`: `unicode.lean`, where bytes and characters differ from the first line, and `crlf.lean` |
| Repeated names | `headers`: `repeated.lean`, with three identical imports and three imports on one line |
| Invalid header | `headers`: the eight `invalid:` files |
| Implicit imports | The `implicit` column. A file without `prelude` imports `Init` twice, once as `meta`, with no span |
| Unsupported form | `headers`: the three `unsupported:` files. `workspace`: `app-12`. `mitos`: `cheat-3` |
| Two `Main` modules | `mitos`: `gate/Main.lean` in `root` and `run/Main.lean` in `run`. `eval/score/Main.lean` is a third. `workspace`: `app-10`, where one context holds two |
| Alternative mappings | `run/MitosRun/Tables.lean` belongs to a target of `run/` and to one of `eval/score/`. `reach-3` has two targets for one file. `app-6` has two files |
| Missing target or file | `app-7`, `app-8`, `app-11`, and every `not-pinned` row |
| A candidate that hides a broken one | `app-5`: `left` holds the file, and `right` maps the same module without one. Lake stops there |
| No build context | `guards-1`, whose file says that no Lake library holds it, and the cheat fixtures |

The owner accepted three readings on 22 Dec 2026 (#1398):

- **A header that is not `ok` supports no import**, not even one before the problem. Its state is
  the gap.
- **`unsupported` marks a header that Lean accepts and a reader should not trust.** Lean and Lake
  read `importA.Two` and `import allA.Two` differently. A byte order mark makes both see no import.
- **`..` is refused although Lake follows it.** `import App.«..».Main` builds, and reaches a file
  outside the folder that its name suggests.

## What the test checks

1. Each pinned file has the pinned blob, each token is at its byte, and each role follows the path.
2. Between the labelled tokens of a header stand only whitespace and comments, and no import starts
   at its end. A missing label fails.
3. The labelled targets of a `lakefile.toml` are all of its targets, field by field. The packages of
   a context are those of its manifest, at the manifest's revisions.
4. Every module, answer and outcome is derived again from the labelled imports, the labelled targets
   and the file paths. Nothing runs a Lake configuration.

The labels and this check have one author, so the check finds slips and not a shared misreading.
Another agent, which did not write the labels, read them against the sources without this check (#1398).

## The comparison

`parse.lean` prints what `Lean.Parser.parseHeader` and Lake's faster `Lean.parseImports'` read. For
an `ok` header Lean must agree with every label: spans, modifiers, order, implicit imports and the
end. Lake's parser gives no spans and no `public`, so it must agree on the modules, `meta`, `all`,
order and implicit imports. Lean must refuse each `invalid` file. Lake's parser accepts two of them,
`public-all.lean` and `trailing-dot.lean`. A difference after a Lean bump is a finding about the new
Lean, since the labels describe 4.37.1.

The header labels were written first, and the first comparison with 4.37.1 changed none of them. By
hand, Lake 4.37.1 also built `app/App.lean` with its first four imports, then with each other import
alone, each from a clean `.lake`. The first four and the toolchain import built. `app-5`, `app-6`,
`app-7`, `app-8`, `app-9`, `app-10` and `app-11` failed for the labelled reason. `app-12` built, as
said above. CI does not repeat that run.