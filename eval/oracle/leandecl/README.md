# eval/oracle/leandecl: uses of Lean declarations, labelled by hand

These are the expected answers for stage 4C of the [Lean source
pilot](../../../plan/phase-4.md#lean-source-pilot) (#1392), written before any code collects Lean
references or used constants. A label says where a name is, what it means there, which declaration then
depends on what, and which evidence is missing.

```sh
cd eval/oracle && trace/fetch-pins.sh "$PWD/leandecl/testdata/mitos" && go test ./leandecl
```

The fetch needs the network once. With `lean` on `PATH`, `LEAN_COMPARE=1 go test ./leandecl` also
builds the `cases` fixture and compares its labels with what Lean records. `eval/oracle/test.sh` runs
all of it with the planted mutants, and in CI it fails without `lean`.

**Authorship.** Whoever writes the collector or the query does not edit this folder, and nothing under
`Plugins/`, `Models/`, `core/` or `run/` may import or copy its code. A tool that disagrees with a
label opens an issue. A label changes only with the source line, or the recorded Lean data, that shows
it was wrong. The labels are diagnostic: they admit no relation and close no coverage gap. The totals
of the [study](../../../reports/lean-source-study.md) are not labels, and no label was made from them.

## The two fixtures

- `testdata/cases`: a small project that Mitos owns, with one hard case per file. Its inventory is
  complete. `repos/demo@mutant` holds the one file that another build replaces, and `old/` holds
  earlier bytes that only `records.tsv` uses.
- `testdata/mitos`: real files of Mitos at `d2a89df9`, and the Batteries file that declares the lemma.
  `pins.tsv` gives each commit and Git blob. The files are fetched into `repos/`, which Git ignores.

The `mitos` labels follow three constants: `Mitos.Impl.resolve`, with its stub and its mutant,
`List.mapM_eq_ok_iff_forall₂` and `Mitos.CompleteWrt`.

## The files

Every table is tab-separated, starts with a `#` header, and uses `-` for an empty field. A token is
`byte:text`, with a zero-based UTF-8 byte offset in the original file.

| File | One row is |
|---|---|
| `files.tsv` | One file: its role and its module name. |
| `names.tsv` | One name that was looked for. **Every** dotted name in the files that ends with one of them is in `uses.tsv`, in code or in text. |
| `declarations.tsv` | One declaration: its name token, full name and kind. A private one has Lean's `_private` name, because two modules can hold private declarations with one source name. An instance, a field default and a declaration that a command adds have no token of their own. The mutant of `resolve` has no file, because a script makes it. |
| `uses.tsv` | One spelled name: its class, the declaration it means, the declaration around it, and the part. |
| `dependencies.tsv` | One constant in the type or value of a declaration, after elaboration. The value of a structure or an inductive type is its fields or constructors. |
| `helpers.tsv` | One constant that Lean generates in a module for another declaration, such as `resolve.eq_1`. Its name can change with Lean. |
| `environments.tsv` | One build: its toolchain, the builds it sees, and whether `members.tsv` lists all its files. |
| `members.tsv` | One file of a build, and whether it builds. |
| `records.tsv` | One piece of compiler metadata offered for a file: where it was built and from which bytes, whether the artifact is intact, whether it holds bodies, and the verdict. |
| `unexamined.tsv` | One file with no usable metadata in a set, and why. |
| `outcomes.tsv` | One question, asked of one set of metadata in one build. |
| `substitutions.tsv` | One `@[csimp]` or `@[implemented_by]` that replaces a labelled constant. |
| `compiled.tsv` | One definition and the function that its compiled code calls for a constant. |
| `links.tsv` | One name of `core/comparator.json` about `resolve`, with its stub and its implementation. |

| Class of a use | Meaning |
|---|---|
| `binder` | The name that a declaration introduces. |
| `reference` | Elaborated code that means the constant. |
| `quoted` | A name literal. It holds a name, so its declaration depends on nothing. |
| `other` | The same spelling with another meaning, such as a bound variable or a local notation. |
| `module` | A module in an `import`. `Mitos.Impl.Resolve` is not `Mitos.Impl.resolve`. |
| `comment`, `doc`, `config` | Text outside the code. |
| `string:obligation` | A template of Lean source that a tool will elaborate. The constant is what the generated text will mean. |
| `string:program` | A name in a program that a tool writes and runs. |
| `string:diagnostic`, `string:notation`, `string:module-list`, `string:plain` | A message, a notation token, a list of modules, any other string. |

The part is `type`, `definition` (the body of anything but a theorem) or `proof`, and `command`,
`variable` or `example` where no labelled declaration holds the use.

| `how` in `dependencies.tsv` | Meaning |
|---|---|
| `spelled` | The listed uses put the constant there. |
| `implicit` | No use in that part spells it. A tactic, a unification or a `variable` put it there. |
| `helper` | A generated constant holds it, and its name starts with the declaration's name. The part is where the source text stands that Lean made it from. |
| `shared` | Only a generated constant of another declaration holds it, because Lean reuses equal proofs. |
| `unkept` | The uses are elaborated, and the finished term does not hold the constant. |

A record is `bound` when it was built in the same environment, by the same toolchain, from the same
bytes of the file and of everything it imports, and its artifact is intact. Otherwise the verdict lists
`other-environment`, `other-toolchain`, `source-changed` or `import-changed`, and `artifact-changed`.
`source-changed` covers its imports, so the two never stand together. `no-source` marks metadata of a
file that is gone. `unexamined.tsv` adds
`no-metadata`, `does-not-build` and `no-environment`. No digest format is labelled here.

**`none-found` never means that no use exists**, even with `all` in `examined`. `examined` is `all`
only when the inventory is complete and every member has a bound record. `no-bodies` says that a bound
artifact is of the exported level, which can leave out bodies. `Sealed.lean` is the only labelled one,
and its bodies are left out. An exposed module would keep its definitions and still
lose its proofs. The sets are `full`, `study` (the
modules that the study loaded), `stale` and `omitted`. `full` is the ideal: it offers a record for
every member.

A support is a use, or a declaration and a part. With `:helper`, as in `first/value:helper`, generated
constants hold the constant and the declaration itself does not. A generated constant of `helpers.tsv`
is a support under its own name.

`compiled.tsv` says what the compiler puts in place of a constant. It does not say that the code runs,
and `@[implemented_by]` has no proof. Every definition that holds a constant
and that a substitution reaches has a row. Rows with `-` are contrasts. A definition with no row says
nothing about compiled code. `slow` has none, because `@[implemented_by]` leaves its body uncompiled.

## The cases

| Item | Case |
|---|---|
| Stub, implementation, module | `mitos`: `stub-1`, `impl-1`, `basic-1`. The two constants have one name and never share a build. `cases`: `Challenge/Pick.lean` |
| Type, definition and proof uses | `mitos`: `build-evidence` has a type use and a proof use, and `build` a definition use |
| A proof that depends without spelling | Every `implicit` row, such as `sound` |
| Indexed resolver | `mitos`: `indexed`. `build` runs `resolveIndexed`, and `score`, which does not import the equality, runs `resolve` |
| Substitution order | `cases`: `early` stands before the attribute and `late` after it. `far` gets it through an import, and `near` does not import it |
| Batteries lemma | `mitos`: `tables-1` to `tables-3`, `corpus-1`, `corpus-2` and `cheats-1` |
| Generated obligations | `mitos`: `accept-1`, `search-1`. `cases`: `text-17` |
| Generated program, diagnostic | `mitos`: `runmain-1`, `accept-6` |
| Fixture text and fakes | `mitos`: the three `eval/cheats` files, where a notation, a quoted name and a local declaration look like `CompleteWrt` |
| Another build of one source name | `mitos`: `refute-2` means the mutant that `ai_ignored` makes. `cases`: `refute-4` |
| A name asked in the wrong build | `cases`: `stub-in-demo`. `mitos`: `stub-in-core`. The implementation's uses are not answers |
| Same last name, another constant | `mitos`: `execution-1` and `execution-2` are `IO.Promise.resolve`. `cases`: `names-17` and `attack-4` |
| Constructors, `partial`, `opaque`, reused proofs | `cases`: `Made.lean` |
| Private declarations with one name | `cases`: `TwinA.lean` and `TwinB.lean` |
| Name forms | `cases`: `Alias.lean` with `export`, and `Names.lean` with `renaming`, `_root_`, `«pick»`, `@pick`, projections and shadowing |
| Bytes, characters and UTF-16 | `cases`: `letter` in `Names.lean`, and `Crlf.lean` |
| Stale metadata | `cases`: the `stale` set. In `ViaVia.lean` only an import of an import changed, `SameBytes.lean` keeps its length, `Spec.lean` has the same bytes in another build, and `Gone.lean` has no source |
| Missing bodies | `cases`: `Sealed.lean` at the exported level |
| Unexamined modules | `cases`: `Broken.lean`, `Lonely.lean`, `tests/Attack.lean`. `mitos`: the `study` set |

## What the test checks

1. Each pinned file has the pinned blob, and `files.tsv` lists every file.
2. The labelled names of a file are all of its names, at their bytes. A missing label fails.
3. Each class agrees with a lexer that knows comments, strings and interpolation. The role of a string
   is a reading. Each use is in the labelled command and part, and each declaration has its namespace
   and keyword.
4. No build holds two declarations with one full name, and each use shares a build with its constant. A
   file that no build holds or that fails to build has no build to share.
5. Each reference in a declaration has one dependency row, except in a file that fails to build.
6. Verdicts, unexamined files, outcomes, substitutions and compiled calls are derived again from the
   other tables and the bytes. The links are those of `core/comparator.json`.

The check cannot tell what a name means beyond its spelling, and it reads `implicit`, `helper`,
`shared` and `unkept` rows as given. In `cases` the comparison below covers both, except the use in
`Broken.lean`. The part of a
`helper` row stays a reading. For `shared` and `unkept` it only shows that the declaration does not
hold the constant.
In `mitos` these rows, and which declarations are private, rest on
the reading and on the hand run below. The labels and the check have one
author, so the check finds slips and not a shared misreading. Another agent, which wrote no label, read
them against the sources. Its report led to the cases for `stub-in-demo`, `Made.lean`, the twins,
`ViaVia.lean`, `Gone.lean` and `execution-1`, and to the `:helper` mark.

## The comparison

`TestLean` builds the three environments of `cases`, with `Lonely.lean` and `Attack.lean` beside them.
The `.ilean` files must agree with every span, `facts.lean` must find the labelled constants in each
type and value and no others, and the C output must call the labelled function. Lean records two forms
that the labels do not follow: it gives `@pick` a second range, and it does not look up a name with one
backtick.

By hand, the same comparison ran once on the pinned Mitos with Lean 4.37.1. CI does not repeat it,
because it builds the whole repository. It compared the spans of every file that a
build holds, with `Execution.lean` compiled alone, and the constants of
the builds `challenge`, `core`, `run`, `gate`, `score`, `acme` and `ai_ignored`. `score` shares six
files with `run`, and all but `Tables.lean` were compared only in `run`. In those builds no other
module held a watched constant. The C output of `Graph.lean`, `Readers.lean` and the two `score` files
called the labelled resolver.

The labels were written first. The comparisons corrected these:

- `readers-2` and `readers-3` are in `queryChecks`. The first label named the definition before it.
- The proof of `rewritten` does not hold `pick`, and the value of `uses-variable` does.
- `go` holds `pick` only in generated constants. Every other `helper` row and all of `helpers.tsv` were
  missing too.

## What is not labelled

- Uses of any other declaration.
- Eight Lean files that hold `Mitos.Impl.resolve` or its module only in text or in test data:
  `CaseModule`, `Challenge`, `CrossCheck`, `Lint` and `Output` in `eval/mutants/Mutants/`,
  `eval/mutants/MutantsTest.lean`, and `Imports` and `LintAllowlist` in `gate-test/`.
- Files that use the word `resolve` only for something else, such as `gate/MitosGate/ContentId.lean`.
- About 100 cheat fixtures and 80 mutant cases. Three cheats and one mutant stand for them, so a use in
  another one is an answer without a label.
- Compiled calls that arrive by inlining. A caller of an `@[inline]` definition from before the swap
  still calls the replaced function, although it imports the swap. So does a
  `module` file that gets the swap only through a non-public import of another `module`.
- `attribute [csimp] name` on a line of its own, and two records for one file.
- Notation, macro and coercion uses that never spell the name, other than `aim`.
- Metadata built in another folder from the same bytes, for the same environment. Its verdict is left
  open.
- Record digests, `.ilean` formats and the JSON of an answer. Those belong to the design of #1392.
