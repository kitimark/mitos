# What `mitos` can follow, and what it cannot

One small program for each form of code. In each one the question is whether `start` leads to `target`. A program that gets there prints
`HIT`, so running it decides what is true, and not `mitos` or the person who wrote the case. This is about coverage only: a form counts
once, however common it is in real code.

```bash
lake --dir cli exe mitos-coverage run                    # all cases, against today.tsv. Ends with 1 if one got worse
lake --dir cli exe mitos-coverage run go/ iterator       # only the cases with one of these words in the name
lake --dir cli exe mitos-coverage run --mitos <program>  # another version of mitos
lake --dir cli exe mitos-coverage run --save <version>   # all cases, and write the results to today.tsv
lake --dir cli exe mitos-coverage list --gaps            # what mitos cannot do, without running anything
```

Without `--mitos` it is the first `mitos` on PATH. `lake exe` puts the one of this checkout there, if `lake --dir cli build mitos` has built it.

It needs Lean, `mitos`, Go, Node 22.18 or later, and Git. A tool that is missing is an error and never a result. Nothing is changed outside of a
temporary folder, except the readers that `mitos` builds under `~/.cache/mitos`. There is no sandbox, so read a case of somebody else before you run it.

Each case is asked twice: `mitos ask start --to target`, and `mitos ask target --back --all`.

| Result | The program gets there | `mitos` says |
|---|---|---|
| `reached` | yes | yes |
| `apart` | no | no |
| `open` | either | that it does not know |
| `too-wide` | no | yes. A name too many |
| `missed` | yes | no, or `COMPLETE` without it. **The worst one** |
| `error` | either | nothing that can be used |

A case is bad if it cannot be read, or if its program does not do what the case says. Then `mitos` is not asked, and the case has to be fixed.

[`Judge.lean`](../../cli/Coverage/Judge.lean) decides these words, and proves that `missed` is said exactly when the program gets there and `mitos` says
that it cannot, and that a loss in one direction is never hidden by a gain in the other.

## When `mitos` changes

The suite `Coverage` of `lake --dir cli test` runs all cases with the `mitos` of the checkout. It fails if a result differs from `today.tsv`, also if it is
better, so the diff of a change shows what it does to these results. If the change is meant, write them again:

```bash
lake --dir cli build mitos
lake --dir cli exe mitos-coverage run --save <version>
```

`today.tsv` has what `mitos` does today, and not what it should do.

## Add a case

Put a file in `cases/go/` or `cases/ts/`, and run with `--save`:

```text
== a.go
package main

func start() { target() }

func target() { println("HIT") }

func main() { start() }
== case
form: a plain call
true: yes
```

- `true: no` is for a program that does not get there, so that an answer that is too wide shows too. Give `target` another caller.
- `start: main` asks from another function. `issue: #1862` and `note: …` can be left out.
- `go.mod`, `tsconfig.json`, `package.json` and `mitos.toml` are added if the case has none.
- A row that is misspelled or there twice, and a file outside of the folder, are refused.

## Not covered

- Lean, gRPC, `mitos uses`, `mitos checks` and tests in Go.
- `true: no` is shown by one run. That is enough only because these programs have no input.
- Real projects. Those questions are in [`cli/projects/`](../../cli/projects).
- A pull request that changes only this folder does not run the suite, because CI runs it for a change of `cli/`. The run on `main` does.
