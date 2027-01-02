# Checks of the readers against something else

`mitos-coverage` asks about small programs, each with one form of code ([`eval/coverage`](../coverage/README.md)). What is here compares with another source of truth: programs by
chance, real programs that run, the compiler, or another analysis. Nothing here runs in CI.

Most of them need the program of the solver and a reader:

```bash
lake --dir cli build mitos-ir                                  # cli/.lake/build/bin/mitos-ir
(cd cli/readers/go && go build -o /tmp/reader-go .)
```

| File | What it finds | How to run it |
|---|---|---|
| [`chance.py`](chance.py) | A lost link in Go programs of random statements, which share variables. What runs decides | `python3 eval/ir/chance.py <mitos-ir> <reader> [first seed] [programs] [packages in each]` |
| [`vta/`](vta) | A link that the VTA analysis of Go has and mitos does not. It is a question and no fault: [`missing.md`](missing.md) has the answers | Below |
| [`libs_test.go.txt`](libs_test.go.txt) | A method that a library asks for, and that the reader for Go does not list | Copy it to `cli/readers/go/zlibs_test.go`, then `D=<module> go test -count=1 -v -run TestLibs .` there. Delete the copy |
| [`c/trace.c`, `c/compare.py`](c) | A call that happened in a real C or C++ program and that no link has | The heads of the two files. [The reader for C](../../cli/readers/c/README.md#trials) has the results |
| [`c/links/run.sh`](c/links/run.sh) | A wrong way between two languages in one program: Go and C, Lean and C | `bash eval/ir/c/links/run.sh <mitos-ir> <reader for C> <reader for Go> <new folder>` |
| [`c/why.py`](c/why.py) | No fault. It says where a value that nobody knows comes from | The head of the file |
| [`lean/deleted.py`, `lean/chain.py`](lean) | A use that `mitos` does not list: it deletes a declaration, and Lean says what breaks | [`lean/README.md`](lean/README.md) |

VTA, for a module in Go:

```bash
mkdir /tmp/vta && cp cli/readers/go/go.{mod,sum} eval/ir/vta/main.go /tmp/vta && (cd /tmp/vta && go build -o vta .)
cd <module>
/tmp/vta/vta . ./... > /tmp/vta.txt
API=1 <mitos-ir> reach <reader> . --links x > /tmp/links.txt
python3 <this repository>/eval/ir/vta/compare.py /tmp/links.txt /tmp/vta.txt
```

[`expectations.md`](expectations.md) says which checks of the suites expect something else than before the new core, and why. [`dogfood.md`](dogfood.md) has twelve tasks done with `rg` and with `mitos`.
