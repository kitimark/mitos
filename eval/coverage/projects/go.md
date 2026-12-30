# go (Go itself, tag go1.27.5, commit `f5502b774`, 4 cores, 16 GB)

The compiler, the linker, the `go` command and the standard library: two modules, `src/go.mod` (`std`) and `src/cmd/go.mod` (`cmd`).

## What it needs

```bash
GOROOT=/tmp/mitos-goroot lake --dir cli exe mitos-coverage project go
```

`GOROOT` has to be set for the whole run, because the questions run after `prepare` and take it from there. It needs Go 1.27.5 on PATH.
`prepare` makes a repository that the reader can read. Each step is there for a reason that was seen:

| Step | Without it |
|---|---|
| No `test/` | Nothing breaks. No module has these files, and no question is about them |
| A `GOROOT` whose `src` is a link to this checkout | `ambiguous import: found package cmd/api in multiple directories`: 232 packages do not load |
| Not `GOROOT=<this checkout>` | Nothing breaks if the six files below are there and `bin`, `pkg/tool` and `pkg/include` lead to those of a built Go. It is the shorter way |
| Six files that `make.bash` writes, such as `zbootstrap.go` | 68 packages do not compile |
| No other module and no `.js` | 14 small modules want packages from the network. One `.js` that does not parse opens each answer |

## Where the truth is from

- `--direct`: the relocations in the object files of `go build -gcflags=all=-l`. The compiler writes one for each call and for each function that is
  named as a value. What it drops, such as a branch that a constant closes, is in none, so `has` is right and can lack something.
- `has` of the others: the counters of `go build -cover` while the compiler built 60 packages of the standard library, or the stacks of a CPU
  profile while it built `cmd/vet`.
- `lacks` of `main`: the function is not in the program that the linker wrote.
- Other `lacks`: read by hand. The comment above the question says why.
