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
| No `test/` | The reader never ends. `test/import6.go` has `import "/foo"`, and `folders` in `cli/readers/go/testonly.go` goes up from `/` for ever |
| A `GOROOT` whose `src` is a link to this checkout | `ambiguous import: found package cmd/api in multiple directories`: 232 packages do not load |
| Not `GOROOT=<this checkout>` | The reader takes each file for one of a library and drops all bodies. Then it says `NO` for a direct call, and nothing says why |
| Six files that `make.bash` writes, such as `zbootstrap.go` | 68 packages do not compile |
| No other module and no `.js` | 14 small modules want packages from the network. One `.js` that does not parse opens each answer |

## Where the truth is from

- `--direct`: the relocations in the object files of `go build -gcflags=all=-l`. The compiler writes one for each call and for each function that is
  named as a value. What it drops, such as a branch that a constant closes, is in none, so `has` is right and can lack something.
- `has` of the others: the counters of `go build -cover` while the compiler built 60 packages of the standard library, or the stacks of a CPU
  profile while it built `cmd/vet`.
- `lacks` of `main`: the function is not in the program that the linker wrote.
- Other `lacks`: read by hand. The comment above the question says why.
