---
name: mitos-ask
description: "Shows code by name, and lists every place that uses a Lean declaration, a Go, TypeScript or C function or a gRPC or HTTP operation. Use to read a function, before you change, rename or remove one, and for 'who calls X', 'what rests on this lemma', 'what does this handler reach'. Use mitos-checks for which tests to run."
---

# Read code by its name, and see who uses it

| You have | Type |
|---|---|
| a name, to read it | `mitos show Name Other.name` all in one call |
| only a file | `mitos outline a.go` |
| lines of `rg` | `rg -n word \| mitos at` |
| a name to change | `mitos uses Name`, with `--signature` if its type changes |
| a start | `mitos ask Name`, `--back` for what rests on it, `--to B` for "does it reach B" |
| a change you made | `mitos impact`: what has to run again |
| a request | `mitos ask "GET /api/5" --back` |

If you know the name, skip the outline and the range of lines. Other words are for `rg`.
The end of a name is enough. `a.go:120` is a name too. `--in folder` keeps to a folder.

For `uses` and `ask` read the line `missing`:

- `none`: no name is missing, so do not search again. `unless …`: check that once.
- `none that TypeScript resolves`: each resolved use is here. A `?` place can hide more.
- `can be`: read the first `?` place, and the lines under `Found as text`.

Names under `written` are in the code at that line. Check a line under `fits`. `wide` is mostly wrong.
`only if a library runs what it was given`: a list apart. Nobody read whether it does.
`It is a value in …`: who calls it there does not write its name. `--signature` has them.
`same path` is the likely caller and handler. `not known` is no "no".
`=>` comes after an operation. `DEAD END`: nothing here serves it.

Build a Lean project before `uses` and `ask`. `show`, `outline` and `at` need no build.
