---
name: mitos-ask
description: "Shows code by name, and lists every place that uses a Lean declaration, a Go, TypeScript or C function or a gRPC or HTTP operation. Use to read a function, before you change, rename or remove one, and for 'who calls X', 'what rests on this lemma', 'what does this handler reach'. Use mitos-checks for which tests to run."
---

# Read code by its name, and see who uses it

| You have | Type |
|---|---|
| a name, to read it | `mitos show Name Other.name` all in one call |
| only a file | `mitos outline a.go` |
| a word or a message | `rg -n word \| mitos at`: whose it is. Then `ask --back` |
| "how does it work" | first its README and the files, not `outline` or `show` |
| a name to change | `mitos uses Name`, with `--signature` if its type changes |
| a start | `mitos ask Name`, `--back` for what rests on it, `--to B` for "does it reach B" |
| a change you made | `mitos impact`: what has to run again |
| a request | `mitos ask "GET /api/5" --back` |

Skip the outline if you know the name. Its end is enough. `a.go:120` is a name too. `--in folder` keeps to one.

In `uses` and `ask` read `missing`:

- `none`: no name is missing, so do not search again. `unless …`: check that.
- `none that TypeScript resolves`: each resolved use is here. A `?` place can hide more.
- `can be`: read the first `?` place, and the lines under `Found as text`.

Names under `written` are sure. Check a line under `fits`. `wide` is mostly wrong.
`same path` is the likely caller and handler. `not known` is no "no".
`=>` comes after an operation. `DEAD END`: nothing here serves it.

Build a Lean project before `uses` and `ask`. `show`, `outline` and `at` need no build.
