---
name: mitos-ask
description: "Shows a function by its name, and lists every place that uses a Lean declaration, a function of Go or TypeScript or a gRPC operation. Use to read a function, before you change, rename or remove one, and for 'who calls X', 'what rests on this lemma', 'what does this handler reach'. Use mitos-checks for which tests to run."
---

# What is this, who uses it, and what does it reach?

```bash
mitos show Name a.go:120   # its code, by name or a line in it
mitos uses Name --in some/folder   # who uses it directly there. No --in: everywhere. Several: any
mitos uses Name --signature        # also what needs the same signature
mitos ask Name --back      # all that rests on it
mitos ask Server.Get       # what a function reaches, through each service
mitos ask A --to B         # whether A leads to B
```

The end of a name is enough, a call takes several. For `uses` and `ask` read the lines after the first:

- `missing: none`: no name is missing, so do not search again. `none, unless …`: check that sentence once.
- `none that TypeScript resolves`: each resolved use is here. A `?` place can hide more.
- `can be`: read the first `?` place.
- `written` names are in the code at that line. Read a line under `fits` before you count it. `wide` is mostly wrong.
- `not known` is no "no". `ends at HTTP`: see the server.

More:

- Build a Lean project first, but not for `show`.
- For "does A reach B" use `--to`.
- `=>` comes after an operation. `DEAD END`: nothing here serves it.
- `Further away` or `more`: ask about that step, or add `--all`.
- `mitos rules` says whether the project's own rules hold. `Here too and not read` names the option that reads it.
