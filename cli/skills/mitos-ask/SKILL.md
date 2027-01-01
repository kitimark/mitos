---
name: mitos-ask
description: "Shows a function by name, and lists every place that uses a Lean declaration, a Go or TypeScript function or a gRPC or HTTP operation. Use to read a function, before you change, rename or remove one, and for 'who calls X', 'what rests on this lemma', 'what does this handler reach'. Use mitos-checks for which tests to run."
---

# What is this, who uses it, and what does it reach?

```bash
mitos show Name a.go:120   # its code
mitos uses Name --in some/folder   # who uses it directly there. No --in: everywhere.
mitos uses Name --signature        # also what needs the same signature
mitos ask Name --back      # all that rests on it
mitos ask Server.Get       # what it reaches
mitos ask A --to B         # whether A leads to B
mitos ask "GET /api/5" --back  # who sends it
```

The end of a name is enough, a call takes several. For `uses` and `ask` read the lines after the first:

- `missing: none`: no name is missing, so do not search again. `none, unless …`: check it once.
- `none that TypeScript resolves`: each resolved use is here. A `?` place can hide more.
- `can be`: read the first `?` place.
- `same path`: the likely caller and handler, not certain.
- `written` names are in the code at that line. Check a line under `fits`. `wide` is mostly wrong.
- `not known` is no "no". `over HTTP` with `?`: see the server.

More:

- Build a Lean project first, but not for `show`.
- For "does A reach B" use `--to`.
- `=>` comes after an operation. `DEAD END`: nothing here serves it.
- `more`: ask about the next name, or use `--in`.
- `mitos rules` says whether the project's own rules hold. `Here too and not read` names the option that reads it.
