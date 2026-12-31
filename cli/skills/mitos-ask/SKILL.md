---
name: mitos-ask
description: "Shows a function by its name, and lists every place that uses a Lean declaration, a function of Go or TypeScript or a gRPC operation. Use to read a function, before you change, rename or remove one, and for 'who calls X', 'what rests on this lemma', 'what does this handler reach'. Use mitos-checks for which tests to run."
---

# What is this, who uses it, and what does it reach?

```bash
mitos show Name a.go:120   # its code, by name or a line in it
mitos uses Name --in some/folder   # who uses it directly there. Without --in: everywhere
mitos uses Name --signature        # also what needs the same signature
mitos ask Name --back      # all that rests on it
mitos ask Server.Get       # what a function reaches, through each service
mitos ask A --to B         # whether A leads to B
```

The end of a name is enough, a call takes several. For `uses` and `ask` read lines 2 and 3:

- `missing: none`: no name is missing, so do not search again. `none, unless …`: check that sentence once.
- `missing: can be`: read the places after `?`, or do what `next:` says.
- `written` names are in the code at that line. For one under `fits`, read the line before you count it. One under `wide` is most often wrong.
- `not known` is no "no".

More:

- Build a Lean project first, but not for `show`.
- For "does A reach B" use `--to`, not a wide answer.
- `=>` is what comes after an operation. `DEAD END` is an operation that nothing serves here.
- For what `Further away` or `more` counts, ask about that step, or add `--all`.
- `mitos rules` says whether the project's own rules hold. Without a `use` line in `mitos.toml`, add `--use go`, `typescript` or `lean`.
