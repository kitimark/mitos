---
name: mitos-ask
description: "Lists every place that uses a Lean declaration, a function of Go or TypeScript or a gRPC operation, and says if one can be missing or wrong. Use before you change, rename or remove one, and for 'who calls X', 'what rests on this lemma', 'what does this handler reach'. Use mitos-checks for which tests to run."
---

# Who uses this, and what does it reach?

```bash
mitos uses Name --in some/folder   # all that use it directly there, with a line. Without --in: everywhere
mitos uses Name --signature        # also what needs the same signature
mitos ask Name --back      # all that rests on it, through others too
mitos ask Server.Get       # what a function reaches, through each service
mitos ask A --to B         # whether A leads to B, with each step
```

The end of a name is enough, a call takes several. Read the two lines after the first one:

- `missing: none`: no name is missing, so do not search again. `none, unless …`: check that sentence once.
- `missing: can be`: read the places after `?`, or do what `next:` says.
- `written` names are in the code at that line. For one under `fits`, read the line before you count it. One under `wide` is most often wrong.
- `not known` is no "no".

More:

- In Go, one that uses it twice has one line.
- Build a Lean project first.
- For "does A reach B", ask with `--to`, and read no wide answer.
- `=>` is what comes after an operation. `DEAD END` is an operation that nothing serves here.
- For what `Further away` or `more` counts, ask about that step, or add `--all`.
- `mitos rules` says whether the project's own rules hold. Without a `use` line in `mitos.toml`, add `--use go`, `typescript` or `lean`.
