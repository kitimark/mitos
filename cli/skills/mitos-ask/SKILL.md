---
name: mitos-ask
description: "Lists every place that uses a Lean declaration, a function of Go or TypeScript or a gRPC operation, and says if one can be missing. Use before you change, rename or remove one, and for 'who calls X', 'what rests on this lemma', 'what does this handler reach'. Use mitos-checks for which tests to run."
---

# I change this. What else do I have to edit?

```bash
mitos uses Name --in some/folder   # all that use it directly there, with a line. Without --in: everywhere
mitos uses Name --signature        # also what needs the same signature
```

It also has uses that a tactic or an interface hides from a search. `COMPLETE`: no user is missing there. Do not
search again. In Go, one that uses it twice has one line, so read all of it. `OPEN`: it names the files that can have more. Read those.

```bash
mitos ask Name --back      # all that rests on it, through others too
mitos ask Server.Get       # what a function reaches, through each service
mitos ask A --to B         # whether A leads to B, with each step
mitos rules                # whether the project's own rules hold
```

The end of a name is enough. Add `--use lean` or `--use grpc` if `mitos.toml` has no `use` line.

- Build a Lean project first. A file that is not built, or that changed since, opens the answer.
- For Go and TypeScript, `COMPLETE` and `NO` are about calls. Say so if the code writes to a queue, a log or a database.
- For "does A reach B", ask with `--to`. Do not read a wide answer for it.
- `=>` is what comes after an operation. `DEAD END` is an operation that nothing serves here.
- For what `Further away` or `more` counts, ask about that step, or add `--all`.
