---
name: mitos-ask
description: "Follows what a Lean definition or theorem, a function or a gRPC operation uses, and what uses it, across packages and services. Use for 'who calls X', 'what rests on this lemma', 'what does this handler reach', and before you change or remove a declaration. Use mitos-checks for which tests to run."
---

# What does it reach, and what reaches it?

```bash
mitos ask Name --back --use lean        # what rests on a Lean declaration, also through tactics
mitos ask Service/Method --back --use grpc   # what calls an operation
mitos ask Server.Get --use grpc         # what a function reaches, through each service
mitos ask A --to B --use grpc           # whether A leads to B, with each step
mitos rules                             # whether the project's own rules hold
```

The end of a name is enough. Leave out `--use` if `mitos.toml` has a `use` line.

- Build a Lean project first. A file that is not built, or that changed since, opens the answer.
- It shows the definition and the line of each direct use, so do not open or search files for that.
- In Go and TypeScript, `COMPLETE` and `NO` are about calls. What goes through a queue, a log, a database or HTTP is not followed,
  and nothing marks such a place. If the code writes to one, say so, and look for what reads it.
- `OPEN` means that there can be more. Say so. What is `found as text` is not proved: read those lines.
- For "does A reach B", ask with `--to`. Do not read a wide answer for it.
- A line under another one is the next step. `=>` is what comes after an operation. `DEAD END` is an operation that nothing serves here.
- For what `Further away` or `more` counts, ask about that step, or add `--all`.
