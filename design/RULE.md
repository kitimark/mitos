# The rule for sorting a bug (written before any bug was sorted)

Find the **fault point**: the first place where the program held enough to give the right answer (or to say "I do not know") and did not.
Then take the first class of this list that holds there. One label for each bug.

1. **KEPT**: a stored result (a pass, a cache entry, a folder) was used for a state that differs in something that the result depends on.
2. **IDENTITY**: two different things have the same value there, one thing has two values, or a joined string was taken apart again wrongly.
3. **SILENT**: the program had one definite piece of input in hand there (a token, a key, a node of a syntax tree, a file, a failed lookup), did
   not understand it, and went on with the value that also means "there is nothing" (`none`, `[]`, `nil`, `false`, a default).
4. **CLAIM**: the program accepts one thing in place of another, or vouches for something ("read", "proved", "covers"), from its form or name, or
   from nothing at all, and not from what was established.
5. **UNKNOWN RULE**: the program understood its input wrongly or did not look at a kind of thing at all, because a rule of the outside world
   (Go, Lean, TypeScript, Lake, a shell) is missing or wrong. Nothing in its hand at that place showed that something was left over.
6. **PLAIN**: anything else: a slip in logic, a wrong choice of what to show, a job that nobody set up.

Then three questions for each bug, each with one of the given answers.
- `proof`: would proving a statement about the function that runs have found it? `core` = a theorem about `cli/Mitos/`. `law` = a statement about the
  faulty function alone that needs no model of the outside world, such as "each item of the input is in the output" or "printing is injective".
  `world` = only with a model of Go, Lean, Lake, Git or a shell. `no`.
- `type`: would a type have made the wrong code not compile, without knowing of this bug? `yes`, `no`, or `invites` (the type has a place for it, but
  the author can still fill it wrongly).
- `premise`: does the bug make `Part.True` (or another hypothesis of a theorem of `cli/Mitos/`) false, or is a proved function itself wrong? `premise`,
  `proved` or `outside` (no theorem is about this part of the program).
