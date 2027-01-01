# The reader for Lean on real code

## All of Lean's own source

2,484 files of Lean 4.37.1 (`Init`, `Std`, `Lean`), on 4 cores and 16 GB, 1 Jan 2027. One run each, and other tests ran beside it.

| Question | Time | Most memory |
|---|---|---|
| `ask Lean.Meta.whnfImp --back`, the first time | 550 s | 9.3 GB |
| the same again, with what is kept | 314 s | 8.2 GB |
| `uses Lean.Meta.whnfImp`, after that | 66 s | 4.8 GB |

The second `ask` is slow, and nobody has looked at why yet.

## Deleted declarations

`deleted.py` deletes one declaration, lets Lean read its file again, and compares what breaks with `mitos ask --back`. It looks at the same file only, so a use in another
file is not tested: that is `chain.py`.

| Project | Deleted | What was wrong |
|---|---|---|
| Batteries | 1,650 | `#print prefix` and `#lint-` look through all declarations, and no answer said so |
| `cli/` of this repository | 600 | nothing in the links. A place such as `a.lean:33` could mean a declaration of another file with the same name |

Both are fixed. About two of three answers that were compared in Batteries were open, mostly for a simp theorem that holds by `rfl`, and an open answer is not tested by this.

## Over three files

`chain.py` deletes a declaration of a file, then all that breaks, and does the same in a file that imports it and in one that imports that. What had to go depends on the
first one. It asks `uses` too: where Lean says that it does not know the name, somebody uses it.

| Project | Chains | Right, and in another file | Open | Did not settle |
|---|---|---|---|---|
| Batteries | 617 | 99 | 334 | 86 |
| `cli/` of this repository | 121 | 41 | 50 | 19 |

These are the runs after the tool could delete commands too; the others are chains in which nothing breaks, or that lack an answer. `uses` lacked nothing. `ask --back` did, and each is fixed:

- `@[mine]` runs what `initialize registerBuiltinAttribute` registers, and no answer said so.
- `run_meta f` was no doubt if `f` looks through all declarations.
- A theorem about `f.go` was in `uses f` and not in the answer about what reaches `f`. Now a line says it.
- A place on an instance without a name was not known.
- `ask a.lean:3 --back` gave only the direct users, since the merge with the rule that a type is no function.
