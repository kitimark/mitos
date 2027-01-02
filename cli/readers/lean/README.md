# The reader for Lean

It reads the compiled files and the index of Lean, so the project has to be built. It is built once with the Lean of the project, since another one cannot read its files.
`rel` says how one declaration uses another one: `states` in its type, `computes` in its value, `proves` in its proof, `names` if only the source has it, and `runs` if the compiled program runs it.

**Lean can use some names without a trace,** such as an instance or a `simp` theorem. An answer about who uses one of them says
`missing: none, unless Lean takes it by itself`, and the JSON has it under `not_followed`. So does a `no` to such a name, and a rule with it under `never` has the line of the reader. These ways are followed:

- An `example`, a `#guard` and other commands that Lean checks and forgets, a file that is not built, and a file that Git ignores.
- `simp` and `norm_cast` by `rfl`, also with a simp set or a `simproc` of the project, `exact?` and others that try each theorem, `#lint` and `#grind_lint`.
- An option of the project, a deriving handler, and an elaborator that looks up a name or reads an extension.
- The syntax of the project that a declaration is written with, if it has a sign that Lean itself lacks. What a macro, a notation or an elaborator writes, and the default of an argument such as `(h : a = b := by simp)`.
- A coercion, also a local one, a `unif_hint`, and an instance that `deriving` or `inferInstanceAs` copies.

**Not seen, and only that line says so:**

- A changed option in a lakefile.
- A name that a tactic makes from a text while it runs, and a command that goes through all declarations by itself, such as a `run_cmd`
  with `getEnv`.
- An instance that only a macro of the project copies.
- What a function runs that somebody hands over to it. For `def app (f : Nat → Nat) := f 1` and `def user := app target`, the links say that `user` names `app` and `target`, and a question that
  starts at `app` does not get `target`. Only if the project has functions in C that Lean calls, the compiled code is read too, and then it does.
- What code in C outside of the project calls, and who starts a function that is no `main`: what `initialize` runs is shown for `main`.
- A `macro_rules` for a syntax. It is not listed as a user of that syntax.
- A coercion in a type that is written for a term by a macro. In the source, as in `(x : t)`, it is seen.
