# Mitos on Lean itself

Lean v4.37.1 at `6be762c4`, 4 cores, 15 GB. One run of the questions before and after the repairs below: 381 s with `cli-0fed3184a2b1`, 207 s now.

- **Nothing is built.** The toolchain has the compiled files of its own sources. `prepare` keeps 684 of the sources, checks that each is the same text as in
  the toolchain, and writes the trace that Lake would have written, because the reader for Lean finds compiled files only by a trace.
- **It is a part**, because all of `Lean` was too slow when it was chosen: `Init` alone (678 files) did not finish in 25 minutes. Now the reader takes 48 s for
  `Init` and 45 s for the 1,301 files of `Lean`, with `mitos` itself behind it (over 110 s for the first question about `Init`).
- **Truth.** `run`: gdb stopped `lean -c T.c T.lean` at a function, and the names are those above it on the stack. A caller that only calls what it was
  handed, such as `CompilerM.run`, is left out. `compiler`: a script asked the environment for the used constants. For `lacks` also the
  compiled code (`.ir`, `extern` with `export`, initializers) does not get there.
- **The traps for a second tool.** `f.match_1` can be shared, so it is no use of `f`. A `where` function counts as the one around it. Two files can have a
  private function with one name.
- **What was missed:** 7 names, each through a C name (`@[extern "lean_whnf"]` and `@[export lean_whnf]`) or through `compileDeclsRef`, which an initializer
  sets. The relation `runs` follows both, and none is missed now. Five whole answers went from `COMPLETE` to `OPEN`: they now get to the callers that were
  missing, and those have ordinary holes.
- **The compiled code as a judge.** A script read the machine-near code (`.ir`) of all of `Lean`: 271,956 calls from one declaration to another, without
  specialised functions. 56,832 are a link of `mitos`, 215,124 follow through others, and 0 are lost. In a part such as this one 825 of 94,234 are lost: small functions
  that Lean copies in through a file that is not in the part. `prepare` links no `.ir.sig`, and without it `.ir` cannot be read. `mitos-coverage compiled lean` does the
  same for a project that Lake built.
