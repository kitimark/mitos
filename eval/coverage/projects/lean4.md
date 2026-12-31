# Mitos on Lean itself

Lean v4.37.1 at `6be762c4`, mitos `cli-0fed3184a2b1`, 4 cores, 15 GB. One run of the questions.

- **Nothing is built.** The toolchain has the compiled files of its own sources. `prepare` keeps 684 of the sources, checks that each is the same text as in
  the toolchain, and writes the trace that Lake would have written, because the reader for Lean finds compiled files only by a trace.
- **It is a part.** `Init` alone (678 files) did not finish in 25 minutes. The time goes into the rule about instances that Lean unfolds
  (`Project.sayUnfolded` in `cli/readers/lean/Unfolded.lean`), which follows the whole project once for each declaration.
- **Truth.** `run`: gdb stopped `lean -c T.c T.lean` at a function, and the names are those above it on the stack. A caller that only calls what it was
  handed, such as `CompilerM.run`, is left out. `compiler`: a script asked the environment for the used constants. For `lacks` also the
  compiled code (`.ir`, `extern` with `export`, initializers) does not get there.
- **The traps for a second tool.** `f.match_1` can be shared, so it is no use of `f`. A `where` function counts as the one around it. Two files can have a
  private function with one name.
- **What is missed:** each miss goes through a C name (`@[extern "lean_whnf"]` and `@[export lean_whnf]`) or through `compileDeclsRef`, which an initializer sets.
