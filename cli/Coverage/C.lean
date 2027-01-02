module

public import Cli.Case.Text

public section

/-!
# What each case in `c/` and `cpp/` gets

`main.c` or `main.cpp` has the start of the program and `target`, which prints. So a case writes only what it is about.
-/

namespace Coverage
open Cli.Case (File)

private def head : List String := ["#include <stdio.h>", "#include <stdlib.h>", "#include <string.h>"]

def cFiles : List File := [⟨"head.h", head ++ ["void target(void);", "void start(void);"]⟩,
  ⟨"main.c", ["#include \"head.h\"", "void target(void) { puts(\"HIT\"); fflush(stdout); }", "int main(void) { start(); return 0; }"]⟩, ⟨"mitos.toml", ["use = [\"grpc\"]"]⟩]
def cppFiles : List File := [⟨"head.h", ["#include <cstdio>", "void target();", "void start();"]⟩,
  ⟨"main.cpp", ["#include \"head.h\"", "void target() { std::puts(\"HIT\"); std::fflush(stdout); }", "int main() { start(); }"]⟩,
  ⟨"compile_flags.txt", ["-std=c++20"]⟩, ⟨"mitos.toml", ["use = [\"grpc\"]"]⟩]

/-- Compile all files and run the program. It stands outside of the folder of the case, so `mitos` never sees it. `CLANG` can name another Clang. -/
def built (args : String) : String × Array String :=
  ("bash", #["-c", s!"$\{CLANG:-clang}{args} -w -rdynamic -o ../built -lpthread -lm && ../built"])

/-- Only look for errors. -/
def checked (args : String) : String × Array String :=
  ("bash", #["-c", s!"$\{CLANG:-clang}{args} -w -fsyntax-only -ferror-limit=0 *.c*"])

end Coverage
