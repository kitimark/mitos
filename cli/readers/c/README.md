# The reader for C and C++

Clang compiles each file to its own text form (`-O0 -g -S -emit-llvm`), and this program says that text in the steps of `cli/Ir/Basic.lean`. Clang does the work of
macros, overloads, templates, conversions and layouts. Mitos builds the reader with Go, and a project needs Clang: 18 and 20 give the same answers for all cases.

| File | What is in it |
|---|---|
| `project.go` | Which files, with which flags: `compile_commands.json` (also in a folder of a build), CMake, `make -n`, or each file alone with `compile_flags.txt` |
| `llvm.go`, `debug.go` | The text of LLVM, and what the debug information says of types, names and lines |
| `steps.go` | The steps of a function |
| `views.go` | Which struct can be read as which other one |
| `cxx.go` | Virtual calls, exceptions and casts of C++ |
| `names.go`, `words.go` | Declarations and who names them. Macros and constants of an enum are found in the text, since the compiled code has none |
| `asked.go` | What an answer rests on |

## The rules

- **Memory goes by the type.** What is in field 8 of one `struct ops` is in field 8 of each. A variable whose name is in the code has its own places. So no pointer has to be followed.
- **A cast joins two types** at the same places. `void *` says no type, and most code behind one takes the right type. So two structs are joined there only if one is
  the start of the other, if both start in the same way with a function in it, or if the program makes no object of the type that is read.
- **A virtual call** asks the class that Clang names at the call (`llvm.type.test`), and goes to the tables that Clang says fit this class (`!type`), if something builds an object with that table.
- **A number with 64 bits can hold an address.** One that becomes a pointer again can be anything too, except in a pointer to a method.
- **A function or variable that each file has** (`inline`, templates) belongs to the first file that has it.
- **`extern "C"` in C++** is there for other languages, so anybody can call it, also in a program with a `main`.
- **A file that does not compile is a gap** with the error, and a symbol that it may have is open.

## Names

The folder, the namespaces, the class and the name, with a dot between them: `src/kernel.lean.type_checker.infer`. In the root there is no folder. Arguments of templates, and namespaces
without a name, are left out, so all instances of a template are one. Two functions with one name, such as overloads, have their place: `f@src/a.cpp:12`. A lambda is `start.func@12`.
A macro is `src.LIMIT`, and a constant is `Color.RED`.

## What it does not see

- **A pun against the rules of C.** `void *` with a struct whose type differs, where the program has objects of both types and they do not start alike.
- **Two objects of one type.** A table that only another function calls counts for all users of its type. So an answer can have a name too many (`c/two-shared`).
- **A branch that the preprocessor takes out.** One set of flags is one program.
- `uses` of a field of a union: Clang writes no name for it.

## Trials

`eval/coverage/cases/c` and `cpp` have a small program for each form. `eval/ir/c` compares with real programs: `trace.c` writes down each call that happens, and `compare.py` looks for it in the links.

| Program | Files | Calls that happened | Right | Open | Wrong | Read | Solve |
|---|---|---|---|---|---|---|---|
