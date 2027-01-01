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
| `names.go`, `words.go` | Declarations and who names them. What leaves no code, such as a macro, a constant, `sizeof` or a template that nobody uses, is found in the text, by `text.go`, which `mitos show` has too |
| `asked.go` | What an answer rests on |

## The rules

- **Memory goes by the type.** What is in field 8 of one `struct ops` is in field 8 of each. A variable whose name is in the code has its own places. So no pointer has to be followed.
- **A cast joins two types** at the same places. `void *` says no type, and most code behind one takes the right type. So two structs are joined there only if one is
  the start of the other, if both start in the same way with a function in it, or if the program makes no object of the type that is read.
- **A virtual call** asks the class that Clang names at the call (`llvm.type.test`), and goes to the tables that Clang says fit this class (`!type`), if something builds an object with that table.
- **A number with 64 bits can hold an address.** One that becomes a pointer again can be anything too, except in a pointer to a method.
- **A function or variable that each file has** (`inline`, templates) belongs to the first file that has it.
- **A word that the compiler does not explain** is a use of each thing in the project with that name that can stand there. So `uses` can have a place too many, and it does not
  miss one.
- **What a lambda names** is named by the function that it is written in.
- **`extern "C"` in C++** is there for other languages, so anybody can call it, also in a program with a `main`.
- **A file that does not compile is a gap** with the error, and a symbol that it may have is open.

## Names

The folder, the namespaces, the class and the name, with a dot between them: `src/kernel.lean.type_checker.infer`. In the root there is no folder. Arguments of templates, and namespaces
without a name, are left out, so all instances of a template are one. Two functions with one name, such as overloads, have their place: `f@src/a.cpp:12`. A lambda is `start.func@12`.
A macro is `src.LIMIT`, and a constant is `Color.RED`.

## What it does not see

- **A pun against the rules of C.** `void *` with a struct whose type differs, where the program has objects of both types and they do not start alike.
- **Two objects of one type.** A table that only another function calls counts for all users of its type. So an answer can have a name too many (`c/two-shared`).
- **In `mitos show`**, which reads only the text: a function that a macro makes, a type inside of a function, and a function that gives back a pointer to a function. One with two
  heads, in `#if` and `#else`, is shown as two. Of 6,323 functions that Clang sees in sqlite3 and Lean's C++ it finds all but 57.
- **What a function of the C library does**, if `cli/Ir/Rows/C.lean` has no row for it. Then the answer is open.
- **Code that Clang leaves out**: an inline method, a template or a `static` function that nobody uses, and what an `#if` takes out. Its text is read. A plain call of a name that
  only one function has is a link, and each other word is a gap that says which functions it can mean.

## Trials

`eval/coverage/cases/c` and `cpp` have a small program for each form. `eval/ir/c` compares with real programs: `trace.c` writes down each call that happens, and `compare.py` looks for it in the links.

| Program | Files | Calls that happened | Right | Open | Wrong | Facts | All of it |
|---|---|---|---|---|---|---|---|
| sqlite3 with its shell | 2 | 4,983 | 4,981 | 2 | 0 | 0.3 M | 10 s |
| Lean's kernel, library and runtime | 81 | 10,537 | 10,480 | 53 | 4 | 1.3 M | 34 s |
| libuv with its tests | 230 | 7,351 | 7,351 | 0 | 0 | 7 M | 15 s |
| LLVM's TableGen and Support | 175 | 14,375 | 14,375 | 0 | 0 | 16 M | under 160 s, 82 s of it to solve |

One run each, with 4 processors and Clang 18. The reader took at most 1.6 GB and the solver 0.9 GB, both for LLVM. Calls that came from code outside or went through it are not
counted, and for LLVM neither are 385 whose function had no name.

- The 4 wrong ones start in the C++ of Lean and end in compiled code of Lean. That code ends with jumps, so the trace names the function before as the caller.
- The open ones are in few functions: `callFinaliser` of sqlite3, which takes a method from a place that it computes, and in Lean's runtime `lean_apply_1` to `_4`, `curry`
  and the `lean_*_once_cold` functions, which call what compiled Lean code hands them.
- The trace sees only what ran. So it finds a way that is missing, and not one that is too many. The cases in `eval/coverage` look for those.

`eval/ir/c/links/run.sh` has programs of two languages: Go and C, and Lean and C, in both directions.

## If memory went by object

Four cases in `c` and four in `cpp` have a name too many. What each of them needs:

| Case | What tells them apart |
|---|---|
| `c/swap-tables`, `c/two-shared`, `cpp/virtual-two-callers` | The object, and also who called: one function gets both objects, so the object alone changes nothing |
| `cpp/function-type-other`, `cpp/function-never` | The object, or the types of `std::function`. Its parts go through one `void *` |
| `cpp/template-other` | A name for each instance of a template. Memory has nothing to do with it |
| `c/compared`, `c/unset-hook` | The order of what runs, and what an `if` says. No object helps |

So objects alone would mend two of the eight, and with the caller five. Programs made by chance (`mitos-coverage random c`) say more for it: where `start` does not get to
`target`, another function takes `target` through the same types, and the answer is too wide in 84% of them in C and in all of them in C++. There each pair has objects of its own.

A first version of the reader followed objects through `void *`: sqlite3 had 126 million facts, and now it has 0.3
million. That was before the solver of today, so it is an upper bound and no measurement of a good design.
