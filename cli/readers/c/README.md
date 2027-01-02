# The reader for C and C++

Clang compiles each file to its own text form (`-O0 -g -S -emit-llvm`), and this program says that text in the steps of `cli/Ir/Basic.lean`. Clang does the work of
macros, overloads, templates, conversions and layouts. Mitos builds the reader with Go, and a project needs Clang: 18 and 20 give the same answers for all cases.

| File | What is in it |
|---|---|
| `project.go` | Which files, with which flags: `compile_commands.json` (also in a folder of a build), CMake, `make -n`, or each file alone with `compile_flags.txt` |
| `llvm.go`, `debug.go` | The text of LLVM, and what the debug information says of types, names and lines |
| `steps.go` | The steps of a function |
| `views.go` | Which struct can be read as which other one |
| `track.go` | To which objects a pointer leads, where that can be followed |
| `cxx.go` | Virtual calls, exceptions and casts of C++ |
| `names.go`, `words.go` | Declarations and who names them. What leaves no code, such as a macro, a constant, `sizeof` or a template that nobody uses, is found in the text, by `text.go`, which `mitos show` has too |
| `asked.go` | What an answer rests on |
| `search.go` | In which folders Clang looks for headers, and its own headers if it is here without them |
| `gofile.go` | The C in a Go file, in the comment before `import "C"` |

## The rules

- **Memory goes by the type.** What is in field 8 of one `struct ops` is in field 8 of each. A variable whose name is in the code has its own places. So no pointer has to be followed.
- **A pointer that can be followed back** to each place where it is made, through variables, plain calls and what functions give back, leads to these objects and not to all of its
  type. All other pointers go by the type. The places of an object are joined with those of its type, so the two ways see each other's writes.
- **A cast joins two types** at the same places. `void *` says no type, and most code behind one takes the right type. So two structs are joined there only if one is
  the start of the other, if both start in the same way with a function in it, or if the program makes no object of the type that is read.
- **A virtual call** asks the class that Clang names at the call (`llvm.type.test`), and goes to the tables that Clang says fit this class (`!type`), if something builds an object with that table.
- **A number with 64 bits can hold an address.** One that becomes a pointer again can be anything too, except in a pointer to a method.
- **A function or variable that each file has** (`inline`, templates) belongs to the first file that has it.
- **A word that the compiler does not explain** is a use of each thing in the project with that name that can stand there. So `uses` can have a place too many, and it does not
  miss one.
- **What a lambda names** is named by the function that it is written in.
- **`extern "C"` in C++** is there for other languages, so anybody can call it, also in a program with a `main`.
- **A file that does not compile is a gap** with the error. Its functions and what they call come from its text, so a question can still start there, and each of them is open.
- **A file that is compiled more than once** is read once if Clang makes the same text of it, as for a library that is built shared and static.

- **A header that comes later** can change what a file says. So each folder in which Clang can look for one of its headers is asked for its names. In 1,400 edits by chance no old
  answer stayed (`mitos-coverage stale c`).
- **A Clang without its own headers** (`stddef.h`), as with a copied program, gets those of another Clang or of GCC, if one is here. If not, the answer says which package to install.
- **A variable that only this project can set**, a local or a static one whose address goes nowhere else, is null if nobody sets it. So a call through it does not happen. Any other
  one can get something from outside, and stays open.
- **A variable that is only declared in a file** (`extern struct server s;`) has no type in Clang's notes there. The notes of another file say it. Without them each field would be joined with
  all places whose type nobody knows.
- **A pointer to a struct says with its type what is behind it**, so its value does not go along. If the struct is from the header of a library in C, its value does: another language can
  have made it, as Lean makes a `lean_object`.
- **An argument without a name** (`va_arg`) is one of those that the calls of this function have, and nothing else in memory.
- **C in a Go file** is read if the C reader runs. It starts for a file that ends in `.c`, `.cc`, `.cpp` or `.cxx`, so a project whose only C stands in such comments stays open.

## In a fresh clone

Nothing has to be set up. The first question builds the reader and reads the project, the next ones take seconds. On 4 processors, one run each:

| Project | First `ask` before | Now | What is not read before a build |
|---|---|---|---|
| libuv | 118 s | 19 s | nothing |
| redis | no answer: it failed after more than 5 minutes | 119 s | 100 of 261 files: `make` has not put the headers of jemalloc there |
| sqlite3 without `ext/wasm` | 34 s, and it did not know where `sqlite3_step` is | 40 s | 160 of 325 files: the build makes `parse.h` |

- `outline` and `show` read only text and answer in less than 2 s. `uses` takes 3 to 45 s.
- If a header is missing, the answer says so, and that the build of the project can make it. After one build the files are read. sqlite3 then takes 72 s for the first `ask`.
- **redis is too much after its build**: no `ask` in 5 minutes, also without its tests. `uses dictAdd` takes 10 s and finds 69 users. Its dictionaries hold `void *`, and one of them has the
  1,000 functions of the API for modules. So 65,000 places have the same 2,000 values. A solver that joins places which go in a circle would have them once.
- Who wants only a part, such as a library without its tests, gives a `compile_commands.json` with only these files.
- With `ext/wasm` the first `ask` in sqlite3 gave no answer in 9 minutes. That is its JavaScript, and not this reader.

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

## Memory by object: the trial

Two things were tried, and both are in. Neither needs the core: a pointer that the reader follows back to its objects (`track.go`), and for C the rule that each caller has its own way to
what it hands over, which Go and TypeScript had before (`Ir/Handed.lean`).

| Measured with | Before | After |
|---|---|---|
| Programs by chance in C that do not get there: a plain no | 7.8% of 993 | 28.0% of 1,291 |
| The same: a way too many | 83.5% | 57.3% |
| Programs by chance in C that get there: missed | 0 of 2,007 | 0 of 2,709 |
| sqlite3: links between functions | 19,872 | 19,872 |
| Lean's kernel and runtime: the same | 29,552 | 29,552 |
| libuv with its tests: the same | 37,418 | 36,788 |
| Programs by chance in C++ that do not get there: a plain no | 0 of 479 | 0 of 321 |
| Calls that really ran, in sqlite3, Lean, libuv and LLVM | 37,187 right | 37,187 right |
| sqlite3: time | 10 s | 9 s |

The programs are of other seeds before and after. On the same 400 the plain no went from 9% to 32%.

- **On real code it changes little.** libuv has 1.7% fewer links. In sqlite3 a pointer can be followed at 947 of 17,198 places, and no link goes. Of 12 questions about functions of
  sqlite3, each had the same number of names before and after.
- **44 links too many in Lean**, all to `segv_handler`, came up with it. The cause was an older guess: a class that no code seems to make can be any object behind a `void *`. Now a class
  whose constructor is here counts as made, and the links are gone.
- **In C++ the programs by chance gain nothing**, and two cases of 123 do. Each `std::function` goes through one function of the library, and that gets all of them. Only who knows which object called it could tell them apart.
- **What is left in C**: functions that a library calls back, arguments without a name (`...`), and pointers in fields and lists.

What each of the cases with a name too many would need:

| Case | What tells them apart |
|---|---|
| `c/swap-tables`, `c/two-shared`, `cpp/virtual-two-callers` | Who called: one function gets both objects |
| `cpp/function-type-other` | The object, or the types of `std::function`. Its parts go through one `void *` |
| `cpp/template-other` | A name for each instance of a template. Memory has nothing to do with it |
| `c/compared`, `c/unset-hook` | The order of what runs, and what an `if` says |

An early version of the reader followed all objects through `void *`, in the core. Then sqlite3 had 126 million facts, and now it has 0.3 million.
