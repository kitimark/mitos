# The core language, and how every reader meets it

**Goal.** One small language in Lean carries what Mitos knows of a program. A reader for a language only translates into it. What a
library or a protocol does is a row in Lean. Values are followed in Lean, and a proved check looks at the result. So a repair of the
mapping is made once, for all languages, and a theorem covers it.

| Layer | Where | Who checks it |
|---|---|---|
| Reader: asks the compiler of the language, writes units | `cli/readers/<language>` | cases and real runs |
| Contract: units in bytes | `Ir/Basic.lean`, and the code made from its schema | `say_back` |
| Rows: libraries, gRPC, HTTP, links by a symbol | `Ir/Rows/`, `Ir/Symbol.lean` | a person, and one program that runs |
| Solver: which value gets where | `Ir/Solved.lean` | not trusted |
| Check: no value was lost | `closed` in `Ir/Only.lean` | theorems `only_found` and `really_found` |
| Bridge: links, holes and names for the commands | `Ir/Facts.lean` | its own theorem: a hole in the core is a hole in the answer |
| Commands | `Cli/` | the theorems that are there |

The bridge gives `Cli.Fact`, which is what `Cli/Found.lean` takes today. So the commands and their proofs stay.

## What a unit has

- `decls`: what has a name. `shown` is the name that a person types (the rules are in `readers/README.md`, Names), with its file, its lines and its kind.
- `refs`: one declaration names another one. It is no step of a run. Types, fields, proofs and lemmas are here, and for Lean almost everything.
- `fns`, `steps`, `impls`: what runs, and which value gets where.
- `symbols`, `needs`: names for the linker, for links between languages.
- `gaps`: what the reader could not say, with the reason and the place.
- `sets`: names that many gaps have on one side. A side of a gap is then `Name.ofSet`: no unit, the word ` set`, and the name of the set as its text. A set belongs to its unit.
- `asked`: what the reader asked the disk. The store rests on it.

## Rules for a reader

1. **It translates and nothing else.** It follows no value. It has no name of a library or a protocol, except what the language itself makes, such as `_Cfunc_` of cgo or `panic`.
2. **One rule for each construct.** A construct without a rule gives `any` and a gap with its name. It is never left out without a word.
3. **A wrong "no" is the worst result.** An open place with a reason is a correct one.
4. **The compiler does the work** of names, types, overloads and instances.
5. **It says its compiler version,** and takes the version of the language from the project. Facts of two versions never meet.
6. **It reads what it is asked for**, and holds no object of the compiler after it has written a unit.
7. **A fix is general.** The case that showed the problem is a test. Its name and its shape are not in the code.
8. **A function that is an object too is at each place as both.** In JavaScript a function has members, so its object stands beside it: also after `Object.assign`, and a `Proxy` has
   the function that it is around. Then the object itself says nothing at a call (`Rules.funcs`), and a reader that gives only the object makes a wrong "no".

A new step is added to the core only if no mix of the others can say it. The core has no old versions: a message of another form is refused.

## The exact rule

`Ir/Only.lean` says what the steps mean. All units that were read are the project, and everything that was not read is "outside": it can run only what gets there. Its one table,
`react`, says what follows if a value gets to a place. A result of a library is `obj (box c)`, what it got at this call, and not `any`. `solved` makes an answer, `closed` checks it,
and `only_found` says that nothing is missing in an answer that `closed` accepts. Texts are not in it.

`really_found` says the same where the reader knows more of the code outside: if that asks for no other method than the reader says, finds none with reflection where the reader says so,
and if nothing else stands behind a method of an interface than `L.stands` says.

A store through a place that is not known: the part of this name is open in each object of the project.
