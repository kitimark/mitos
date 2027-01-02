# The reader for TypeScript and JavaScript

It asks TypeScript's checker, and writes the units of [`cli/Ir/Basic.lean`](../../Ir/Basic.lean). It follows no value and knows no library.

| File | What it does |
|---|---|
| `start.ts` | takes the TypeScript of the project from 5.5 to 6, or its own (6.0.3) |
| `main.ts`, `pen.ts` | speaks the contract on two pipes, one unit after the other |
| `files.ts` | which files there are, the `tsconfig.json` of each, where an import leads, the script of a page, what the disk was asked |
| `behind.ts`, `shape.ts` | one word for all that is behind the imports of a file, and what other files can see of a file |
| `facts.ts` | what the text of a file says without types: its words, and which parts of objects it makes and writes. `having` needs only this |
| `project.ts` | the files that are asked for, with the checker, which starts again when it has grown by 400 MB |
| `steps.ts` | a step for each kind of syntax |
| `less.ts` | the same steps with fewer places |
| `names.ts`, `refs.ts` | the names that a person types, who names what, and what is missing |

## The parts of an object

`.a` by its name, `[0]` by its number, `[*]` each element, `[?]` an element whose number is not known, `{*}` all parts with a name, `{?}` one whose name is not known, `<await>` what
comes out of a promise. Who writes a part writes it to `{*}` or `[*]` too. A symbol is `.@@iterator`. A read is also a call of the method `get a`, and a write one of `set a`: a getter, a
setter or a row can answer it.

`far .x` is a part of the global object. `far thrown` is what `throw` gives to each `catch`.

A call of `client.get(x)`, where only a type describes `get` and its comment is `@generated from rpc shop.Orders.Get`, is also a call of `library doc @generated from rpc` with the client, the
text `shop.Orders.Get` and the arguments. Where such a client is given to a type without these comments, as in `new Repo(client)`, each of these members is a function that
makes the call, with a name such as `load.get`. An object that gives such a member, as a server does, calls `library doc given @generated from rpc` with nobody, the text and the function. A method of a generated class that has the comment calls `library doc own …` with nobody and the text.
A row can say what they do.

## What a unit rests on

`asked` has the file, its settings, the paths that an import tried, and the `package.json` of each package that it imports. `rests` has words about all files, such as `makes then`:
if no file makes such a part, `await` runs nothing of the project.

What is behind its imports counts too: the types and the names of each file that they lead to, each description of a package there, and what every file sees without an import. That is one
word, `rests on …`, which a file has only as long as all of that is the same ([`behind.ts`](behind.ts)). The inside of a function whose result type is in the source does not count, and
the names of places do not change with it ([`shape.ts`](shape.ts)). So an edit there reads one file again and not each one that imports it. The list of files asks for the files of packages.

`mitos-coverage stale ts` edits a project by chance and compares each answer with a new reading.

## What code outside can name

`outside` is true for what a file exports if its package has `main`, `module`, `exports`, `types`, `files` or an index, and is not private. A file that code of such a package imports counts too, since
that code can hand it on. With an export go the public members of a class, and what an object, a list or a result has in it. `exports` can hide a file, and it counts all the same.

## What it does not do

- **TypeScript 7.** Its checker is another program with another interface. A project that has it is read with 6.0.3.
- **The markup of a page.** Each word of it can be a use, and it gets what the script has under these words.

`node --test reader.test.ts` tries what it promises on small projects. The forms of code are in `eval/coverage/cases/ts`.
