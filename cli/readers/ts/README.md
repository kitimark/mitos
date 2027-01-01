# The reader for TypeScript and JavaScript

It asks TypeScript's checker, and writes the units of [`cli/Ir/Basic.lean`](../../Ir/Basic.lean). It follows no value and knows no library.

| File | What it does |
|---|---|
| `start.ts` | takes the TypeScript of the project from 5.5 to 6, or its own (6.0.3) |
| `main.ts`, `pen.ts` | speaks the contract on two pipes, one unit after the other |
| `files.ts` | which files there are, the `tsconfig.json` of each, where an import leads, the script of a page, what the disk was asked |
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

## What a unit rests on

`asked` has the file, its settings, the paths that an import tried, and the `package.json` of each package that it imports: a package of one version never changes. What the files that
it imports rest on counts too, and `imports` names them. `rests` has words about all files, such as `makes then`: if no file makes such a part, `await` runs nothing of the project.

## What it does not do

- **Doubt a type that is only a number or a text.** A function that is cast to `number` and then given to an `any` is lost (`ts/cast-number-to-any` in the coverage). Without this trust
  a large program takes ten times as long to solve.
- **TypeScript 7.** Its checker is another program with another interface. A project that has it is read with 6.0.3.
- **The markup of a page.** Each word of it can be a use, and it gets what the script has under these words.
- **Which files of tests run alone.** The old reader said that in a line `alone`.

`node --test reader.test.ts` tries what it promises on small projects. The forms of code are in `eval/coverage/cases/ts`.
