## Why

An agent that changes code has to know what the change touches. With `rg` it reads many lines, and still cannot tell that nothing is missing. Mitos answered this for Lean, Go and TypeScript, with one large program for each language. Each had its own idea of what runs, so a repair in one helped no other one, C was out of reach, and no proof covered the step from code to links.

## What changed

- **One core for all languages.** A reader only translates what its compiler says into a small language (`cli/Ir`). One solver follows the values, and a small check, which is proved, looks at its result. What a library does is a rule, written once.
- **C and C++ are new,** also where Go or Lean calls C.
- **An agent can now ask:** what is in a file (`outline`), which functions the lines of `rg` are in (`at`), what a change touches and what to run again (`impact`), and what nobody uses (`unused`). `uses --signature` lists all that has to change with a type.
- **An answer says how sure it is.** `missing` names each place where a link can be lacking, and `wrong` counts the names that are less sure.
- **The old readers are gone.** Go went from 14,700 to 6,400 lines and TypeScript from 8,600 to 2,900. Lean has 2,800, C 7,600, and the core with its rules 10,200.

## Scope

`cli/`, its cases in `eval/`, and the documents and skills about it. `gate/`, `core/` and `.github/` are not touched.

## Tradeoffs

- **Proved:** if the readers tell the truth and the rules are right, the check accepts no result that lacks a value, and a walk lists all that its links reach. **Not proved:** one theorem from the code to the printed line, and `impact` and `unused`.
- **Only tested:** the readers and the rules, with 1,641 stored programs, and with programs made by chance that really run.
- **Better,** for the 1,097 programs that `main` has too, each asked in both directions: links that are missing without a word went from 48 to 3, and open answers from 385 to 172.
- **Worse:** 20 of these programs had a right answer and are open now. In two, a page calls a route through a library, and the answer is "nothing is named", which is wrong.
- **Still wrong:** the routes of hono are not known. After an edit, the readers for Go, TypeScript and C can give an old answer, because they do not ask for all that they rest on (suite `Stale`). `uses` says "nobody" for a method that only a library calls, such as `String` for `fmt`.
- **Still too long or too slow:** `ask` in a large TypeScript project can take minutes (hono: no answer in 100 seconds). An open answer can have a long list of reasons.
- **Not tried:** agents that do real work with it. In twelve tasks done by hand it took 13 calls and not 31, and a third less text, but who built the commands also picked the steps.

## Blast Radius

- **What the gate accepts does not change.** No file of `gate/` or `core/` changes, and the gate uses no code of `cli/`.
- **Breaking:** the text and the `--json` of answers, and what a reader of `cli/` prints. What is kept moved from `.git/mitos-read` to `.mitos/`, which Git does not show.
- **The owner merges it,** since `docs/process.md` and `.claude/skills/` change. To undo it, revert this PR.

## Verification

State of 1 January 2027. **It cannot be merged like this:** the red checks below have to be green first, and these numbers measured again at the head.

- The stored programs: 1,641 of 1,642 ran, and one needs another Node. Of the 544 new ones 512 are right in both directions, and no answer lacks a link without a word.
- Suites of `cli/`, without `Coverage`: 44 of 60 are green. 157 of about 10,000 checks are red, most of them in `TypeScript` (58) and `Routes` (48).
- Edits by chance, each answer compared with a new read: 300 in Lean gave no old answer. 400 in Go gave 15, 400 in C 13, and 160 in TypeScript 17.
- Not run here: CI, the proofs in `cli/proofs`, and the real projects in `eval/coverage/projects`.
