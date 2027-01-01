# Mitos on Mitos

`cli/` of this repository at `9a628f86` (Lean v4.37.1), on 1 January 2027, 4 cores. These questions show what the last published `mitos` says about the
source of the next one. One run with each of two versions, `cli-24811e6594ab` and `cli-9a628f8607c7`.

## How the 40 questions were picked

By a seed, and not by what `mitos` says. So they are not what `mitos` is good at. A script read the files that Lean built for the 160 modules of `Cli`, `Mitos` and
`Coverage`: 10,279 constants, of which a person wrote 2,151. The order is the hash of a seed and the name. The first ones with an answer were taken: 14 for who
uses it directly, 13 for all that rests on it and 13 for what it rests on. Up to 8 names of each answer are in `has`, in the order of that hash.

- **Truth.** The constants in the type, the value and the constructors. What Lean makes, such as `f._proof_1`, counts for the declaration around it, and a
  `match` that two share for what is in it. A field counts as its structure. The script shares no code with `mitos`.
- **`lacks`** has only names for which nothing speaks. Neither a term, nor the compiled code, nor a word in the source leads there, and no instance, `simp`
  theorem, `csimp` or macro on the way could be taken without a trace. 27 of the questions have such names. They were picked again after a first run, when
  this rule got `csimp` and the other attributes.
- Left out is a name that two files have, such as `main`. `mitos` shows it with its file.

## What came out

| | Names there, listed | Names not there, answer complete | Names not there, answer open | Whole answer complete |
|---|---|---|---|---|
| Who uses it directly | 40 of 41 | 8 | 6 | 8 of 14 |
| What rests on it | 87 of 87 | 5 | 6 | 3 of 13 |
| What it rests on | 70 of 70 | 26 | 0 | 13 of 13 |
| **all** | 197 of 198 | 39 | 12 | 24 of 40 |

- **Both versions give the same answers**, to each of the 40. None of the 51 commits between them changed the reader for Lean.
- **No name was missed while the answer said `missing: none`, and none was too many.** All of the 40 answers were also compared whole, and not only the names
  here. Nothing else was missing, but `Mitos.Answer.fromTable_memo --back` has 105 names more than the terms. They come through a `csimp` theorem that rests on it:
  the compiled program runs what that one puts in place. I followed one of the 105 by hand.
- **One name is not listed.** `Cli.Strict.ofWords.level`, a function after `where`, calls `Cli.Strict.ofWords`, and the answer does not say so (#2066).
- **16 whole answers are open.** In 11 a reason is a file that is not built, and in 10 an `example` or a `#guard` (#2065). In 6 only the first. Of those 11, 10 name
  `cli/readers/lean/`, and no target of Lake builds that folder, so for these a build does not help.
- **Build the tests too.** Without `CliTest` and `+Main` 20 answers were open, and they cost 13 s more.

Check: `lake --dir cli exe mitos-coverage project mitos`, with Lean v4.37.1 on PATH. It takes about 2 minutes, and nothing of it is in CI.
