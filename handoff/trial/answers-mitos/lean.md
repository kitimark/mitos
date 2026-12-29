# Answers, arm MITOS, slice lm, a93d300dba405e641cc7114fb6927d7907dce961

## L1 `Cli.join`: 9 direct users
- cli/Cli/Facts.lean: Cli.gather
- cli/Cli/Lake.lean: Cli.Package.ofToml, Cli.readPackages, Cli.moduleFile, Cli.globFiles
- cli/Cli/Scripts.lean: Cli.folder, Cli.callsIn, Cli.Files.find, Cli.Files.from_

sure: `uses Cli.join --in cli` is COMPLETE. (Without `--in` it is OPEN only for files outside cli/.)

## L2 `Cli.lines`: 12 direct users
- cli/Cli/Before.lean: Cli.kilobytes, Cli.runBefore
- cli/Cli/Direct.lean: Cli.Wired.homes
- cli/Cli/Extension.lean: Cli.refused
- cli/Cli/Facts.lean: Cli.toldOf
- cli/Cli/Found.lean: Cli.Found.parse
- cli/Cli/Passed.lean: Cli.passed, Cli.keepPass
- cli/Cli/Repo.lean: Cli.files, Cli.changed
- cli/Cli/Uses.lean: Cli.changedIn
- cli/Main.lean: checks

sure: OPEN only for the two files of cli/readers/lean, whose quoted lines are local names, and which do not import Cli.Repo.

## L3 rests on `Cli.globMatch`: 16 named declarations, no theorem
Direct: Cli.Table.unknown (cli/Cli/Table.lean), Cli.Wants.read (cli/Cli/Extension.lean), Cli.doctor (cli/Cli/Setup.lean), Cli.gather and
Cli.toldOf (cli/Cli/Facts.lean), Cli.names (cli/Cli/Wired.lean).
Through others: Cli.Wired.find and Cli.wired (cli/Cli/Wired.lean), Cli.setup (cli/Cli/Setup.lean), Cli.Wired.judge (cli/Cli/Rules.lean), and in
cli/Main.lean: answer, askNamed, checks, rules, run, main.
Also unnamed commands: the `#guard`s from cli/Cli/Repo.lean:80 and cli/Cli/Wired.lean:157.

mostly: the answer is OPEN because of 74 files that are not built, all outside of what imports Cli.Repo. None of them has the word.

## L4 `Cli.wired` uses 21 functions/constants directly
- cli/Cli: Cli.Config.load, Cli.files, Cli.treeOf, Cli.extension, Cli.Wants.read, Cli.readers (constant), Cli.named, Cli.Reader.read, Cli.onePoint,
  Cli.kindsAt, Cli.Found.links, Cli.Found.inside, Cli.slip, Cli.unique, Cli.Place.text, Cli.byHand (constant)
- declared in cli/Cli/Found.lean under the name Mitos: Mitos.Link.place
- cli/Mitos: Mitos.Link.near, Mitos.Link.far (Ledger.lean), Mitos.Wire.given (Walk.lean), Mitos.Graph.of (Answer.lean)
Files in cli/Cli: Config.lean (Config.load), Repo.lean (files), Passed.lean (treeOf), Extension.lean (extension, Wants.read), Reader.lean (readers,
named, Reader.read), Found.lean (Found.links, Found.inside, unique, Place.text, Link.place), Wired.lean (onePoint, kindsAt, slip, byHand).
The other 16 of its 37 are types.

sure: COMPLETE. I separated types from functions by hand.

## L5
(a) `Cli.strictOf`: NO. (b) `Cli.Reply.plan`: NO. (c) `Cli.usesOf`: YES, in 1 step, cli/Cli/Uses.lean:152 (`sh "git" #["merge-base", ...]`).

sure: `NO, given lean` is only said if no link can be missing.

## L6 field `skip` of `Mitos.Query`
Use the field (17):
- cli/Mitos/Walk.lean: Query.flip, Query.without, Takes, instDecidableTakes, Takes.flip, Reach.back, Reach.back_iff
- cli/Mitos/Answer.lean: Graph.next, Graph.mem_next, Answer.followed, Answer.has_link, Answer.hole_matters, Answer.complete_iff
- cli/Mitos/Direct.lean: Answer.steps_all; cli/Mitos/Leads.lean: leads_no; cli/Mitos/Search.lean: mem_targets
- cli/Cli/Direct.lean: Cli.Wired.direct
Build a Query (9): Query.flip, Query.without, Query.flip_flip (only in its proof, by `cases`) in Walk.lean; Mitos.chain (Search.lean);
Cli.Wired.direct (Direct.lean), Cli.checksQuery (Facts.lean), Cli.Wired.lead (Lead.lean), Cli.Wired.judge (Rules.lean), Cli.Wired.walk (Wired.lean).
Together 23. The text has to change where it says skip: Query, flip, without, Takes, next, mem_next, Takes.flip, back, back_iff, hole_matters, complete_iff,
leads_no, Wired.direct. The builders with only `{ wires := .. }` need no edit, because `skip` has a default value. No test uses it.

mostly: OPEN for 10 files with an example or a command. I read the ends of the files of cli/Mitos, and only `chain` is there. I did not read the
`#guard`s of the five files of cli/Cli. cli/proofs/MitosProofs/Lts.lean is not built and does not have the word.

## L7 instance `Decidable (Takes q s t l)` (it is `Mitos.instDecidableTakes`)
- cli/Mitos/Answer.lean: Mitos.grounded, Mitos.Answer.mark, Mitos.Answer.parent_mem
- cli/Mitos/Search.lean: Mitos.search_passes

mostly: OPEN again for "an example or a command", which I read only in cli/Mitos. The last three show `decide` only in the unfolded proof.

## L8 other files that use it directly (tests: none)
| name | files | which |
|---|---|---|
| alike | 3 | Ask, Lead, Setup |
| clean | 5 | Ci, Config, Scripts, Table (cli/Cli), cli/Main.lean |
| below | 6 | Direct, Extension, Facts, Imports, Lake, Show |
| many | 5 | Ask, Direct, Lead, Setup, Show |
| defaultBase | 1 | cli/Main.lean |
| changed | 1 | cli/Main.lean |
None can become private.

sure: clean, many and defaultBase are COMPLETE. The others are OPEN only for files that do not import Repo.lean or that have a `#guard`.

## L9 files under `.git/mitos-*` (in a linked worktree under `.git/worktrees/<name>/`)
- `mitos-passed`: named by Cli.passedFile, written by Cli.keepPass (cli/Cli/Passed.lean)
- `mitos-read/`: Cli.kept (cli/Cli/Reader.lean) writes `<name>-<hash>` and `tmp-<name>-<hash>-<pid>-<time>`. Cli.alone (same file) writes `lock-<name>`.
  `<name>` comes from Cli.Reader.read (`go`, `lean`, `ts`), Cli.extension (`wants-<dir>`) and Cli.Wants.read (`extension-<dir>`), both in
  cli/Cli/Extension.lean.
- `mitos-run/`: named by Cli.runsDir (cli/Cli/Run.lean). All in that file: `lock` by Cli.lockOf for Cli.work; the folder `<hash>/` is named by
  Cli.runChecks and made by Cli.Job.save, which writes `job`; Cli.work writes `stopped`, `<i>.start`, `<i>.end` and starts the bash that writes
  `<i>.log` (named by Cli.Job.log); Cli.Job.launch writes `pid`; Cli.Job.watch writes `told`; each through Cli.put, which first writes `<file>.<pid>`.

mostly: mitos cannot search for text or for a use of IO.FS.writeFile. I found these because each of them asks Git over `Cli.sh`, whose 21
users mitos lists with their line. A place that builds the path without `Cli.sh` would be missed.

## L10 `cli/Cli/Lake.lean`
CI: `lake --dir cli test`, and just before it `lake --dir cli build --wfail mitos-cli-test` (.github/scripts/ci-lane.sh:226). The release
workflow .github/workflows/cli-target.yml:28 also builds it: `lake --dir cli build --wfail mitos`. The same CI lane runs `lake --dir cli/proofs build
--wfail`, but that does not compile this file.
20 files compile it in: cli/Main.lean; cli/Cli/ Ask, Ci, Code, Config, Direct, Extension, Facts, Imports, Lead, Rules, Scripts, Setup, Show, Table,
Uses, Wired; cli/CliTest/Main.lean, cli/CliTest/Suite/Config.lean, cli/CliTest/Suite/Projects.lean.

sure for the files (`checks --json`), mostly for the commands: the default answer gives only `lake --dir cli test`.

## L11 `cli/Mitos/Search.lean`
Only `lake --dir cli build Mitos` (the library) compiles it, and no check of CI does. A false theorem in it is NOT noticed. Shown by a run: with
`theorem wrong_on_purpose : 1 = 2 := by decide` added, `lake --dir cli build --wfail mitos-cli-test` exits 0 and `lake --dir cli build Mitos` exits 1.

sure for CI: `mitos doctor` says so and the run agrees. mitos has no answer for "which command compiles it". The name of the library came from BASE.md.

## L12 theorems that rest on `Accounted` (cli/Mitos/Ledger.lean:132): 14
- cli/Mitos/Answer.lean (7): Mitos.Answer.has_link, all, not_reached, true_of_given (through not_reached), dead_end, hole_matters, complete_iff
- cli/Mitos/Ledger.lean (2): Mitos.Accounted.mono, Mitos.Ledger.accounted
- cli/Mitos/Views.lean (2): Mitos.Answer.never_holds, must_broken
- cli/Mitos/Direct.lean (2): Mitos.Answer.steps_all, steps_of_given (and `#print axioms` at line 84)
- cli/Mitos/Leads.lean (1): Mitos.leads_no
- cli/Mitos/Search.lean: none

sure: OPEN only for Lts.lean (outside of cli/Mitos) and for the `#print axioms` of Direct.lean, which I read.
