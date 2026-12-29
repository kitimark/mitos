# Slice lg, text tools. SHA a93d300dba405e641cc7114fb6927d7907dce961
Paths are below `cli/`. Private declarations are marked (p).

## L1. Direct users of `Cli.join` (9)
- `Cli/Facts.lean`: `gather`
- `Cli/Lake.lean`: `Package.ofToml`, `readPackages`, `moduleFile`, `globFiles`
- `Cli/Scripts.lean`: `folder` (p), `callsIn` (p), `Files.find`, `Files.from_` (p)
`String.join` in Table and Rules is another function. `Cli/Repo.lean` itself has no user.
sure: each hit was read, and a local or String.join was sorted out.

## L2. Direct users of `Cli.lines` (12)
- `Cli/Repo.lean`: `files`, `changed`
- `Cli/Before.lean`: `kilobytes` (p), `runBefore`
- `Cli/Direct.lean`: `Wired.homes`
- `Cli/Extension.lean`: `refused` (p)
- `Cli/Facts.lean`: `toldOf`
- `Cli/Found.lean`: `Found.parse`
- `Cli/Passed.lean`: `passed`, `keepPass`
- `Cli/Uses.lean`: `changedIn` (p)
- `Main.lean`: `checks`
Not users: `Ask.nearest`, `Code.head`, `Code.place`, `Wired.direct`, `touched`, `ofAction` (a local `lines` or `Code.lines`).
sure: each hit was read; the locals that hide the name were sorted out by hand.

## L3. All that rests on `Cli.globMatch` (16)
Direct (6): `Wants.read` (`Cli/Extension.lean`), `toldOf`, `gather` (`Cli/Facts.lean`), `doctor` (`Cli/Setup.lean`), `Table.unknown` (`Cli/Table.lean`), `names` (`Cli/Wired.lean`).
Through others (10): `wired`, `Wired.find` (`Cli/Wired.lean`), `Wired.judge` (`Cli/Rules.lean`), `setup` (`Cli/Setup.lean`), and in `Main.lean` `answer`, `checks` (with its inner `go`), `askNamed`, `rules`, `run`, `main`.
No theorem: `Cli/` and `Main.lean` have none. 4 `#guard` in Repo.lean use it directly and 3 in Wired.lean through `names`.
mostly: followed by hand, level by level. Common names (`names`, `find`, `read`, `unknown`) needed a look at each hit.

## L4. Functions that `Cli.wired` uses directly (21)
- `Cli/Config.lean`: `Config.load`
- `Cli/Repo.lean`: `files`
- `Cli/Passed.lean`: `treeOf`
- `Cli/Extension.lean`: `extension`, `Wants.read`
- `Cli/Reader.lean`: `readers`, `named`, `Reader.read`
- `Cli/Found.lean`: `unique`, `Place.text`, `Link.place` (in the namespace Mitos), `Found.links`, `Found.inside`
- `Cli/Wired.lean`: `byHand` (p), `onePoint`, `kindsAt` (p), `slip` (p)
- `Mitos/Answer.lean`: `Graph.of`
- `Mitos/Ledger.lean`: `Link.near`, `Link.far`
- `Mitos/Walk.lean`: `Wire.given`
mostly: whether `x.links` or `x.read` is a field or a function was decided from the types by hand.

## L5. Way to `Cli.sh`
- (a) `strictOf`: no. It uses `shell` (`Cli/Shell.lean`, which imports only Init.Data.String), `Strict.ofWords`, `levels`. All pure.
- (b) `Reply.plan`: no. `covered`, `onlyBuilds`, `Need.covers`, `strictOf`, `Strict.covers`. All pure, and there is no `unsafe` in cli.
- (c) `usesOf`: yes, in one step: `usesOf` -> `sh` (`git merge-base`, Cli/Uses.lean:152).
sure: neither (a) nor (b) has IO in its type or in what it calls.

## L6. Field `skip` of `Mitos.Query`
Name the field, need an edit:
- `Mitos/Walk.lean`: `Query` itself, `Query.flip`, `Query.without`, `Takes`, `Takes.flip`, `Reach.back`, `Reach.back_iff`
- `Mitos/Answer.lean`: `Graph.next`, `Answer.hole_matters`, `Answer.complete_iff`
- `Mitos/Leads.lean`: `leads_no`
- `Cli/Direct.lean`: `Wired.direct`
Do not name it, but their proof takes `Takes` or `Graph.next` apart with its first part, so they break if `Takes` loses that part:
- `Mitos/Answer.lean`: `Graph.mem_next`, `Answer.followed`, `Answer.has_link`
- `Mitos/Direct.lean`: `Answer.steps_all`
- `Mitos/Search.lean`: `mem_targets` (p)
Build a `Query` with the default of `skip`, so no edit of the text: `checksQuery` (`Cli/Facts.lean`), `Wired.judge` (`Cli/Rules.lean`), `Wired.walk` (`Cli/Wired.lean`), `Wired.lead` (`Cli/Lead.lean`), `chain` (p, `Mitos/Search.lean`).
Use it only by unfolding: the instance `Decidable (Takes ..)` (Walk.lean), `Query.flip_flip`, `Query.flip_rels` (Walk.lean). No edit expected.
Tests: none in `CliTest`, `examples` or `proofs` names it or builds a `Query`. `Table.skip` and `toldOf`'s `skip` are others.
mostly: the first and third list are sure. The second was read from the proofs and not tried.

## L7. Users of the instance `Decidable (Takes q s t l)`
- Written: `grounded` (`Mitos/Answer.lean`), by `decide (Takes q s t l)`. The only place in the text.
- In a proof about the unfolded `grounded`: `Answer.mark`, `Answer.parent_mem` (`Mitos/Answer.lean`), `search_passes` (`Mitos/Search.lean`).
mostly: an unnamed instance is not in the text. The three proofs are deduced, since their goals contain that `decide`.

## L8. Other files that use the names of `Cli/Repo.lean` directly
- `alike`: 3: Ask (`Walked.text`), Lead (`Led.text`), Setup (`doctorCode`)
- `clean`: 5: Ci, Config, Scripts, Table, Main.lean
- `below`: 6: Direct, Extension, Facts, Imports, Lake, Show
- `many`: 5: Ask, Direct, Lead, Setup, Show
- `defaultBase`: 1: Main.lean (`checks`, `run`)
- `changed`: 1: Main.lean (`checks`, `run`)
None can become `private`. `defaultBase` and `changed` could move to Main.lean.
sure: each hit was read. `alike` in Before and Direct, `below` in Ask and Run, `many` in Main, and `changed` elsewhere are locals or fields.

## L9. Files under `.git/mitos-*`
The place always comes from `git rev-parse --git-path`.
- `.git/mitos-passed` (file): place `passedFile` (`Cli/Passed.lean`). Written by `keepPass` (same file), which `work` calls.
- `.git/mitos-read/` (folder): place and writer `kept` (`Cli/Reader.lean`): `<name>-<key>` and `tmp-<name>-<key>-<pid>-<time>`. `lock-<name>` is written by `alone` (p, same file). Names: `go`, `lean`, `ts` from `Reader.read`; `wants-<dir>` from `extension` and `extension-<dir>` from `Wants.read` (`Cli/Extension.lean`).
- `.git/mitos-run/` (folder): place `runsDir` (p, `Cli/Run.lean`), all writers in the same file. `lock`: `lockOf` (p), used by `work`. `<hash>/`: named in `runChecks`, made by `Job.save` (p) with `job`. `pid`: `Job.launch` (p). `<i>.start`, `<i>.end`, `stopped`: `work` (its `steps`). `<i>.log`: named by `Job.log` (p), written by the bash that `work` starts. `told`: `Job.watch` (p). `put` (p) writes each by way of `<file>.<pid>`.
- Not Lean: `.git/mitos-restack`, by `.claude/scripts/restack.sh`.
`runBefore` keeps its copy in `~/.cache/mitos`, not in `.git`.
sure: all `--git-path` and `.git/mitos` of the repository were searched and the writers read.

## L10. A change of `cli/Cli/Lake.lean`
CI on the pull request (lane `cli`, `cli_tests` in `.github/scripts/ci-lane.sh`): `lake --dir cli build --wfail mitos-cli-test`, `lake --dir cli test`, `lake --dir cli/proofs build --wfail`. The last one runs because the filter is the folder `cli`, but no file of it imports `Cli.Lake`. `ci-lane.sh rules`, `build` and `prove` run for every PR. After the merge: `lake --dir cli build --wfail mitos` (cli-release.yml, cli-target.yml).
In effect the one that tests it is `lake --dir cli test`.
Compiled in by 20 files. Direct: `Cli/Ci`, `Cli/Config`, `Cli/Extension`, `Cli/Imports`, `CliTest/Suite/Projects`. Through these: `Cli/Scripts`, `Table`, `Facts`, `Wired`, `Setup`, `Show`, `Code`, `Ask`, `Uses`, `Lead`, `Direct`, `Rules`, `Main.lean`, `CliTest/Suite/Config`, `CliTest/Main`.
Not: `Repo`, `Found`, `Passed`, `Reader`, `Run`, `Before`, `Shell`, all of `Mitos/`.
mostly: imports are sure. Which lanes `select` picks was not run.

## L11. `cli/Mitos/Search.lean`
Only a build of the library `Mitos`: `lake --dir cli build Mitos` (or `Mitos.Search`). Nobody imports `Mitos.Search`, the default target is the program `mitos`, and the program, the tests and `cli/proofs` (imports `Mitos.Views`) do not reach it. No command of CI builds that library. So a false theorem would NOT be noticed.
sure: the import is nowhere in the repository, and each `lake --dir cli` command of CI names other targets.

## L12. Theorems in `cli/Mitos` that rest on `Accounted` (14)
`Accounted` is defined in `Mitos/Ledger.lean`, not in Answer.lean.
- `Mitos/Ledger.lean`: `Accounted.mono`, `Ledger.accounted`
- `Mitos/Answer.lean`: `Answer.has_link`, `Answer.all`, `Answer.not_reached`, `Answer.true_of_given`, `Answer.dead_end`, `Answer.hole_matters`, `Answer.complete_iff`
- `Mitos/Views.lean`: `Answer.never_holds`, `Answer.must_broken`
- `Mitos/Leads.lean`: `leads_no`
- `Mitos/Direct.lean`: `Answer.steps_all`, `Answer.steps_of_given`
`true_of_given` and `steps_of_given` do so only through others. Outside of `cli/Mitos`: `complete_bisim`, `complete_traces`, `complete_stable` and the structure `Better` in `proofs/MitosProofs/Lts.lean`.
sure: each theorem was read, and each name was followed one step more.
