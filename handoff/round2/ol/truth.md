# Ground truth for QL.md, revision a93d300dba405e641cc7114fb6927d7907dce961
Made without `mitos` and without grep on the code. Two sources of the compiler:
1. `truth.lean` imports all built modules (`Main`, `Mitos.Search`, `Mitos.Extension`, `CliTest.Main`, with the private parts of the
   .olean files) and writes every constant with its place, type and value. `lib.py` folds the helpers: `f.match_1`,
   `f._proof_1`, `f._unsafe_rec`, `f.eq_1` belong to `f`; a helper that Lean shared with another declaration is opened, not counted as a use of its owner.
2. The `.ilean` files: each place in the text that names a constant, with the declaration around it. The lines come from here.
Run again: `lean --run truth.lean <checkout>/cli/.lake/build/lib/lean Main Mitos.Search Mitos.Extension > env.jsonl`, the same with
`CliTest.Main > envtest.jsonl`, then `python3 gen_truth.py`.
`Mitos.Search` is imported by no other file, so an answer made only from what `Main` imports misses users in it (L6, L7).
A function after `where` or `let rec` (`checks.go`) is its own declaration here. "whole" counts it for the function around it.

## L1. `Cli.join`: 9 direct users in 3 files, none of them a test
- `Cli.gather` (cli/Cli/Facts.lean:61), uses on lines 87
- `Cli.Package.ofToml` (cli/Cli/Lake.lean:71), uses on lines 72, 76, 79, 82
- `Cli.readPackages` (cli/Cli/Lake.lean:89), uses on lines 94, 97
- `Cli.moduleFile` (cli/Cli/Lake.lean:122), uses on lines 122
- `Cli.globFiles` (cli/Cli/Lake.lean:125), uses on lines 128
- `Cli.folder` (cli/Cli/Scripts.lean:139), uses on lines 143
- `Cli.callsIn` (cli/Cli/Scripts.lean:314), uses on lines 331
- `Cli.Files.find` (cli/Cli/Scripts.lean:414), uses on lines 415
- `Cli.Files.from_` (cli/Cli/Scripts.lean:460), uses on lines 461

## L2. `Cli.lines`: 12 direct users in 9 files, none of them a test
- `Cli.kilobytes` (cli/Cli/Before.lean:18), uses on lines 20
- `Cli.runBefore` (cli/Cli/Before.lean:55), uses on lines 66
- `Cli.Wired.homes` (cli/Cli/Direct.lean:57), uses on lines 59
- `Cli.refused` (cli/Cli/Extension.lean:39), uses on lines 45
- `Cli.toldOf` (cli/Cli/Facts.lean:47), uses on lines 55
- `Cli.Found.parse` (cli/Cli/Found.lean:120), uses on lines 134
- `Cli.passed` (cli/Cli/Passed.lean:28), uses on lines 31
- `Cli.keepPass` (cli/Cli/Passed.lean:36), uses on lines 38
- `Cli.files` (cli/Cli/Repo.lean:89), uses on lines 90
- `Cli.changed` (cli/Cli/Repo.lean:95), uses on lines 97, 98
- `Cli.changedIn` (cli/Cli/Uses.lean:102), uses on lines 107
- `checks.go` (cli/Main.lean:71), uses on lines 82
Reading: `checks.go` is a `let rec` inside of `checks` (cli/Main.lean:69). Naming `checks` is right too. Other declarations also have a *variable* named `lines`; they are no users.

## L3. `Cli.globMatch`: 17 declarations rest on it (6 directly), and no theorem
- **direct** `Cli.Wants.read` (cli/Cli/Extension.lean:49)
- **direct** `Cli.toldOf` (cli/Cli/Facts.lean:47)
- **direct** `Cli.gather` (cli/Cli/Facts.lean:61)
- `Cli.Wired.judge` (cli/Cli/Rules.lean:19)
- `Cli.setup` (cli/Cli/Setup.lean:77)
- **direct** `Cli.doctor` (cli/Cli/Setup.lean:134)
- **direct** `Cli.Table.unknown` (cli/Cli/Table.lean:80)
- `Cli.wired` (cli/Cli/Wired.lean:62)
- **direct** `Cli.names` (cli/Cli/Wired.lean:153)
- `Cli.Wired.find` (cli/Cli/Wired.lean:162)
- `answer` (cli/Main.lean:64)
- `checks` (cli/Main.lean:69)
- `checks.go` (cli/Main.lean:71)
- `askNamed` (cli/Main.lean:153)
- `rules` (cli/Main.lean:192)
- `run` (cli/Main.lean:202)
- `main` (cli/Main.lean:230)
Reading: its own parts `globMatch.go` and `globMatch.name` are not counted. With `checks.go` counted as `checks` there are 16. The `#guard`s in Repo.lean (4) and Wired.lean (3, through `names`) rest on it too and are no declarations.

## L4. `Cli.wired` uses 21 functions of the project directly
- `Cli.Config.load` (cli/Cli/Config.lean:105), uses on lines 65
- `Cli.extension` (cli/Cli/Extension.lean:27), uses on lines 72
- `Cli.Wants.read` (cli/Cli/Extension.lean:49), uses on lines 83
- `Cli.Place.text` (cli/Cli/Found.lean:36), uses on lines 120
- `Mitos.Link.place` (cli/Cli/Found.lean:43), uses on lines 117
- `Cli.unique` (cli/Cli/Found.lean:97), uses on lines 115, 124
- `Cli.Found.inside` (cli/Cli/Found.lean:102), uses on lines 147
- `Cli.Found.links` (cli/Cli/Found.lean:115), uses on lines 107, 122, 131
- `Cli.treeOf` (cli/Cli/Passed.lean:16), uses on lines 70
- `Cli.readers` (cli/Cli/Reader.lean:35), uses on lines 79, 95
- `Cli.named` (cli/Cli/Reader.lean:66), uses on lines 80
- `Cli.Reader.read` (cli/Cli/Reader.lean:153), uses on lines 80
- `Cli.files` (cli/Cli/Repo.lean:89), uses on lines 68
- `Cli.byHand` (cli/Cli/Wired.lean:33), uses on lines 136, 137, 147
- `Cli.onePoint` (cli/Cli/Wired.lean:41), uses on lines 87, 142
- `Cli.kindsAt` (cli/Cli/Wired.lean:51), uses on lines 101, 123
- `Cli.slip` (cli/Cli/Wired.lean:55), uses on lines 109
- `Mitos.Graph.of` (cli/Mitos/Answer.lean:65), uses on lines 147
- `Mitos.Link.near` (cli/Mitos/Ledger.lean:34), uses on lines 123
- `Mitos.Link.far` (cli/Mitos/Ledger.lean:37), uses on lines 132
- `Mitos.Wire.given` (cli/Mitos/Walk.lean:21), uses on lines 132
Left out as the question says, types with their fields and constructors: `Cli.Written`, `Cli.Config`, `Cli.Wants`, `Cli.Span`, `Cli.Place`, `Cli.Found`, `Cli.Reader`, `Cli.Wired`, `Mitos.Name`, `Mitos.End`, `Mitos.Link`, `Mitos.Region`, `Mitos.Hole`, `Mitos.Part`, `Mitos.Ledger`, `Mitos.Wire`. Reading: `Mitos.Graph.of` is a function and counts. `Cli.Written`'s and `Mitos.Part`'s fields do not.

## L5
- (a) `Cli.strictOf` (cli/Cli/Show.lean:143): **no**. All it reaches is pure: 52 constants, none of `IO.Process`.
- (b) `Cli.Reply.plan` (cli/Cli/Show.lean:192): **no**. 89 constants, none of `IO.Process`.
- (c) `Cli.usesOf` (cli/Cli/Uses.lean:142): **yes**, in one step: `Cli.usesOf` -> `Cli.sh` (the line with `merge-base`). Longer ways also go through `files`, `treeOf`, `Reader.read` and `changedIn`.

## L6. The field `skip` of `Mitos.Query`
Tried in a copy: the field deleted, every error fixed, `lake build Mitos Cli mitos mitos-cli-test` green (206 jobs). The diff is `L6-deletion.diff`.
**17 declarations need an edit**: the structure itself and 16 more.
- `Cli.Wired.direct` (cli/Cli/Direct.lean:142): names the field
- `Mitos.Graph.next` (cli/Mitos/Answer.lean:67): names the field
- `Mitos.Graph.mem_next` (cli/Mitos/Answer.lean:73): never writes `skip`: its proof takes `Takes` apart, and the first part goes away
- `Mitos.Answer.followed` (cli/Mitos/Answer.lean:206): never writes `skip`: its proof takes `Takes` apart, and the first part goes away
- `Mitos.Answer.has_link` (cli/Mitos/Answer.lean:250): never writes `skip`: its proof takes `Takes` apart, and the first part goes away
- `Mitos.Answer.hole_matters` (cli/Mitos/Answer.lean:320): names the field
- `Mitos.Answer.complete_iff` (cli/Mitos/Answer.lean:338): names the field
- `Mitos.Answer.steps_all` (cli/Mitos/Direct.lean:44): never writes `skip`: its proof takes `Takes` apart, and the first part goes away
- `Mitos.leads_no` (cli/Mitos/Leads.lean:42): names the field
- `Mitos.mem_targets` (cli/Mitos/Search.lean:137): never writes `skip`: its proof takes `Takes` apart, and the first part goes away
- `Mitos.Query` (cli/Mitos/Walk.lean:30): names the field
- `Mitos.Query.flip` (cli/Mitos/Walk.lean:39): names the field
- `Mitos.Query.without` (cli/Mitos/Walk.lean:41): names the field (`without` serves only `skip`, so it goes)
- `Mitos.Takes` (cli/Mitos/Walk.lean:44): names the field
- `Mitos.Takes.flip` (cli/Mitos/Walk.lean:78): names the field
- `Mitos.Reach.back` (cli/Mitos/Walk.lean:85): names the field
- `Mitos.Reach.back_iff` (cli/Mitos/Walk.lean:111): names the field
Also a user of the field in its term, with no edit needed: `Mitos.instDecidableTakes` (Walk.lean:48; `unfold Takes` puts the field in the term).
Builds a `Query` and needs no edit, because it gives only `wires`: `Cli.checksQuery` (cli/Cli/Facts.lean:20), `Cli.Wired.lead` (cli/Cli/Lead.lean:25), `Cli.Wired.judge` (cli/Cli/Rules.lean:19), `Cli.Wired.walk` (cli/Cli/Wired.lean:235), `Mitos.chain` (cli/Mitos/Search.lean:225), `Mitos.Query.flip_flip` (cli/Mitos/Walk.lean:91). `flip_flip` only takes it apart.
Tests: no declaration of cli/CliTest names the field or builds a `Query`. cli/proofs/MitosProofs/Lts.lean takes a `Query` and neither builds one nor names `skip` (read, not built: Mathlib is not here).
Reading: "use the field or build a Query" is the union, 23 declarations without the structure itself; "need an edit" is the 17.

## L7. The instance is named `Mitos.instDecidableTakes` (cli/Mitos/Walk.lean:48): 4 direct users, none has a word for it
- `Mitos.grounded` (cli/Mitos/Answer.lean:88)
- `Mitos.Answer.mark` (cli/Mitos/Answer.lean:216)
- `Mitos.Answer.parent_mem` (cli/Mitos/Answer.lean:229)
- `Mitos.search_passes` (cli/Mitos/Search.lean:201)
`grounded` finds it by `decide`-coercion of `Takes q s t l`; the others because they unfold `grounded` in a proof. `search_passes` is in the file that nothing imports.

## L8. Direct use in other files than cli/Cli/Repo.lean
- `alike`: 3 (cli/Cli/Ask.lean, cli/Cli/Lead.lean, cli/Cli/Setup.lean); users: `Cli.Walked.text`, `Cli.Led.text`, `Cli.doctorCode`
- `clean`: 5 (cli/Cli/Ci.lean, cli/Cli/Config.lean, cli/Cli/Scripts.lean, cli/Cli/Table.lean, cli/Main.lean); users: `Cli.ofWords`, `Cli.ofPath`, `Cli.commandsOf.go`, `Cli.Config.ofToml`, `Cli.join`, `Cli.folder`, `Cli.ofAction`, `Cli.Files.find`, `Cli.Table.parse`, `fromRoot`
- `below`: 6 (cli/Cli/Direct.lean, cli/Cli/Extension.lean, cli/Cli/Facts.lean, cli/Cli/Imports.lean, cli/Cli/Lake.lean, cli/Cli/Show.lean); users: `Cli.Scope.hasFile`, `Cli.Scope.hasFolder`, `Cli.Scope.meets`, `Cli.Homes.region`, `Cli.refused`, `Cli.gather`, `Cli.owner?`, `Cli.globFiles`, `Cli.reply`
- `many`: 5 (cli/Cli/Ask.lean, cli/Cli/Direct.lean, cli/Cli/Lead.lean, cli/Cli/Setup.lean, cli/Cli/Show.lean); users: `Cli.Walked.text`, `Cli.Direct.text`, `Cli.Led.text`, `Cli.filesRead`, `Cli.doctorCode`, `Cli.doctor`, `Cli.Reply.unchecked`, `Cli.Reply.text`
- `defaultBase`: 1 (cli/Main.lean); users: `checks.go`, `run`
- `changed`: 1 (cli/Main.lean); users: `checks.go`, `run`
**None can become `private`**: each is used in at least one other file. No test uses them. Only `clean` is also used inside Repo.lean by a declaration (`join`); `alike`, `clean` and `many` also by `#guard`s there.

## L9. Files under `.git/mitos-*` (three names; in a worktree Git puts them in `.git/worktrees/<name>/`)
| Name | Who decides the place | Who writes it |
|---|---|---|
| `mitos-passed` (file) | `Cli.passedFile` (cli/Cli/Passed.lean:24) | `Cli.keepPass` (:36), called by `Cli.work` (Run.lean); read by `Cli.passed` |
| `mitos-run/` (folder) | `Cli.runsDir`, private (cli/Cli/Run.lean:63) | folder `<hash>/`: name in `Cli.runChecks`, made by `Cli.Job.save` |
| `mitos-run/lock` | `Cli.lockOf` | `Cli.work` |
| `mitos-run/<hash>/job` | `Cli.Job.save` | `Cli.Job.save` through `Cli.put` |
| `.../pid` | `Cli.Job.launch` | `Cli.Job.launch` through `put` |
| `.../<i>.start`, `<i>.end`, `stopped` | `Cli.work.steps` (`where` in `Cli.work`) | the same through `put` |
| `.../<i>.log` | `Cli.Job.log` | the `bash` that `Cli.work.steps` starts |
| `.../told` | `Cli.Job.watch` | the same through `put` |
| `.../<any of put>.<pid>`, for a moment | `Cli.put` | `Cli.put` |
| `mitos-read/` (folder) | `Cli.kept` (cli/Cli/Reader.lean:120) | `Cli.kept` |
| `mitos-read/<reader>-<key>`, `tmp-<reader>-<key>-<pid>-<time>` | `Cli.kept` (with `ownName`) | `Cli.kept`; the names come from `Reader.read`, `Wants.read`, `extension` |
| `mitos-read/lock-<reader>` | `Cli.alone`, private | `Cli.alone` |

Seen in a run: `mitos uses` leaves `mitos-read/{lean-<key>,lock-lean}`. Not under `mitos-*`: `treeOf` only reads `.git/index`, and `Before.lean` keeps its worktree in `~/.cache/mitos/before-<hash>` (Git itself adds `.git/worktrees/`). `built` uses `alone` too, in `~/.cache/mitos`.

## L10. A change of cli/Cli/Lake.lean
**Commands.** On the pull request, lane `cli` of `.github/scripts/ci-lane.sh` (`cli_tests`): `lake --dir cli build --wfail mitos-cli-test`, `lake --dir cli test`, `lake --dir cli/proofs build --wfail`. The first two compile it. The third runs because the diff has `cli`, and it compiles only `Mitos.Views` and what that imports, so it cannot see this change.
After the merge: cli-release.yml -> cli-target.yml runs `lake --dir cli build --wfail mitos` and `cli/pack.sh`.
Reading: `cli/` is in no row of `CiSelect.lean` (area `shared`), so CI starts *every* lane for this diff; no other lane compiles or reads the file.
**Compile it in: 20 files**, 5 of them by a direct import (*): Cli/{Ask, Ci*, Code, Config*, Direct, Extension*, Facts, Imports*, Lead, Rules, Scripts, Setup, Show, Table, Uses, Wired}.lean, Main.lean, CliTest/{Main, Suite/Config, Suite/Projects*}.lean. Not: Cli/{Before, Found, Passed, Reader, Repo, Run, Shell}.lean and all of Mitos/. (CliTest reaches it also by running the program.)

## L11. cli/Mitos/Search.lean
**Compiled only by a build of the library: `lake --dir cli build Mitos`** (or `Mitos.Search`). No command of CI does that, no file imports it, and the default target is the program `mitos`.
**A false theorem in it is not noticed by CI.** Tried: `theorem planted_false : (1 : Nat) = 2 := by decide` at its end (log: `L11.log`, file restored after):
- `lake --dir cli build --wfail mitos-cli-test`: exit 0
- `lake --dir cli test -- --list`: exit 0 (the same build of the test driver; the suites themselves were not run, and none names the library or the file)
- `lake --dir cli build --wfail mitos`: exit 0
- `lake --dir cli build --wfail Mitos`: exit 1, `Tactic decide proved that the proposition 1 = 2 is false`
- `lake --dir cli/proofs build --wfail`: not run (needs Mathlib). Its only file imports `Mitos.Views`, whose imports do not have Search.
`ask_isSome`, the promise that README.md:267 names, is in that file. The L6 trial shows the same: with `skip` deleted all else was green while Search.lean was broken.

## L12. 14 theorems of cli/Mitos rest on `Accounted` (defined in Ledger.lean:132, not in Answer.lean)
- **direct** `Mitos.Answer.has_link` (cli/Mitos/Answer.lean:250)
- **direct** `Mitos.Answer.all` (cli/Mitos/Answer.lean:282)
- **direct** `Mitos.Answer.not_reached` (cli/Mitos/Answer.lean:287)
- through others: `Mitos.Answer.true_of_given` (cli/Mitos/Answer.lean:293)
- **direct** `Mitos.Answer.dead_end` (cli/Mitos/Answer.lean:299)
- **direct** `Mitos.Answer.hole_matters` (cli/Mitos/Answer.lean:320)
- **direct** `Mitos.Answer.complete_iff` (cli/Mitos/Answer.lean:338)
- **direct** `Mitos.Answer.steps_all` (cli/Mitos/Direct.lean:44)
- through others: `Mitos.Answer.steps_of_given` (cli/Mitos/Direct.lean:76)
- **direct** `Mitos.leads_no` (cli/Mitos/Leads.lean:42)
- **direct** `Mitos.Accounted.mono` (cli/Mitos/Ledger.lean:135)
- **direct** `Mitos.Ledger.accounted` (cli/Mitos/Ledger.lean:149)
- **direct** `Mitos.Answer.never_holds` (cli/Mitos/Views.lean:52)
- **direct** `Mitos.Answer.must_broken` (cli/Mitos/Views.lean:65)
Declarations that are no theorem: none. 7 of them are in Answer.lean, if the question means only that file. Outside of cli/Mitos: `Better`, `complete_bisim`, `complete_traces`, `complete_stable` of cli/proofs/MitosProofs/Lts.lean (by reading; not built here).
