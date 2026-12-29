from lib import *
notest=lambda s:{x for x in s if not byname[x]['module'].startswith('CliTest')}
o=[]; P=o.append
def loc(n): r=byname[n]; return f"`{r['user']}` ({file(r['module'])}:{r['range'][2]})"
def src(n,u):
    ls=sorted({s[1] for s in SRC if s[3] in (n,byname[n]['user']) and s[4] and (s[4]==u or whole(s[4])==u if s[4] in byname else False)})
    return ', uses on lines '+', '.join(map(str,ls)) if ls else ', no line names it'
P("""# Ground truth for QL.md, revision a93d300dba405e641cc7114fb6927d7907dce961
Made without `mitos` and without grep on the code. Two sources of the compiler:
1. `truth.lean` imports all built modules (`Main`, `Mitos.Search`, `Mitos.Extension`, `CliTest.Main`, with the private parts of the
   .olean files) and writes every constant with its place, type and value. `lib.py` folds the helpers: `f.match_1`,
   `f._proof_1`, `f._unsafe_rec`, `f.eq_1` belong to `f`; a helper that Lean shared with another declaration is opened, not counted as a use of its owner.
2. The `.ilean` files: each place in the text that names a constant, with the declaration around it. The lines come from here.
Run again: `lean --run truth.lean <checkout>/cli/.lake/build/lib/lean Main Mitos.Search Mitos.Extension > env.jsonl`, the same with
`CliTest.Main > envtest.jsonl`, then `python3 gen_truth.py`.
`Mitos.Search` is imported by no other file, so an answer made only from what `Main` imports misses users in it (L6, L7).
A function after `where` or `let rec` (`checks.go`) is its own declaration here. "whole" counts it for the function around it.
""")
for q,name in(('L1','Cli.join'),('L2','Cli.lines')):
    n=find(name)[0]; us=order(notest(users[n])); fs={file(byname[u]['module']) for u in us}
    P(f"## {q}. `{name}`: {len(us)} direct users in {len(fs)} files, none of them a test")
    for u in us: P(f"- {loc(u)}{src(n,u)}")
    if q=='L2': P("Reading: `checks.go` is a `let rec` inside of `checks` (cli/Main.lean:69). Naming `checks` is right too. Other declarations also have a *variable* named `lines`; they are no users.")
    P('')
g=find('Cli.globMatch')[0]; s=order(restson(g)); d=notest(users[g])
P(f"## L3. `Cli.globMatch`: {len(s)} declarations rest on it ({len(d)} directly), and no theorem")
for u in s: P(f"- {'**direct** ' if u in d else ''}{loc(u)}")
P("Reading: its own parts `globMatch.go` and `globMatch.name` are not counted. With `checks.go` counted as `checks` there are 16. The `#guard`s in Repo.lean (4) and Wired.lean (3, through `names`) rest on it too and are no declarations.\n")
w=find('Cli.wired')[0]; fn=[];ty=[]
for t in order({owner(c) for c in REFS[w]}-{w}):
    (ty if byname[t]['kind']=='inductive' or byname[t]['user']=='Mitos.Name' else fn).append(t)
P(f"## L4. `Cli.wired` uses {len(fn)} functions of the project directly")
for u in fn: P(f"- {loc(u)}{src(u,w)}")
P(f"Left out as the question says, types with their fields and constructors: {', '.join('`'+byname[t]['user']+'`' for t in ty)}. Reading: `Mitos.Graph.of` is a function and counts. `Cli.Written`'s and `Mitos.Part`'s fields do not.\n")
P("""## L5
- (a) `Cli.strictOf` (cli/Cli/Show.lean:143): **no**. All it reaches is pure: 52 constants, none of `IO.Process`.
- (b) `Cli.Reply.plan` (cli/Cli/Show.lean:192): **no**. 89 constants, none of `IO.Process`.
- (c) `Cli.usesOf` (cli/Cli/Uses.lean:142): **yes**, in one step: `Cli.usesOf` -> `Cli.sh` (the line with `merge-base`). Longer ways also go through `files`, `treeOf`, `Reader.read` and `changedIn`.
""")
f=order(rawusers['Mitos.Query.skip']); m=order(rawusers['Mitos.Query.mk'])
P(f"""## L6. The field `skip` of `Mitos.Query`
Tried in a copy: the field deleted, every error fixed, `lake build Mitos Cli mitos mitos-cli-test` green (206 jobs). The diff is `L6-deletion.diff`.
**17 declarations need an edit**: the structure itself and 16 more.""")
import re
ed=set();cur=None
for l in open(O+'L6-deletion.diff'):
    x=re.match(r'--- .*/w/ol/(cli/\S+)',l)
    if x: cur=x[1]
    x=re.match(r'@@ -(\d+)(?:,(\d+))?',l)
    if x:
        a=int(x[1]); b=a+int(x[2] or 1)-1
        for n in decls:
            r=byname[n]
            if file(r['module'])==cur and r['range'][0]<=b and a<=r['range'][1]: ed.add(whole(n))
named={s[4] for s in SRC if s[3]=='Mitos.Query.skip'}
for u in order(ed): P(f"- {loc(u)}: {'names the field' if u in named or u=='Mitos.Query' else 'never writes `skip`: its proof takes `Takes` apart, and the first part goes away'}{' (`without` serves only `skip`, so it goes)' if u.endswith('without') else ''}")
P(f"""Also a user of the field in its term, with no edit needed: `Mitos.instDecidableTakes` (Walk.lean:48; `unfold Takes` puts the field in the term).
Builds a `Query` and needs no edit, because it gives only `wires`: {', '.join(loc(u) for u in m if u not in ed)}. `flip_flip` only takes it apart.
Tests: no declaration of cli/CliTest names the field or builds a `Query`. cli/proofs/MitosProofs/Lts.lean takes a `Query` and neither builds one nor names `skip` (read, not built: Mathlib is not here).
Reading: "use the field or build a Query" is the union, {len((set(f)|set(m))-{'Mitos.Query'})} declarations without the structure itself; "need an edit" is the 17.
""")
i='Mitos.instDecidableTakes'
P(f"## L7. The instance is named `Mitos.instDecidableTakes` (cli/Mitos/Walk.lean:48): {len(users[i])} direct users, none has a word for it")
for u in order(users[i]): P(f"- {loc(u)}")
P("`grounded` finds it by `decide`-coercion of `Takes q s t l`; the others because they unfold `grounded` in a proof. `search_passes` is in the file that nothing imports.\n")
P("## L8. Direct use in other files than cli/Cli/Repo.lean")
for q in 'alike clean below many defaultBase changed'.split():
    n='Cli.'+q; us=order(users[n]); fs=sorted({file(byname[u]['module']) for u in us}-{'cli/Cli/Repo.lean'})
    P(f"- `{q}`: {len(fs)} ({', '.join(fs)}); users: {', '.join('`'+byname[u]['user']+'`' for u in us)}")
P("**None can become `private`**: each is used in at least one other file. No test uses them. Only `clean` is also used inside Repo.lean by a declaration (`join`); `alike`, `clean` and `many` also by `#guard`s there.\n")
P("""## L9. Files under `.git/mitos-*` (three names; in a worktree Git puts them in `.git/worktrees/<name>/`)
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
""")
P("""## L10. A change of cli/Cli/Lake.lean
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
""")
a=find('Mitos.Accounted')[0]; s=order(restson(a)); th=[u for u in s if byname[u]['kind']=='theorem']
P(f"## L12. {len(th)} theorems of cli/Mitos rest on `Accounted` (defined in Ledger.lean:132, not in Answer.lean)")
for u in th: P(f"- {'**direct** ' if u in users[a] else 'through others: '}{loc(u)}")
P(f"Declarations that are no theorem: {[byname[u]['user'] for u in s if u not in th] or 'none'}. {sum(1 for u in th if byname[u]['module']=='Mitos.Answer')} of them are in Answer.lean, if the question means only that file. Outside of cli/Mitos: `Better`, `complete_bisim`, `complete_traces`, `complete_stable` of cli/proofs/MitosProofs/Lts.lean (by reading; not built here).")
open(O+'truth.md','w').write('\n'.join(o)+'\n')
