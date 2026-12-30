# Trial: account for each place

An experiment, and not for `main`. The readers say "I read this kind of link" whatever they covered, so a form of code that nobody thought of gives a
wrong `NO`. Here a second walk, apart from the rules, lists each place where code is named, called, put or handed over, and says which way is
owed. If the printed links do not lead there, that is a hole, and the answer is `OPEN`.

| Path | What |
|---|---|
| `ts/account.ts`, `go/account.go` | the walks. The Go one has only values that go to a library, `init`, and functions without a body |
| `ts/reader.patch`, `go/reader.patch` | the changes of the readers that call them |
| `eval/graph.mjs` | answers from the lines of a reader, as `mitos ask` does. `check.mjs` compares it with mitos |
| `eval/programs.py`, `programs.mjs` | write small programs, and run them to see who is right. `parts.json` has the parts |
| `eval/from-issues.txt`, `random-*.txt` | the programs that were measured. The number is the seed they were drawn with |
| `eval/gocases.mjs` | the same for `eval/coverage/cases/go`, also with VTA |
| `eval/curve.mjs`, `why.mjs`, `top.mjs`, `real.mjs` | the cost, and what the holes are |
| `eval/ctx.py` | what a `main` reaches if a step into a package that it does not import is dropped (#1963) |
| `vta/`, `eval/vta2.mjs` | the edges of VTA of golang.org/x/tools, and those that mitos lacks |

## Run

It needs Go, Node 22.18 or later with npm, Python 3 and Git. `$b` is a new folder, and `$e` is `cli/trials/account/eval`.

```bash
cli/trials/account/build.sh $b
python3 $e/programs.py $b/p --seed 99 --each 3          # or --set random-4242.txt. About 1 minute for 130 programs
node $e/programs.mjs $b/p $b/ts-old/js/main.js $b/ts/js/main.js     # name, truth, today, with the walk, why
node $e/gocases.mjs $b/go-cases eval/coverage/cases/go $b/go/reader $b/vta/vtacheck
node $b/ts/js/main.js <checkout> > new.jsonl            # SKIP='\.(spec|test)\.' leaves files out, KINDS=put,list takes only these kinds
ACCOUNT=1 $b/go/reader <checkout> > new.jsonl           # without ACCOUNT it is the reader of today
GO=1 NOPB=1 node $e/curve.mjs new.jsonl "" 120 '^(?!.*(pb\.[^/]*$|tests/))'     # GO=1 only for Go. NOPB=1 leaves out what protoc made
$b/vta/vtacheck <absolute path of a checkout> > vta.tsv && node $e/vta2.mjs new.jsonl vta.tsv
python3 -I $e/ctx.py <checkout> old.jsonl <folder of a module>...
```

## Measured (raft 2acdff9, etcd ebc7944, Argo CD b6d8252, Renovate d20d23f, Hono f3428ad)

- **Known misses:** all 17 for TypeScript, 16 of 19 for Go and 3 of 3 for gRPC become `OPEN`. The four in `go-uses` do not. `unary-apart` gets worse.
- **Programs from issues:** 54 of 60 wrong answers become `OPEN`. The walk was tuned on them.
- **Random programs:** before any tuning on them it caught 28 of 42. With the code of this folder: 33 of 33 (4242) and 36 of 36 (777), but
  these use parts that it was tuned on, or that its author chose. So 67% is the better guess for a form that nobody thought of.
- **Cost for TypeScript, `OPEN` of 120 names forward:** Argo CD 49 to 53, Renovate 68 to 74, Hono 31 to 37. `--back` is `OPEN` for all, also without the walk.
- **Cost for Go, forward:** 0 today. With what a library can ask for: raft 40, etcd 24, Argo CD 30. With all kinds: 61, 57 and 77. Nearly all that were looked at are needless.
- **Real wrong answers found:** `import()` in Renovate, and `init` before `main` in Argo CD.
- **VTA:** finds 6 of the 19. Of about 12,400 direct edges in raft and etcd mitos lacks 4, which look like another name for package variables.
- **Programs as context:** what the `main` functions reach shrinks by 34% (etcd) and 36% (Argo CD).

The numbers for projects are from one run each, and from states of the code shortly before this one.

## Open

- A walk shares the blind spots of who writes it. Each miss was a place that a filter of the walk had called "no code".
- The narrower a hole, the more the walk is a second copy of the rule. A list of assumptions, such as "sort calls only Len, Less and Swap", may be better.
- `account.go` crashes on code that does not type check, such as the case `package` as `gocases.mjs` sets it up. On Argo CD it takes 7 times as long as the reader alone.
- Renovate with its tests ran out of memory once, and once hit a limit of TypeScript. Use `SKIP`.
- Function values between functions of the repository are not walked in Go.
