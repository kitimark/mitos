# Friction with mitos, slice gm (a93d300d)

## Bugs
1. **`--in <file>` does not filter for Go, and the answer states something false.** The folder of the package counts, not the file.
   `mitos uses reader.hole --in cli/readers/go/library.go --use grpc` prints `COMPLETE for direct uses in cli/readers/go/library.go` and
   `7 use cli/readers/go.reader.hole directly in cli/readers/go/library.go:`, then lists lines of code.go, main.go, services.go and values.go. Nothing in library.go uses it.
   The same with code.go and values.go, with `--json`, and forward: `mitos ask reader.registrations --direct --in cli/readers/go/library.go` says `uses 17 directly in cli/readers/go/library.go`.
   The help promises "in the project or in one folder or file". TypeScript is right: `mitos uses Out.hole --in cli/readers/ts/lines.ts --use grpc` says `Nothing uses`.
2. **`uses` of a function that is handed on names functions that do not use it.** `mitos uses go.reader.code --use grpc` says `7 use cli/readers/go.reader.code directly`, with `reader.held`, `reader.connectSends`, `reader.connectServes`, `reader.functions` and `reader.registrations`. They only pass another closure of the same signature to `each`. The real one is `reader.module` line 284 (and `each`, which runs it).
   The tool contradicts itself: `mitos ask go.reader.held --to go.reader.code --use grpc` says `NO ... however far`. The heading "With the same signature, so these count as one with it" is above the list, but the list does not say which line belongs to which. In `--json` the field `of` does tell it.
   And that heading is wide: for a rename it is noise.
3. **`mitos doctor` is silent about the missing `node_modules` in cli/readers/ts.** Its help says "What the tool cannot read here, which programs it misses". It printed only Lean, packages, and one unbuilt file. `mitos ask ts/rpc.origin --direct --use grpc` did say `imports typescript, which is not found. There is no node_modules, so install the packages first`; the `uses` answers in the same state did not. `doctor` has no `--use`.
4. **`mitos doctor --use grpc` prints the whole help and exits 1** without saying which argument is wrong.

## Missing
5. Fields of a struct (G3): `mitos uses reader.dynamic --in cli/readers/go --use grpc` says `nothing is named reader.dynamic` and then `? gate-test/MitosGateTest/Suite/WorkflowNoCache.lean is not built`. Both lines mislead: the field exists, and a Lean file has nothing to do with it. It should say that fields are not read. The skill does not say it either.
6. Where a function is defined. No answer, text or JSON (`start` has only `name` and `kind`), gives the file or line of the asked function or of those it reaches. The names in Go show only the package. G4 and G9 ask "by file": I had to ask each function what it uses and take the file from there, and this fails for one that uses nothing (`place`, `single`, `values.add`).
   Related: the location next to a reached name (`cli/readers/go.values.join  cli/readers/go/values.go:189`) is the place of the use, and it reads as that of the definition.
7. "What is not used" (G8) and "what only A leads to" (G11): 188 and 165 calls in a loop. The list of names came from the error `285 things are named cli/readers/go.*. Which one?`.
8. Text search (G12): not offered. The skill could say so.
9. All call sites. For "one more parameter" (G1) each call is to be edited. Go gives one line for each function, "so read all of it". `uses reader.each` shows `279 reader.module` only; the second place, 284, is not hinted. `uses reader.code` does print `(and 284)`, so the tool can.
10. `--in` does not narrow which name is meant: `mitos uses fits --in cli/readers/go --use grpc` still offers `cli/readers/ts/implementations.fits` and the Lean `Cli.Reader.fits`.

## Noise
11. Without `--in`, no function of TypeScript gets COMPLETE: 165 of 165 were OPEN, each with 22 to 139 reasons, nearly all in `.agents/skills/...` and once more in the copy `.claude/skills/...`, code that cannot call the reader. All 188 names of Go were COMPLETE. With `--in cli/readers/ts`: 105 of 165 COMPLETE, and 123 after `npm ci`.
    What stays is mostly the same three lines, as in `uses Out.close --in cli/readers/ts`: `program.ts:87 has the parameter imported`, `values.ts:125 has the parameter unless`, `... next, and nobody knows all that its function gets`. These are callbacks that a few lines of the same class hand on; `out.close()` cannot be one.
12. `mitos uses Out.close --use grpc` adds `? eval/oracle/leandecl/lean_test.go has the word close`: the Go builtin `close(done[m])` in a test, for a method of a TypeScript class.
13. `ask --in cli/readers/go` still lists the standard library: 63 of the 93 lines for `values.solve` are `go/types...` and the like or closures, under the heading `reaches 93 codes in cli/readers/go`. `--direct` puts them under "In no file, so they count for each folder".
14. Closures appear in part: `uses reader.hole` has `reader.connectServes.func3` (765) next to `reader.connectServes` (745), but `registrations` 189 is also in a closure and is shown as `registrations`. The names `funcN` say nothing without opening the line.
15. After 10 names, `--direct` drops the source line and packs the rest in one long line (`reader.registrations`): this is where the interesting ones were.

## Wording
16. `OPEN: there can be more what it uses directly.` is not a sentence. `reaches 93 codes`, `code cli/readers/go.x` read oddly.
17. `COMPLETE ..., given lean, TypeScript's type checker, Go's type checker` on a question about one function of Go.

## Speed
First answer 16.6 s, 8.4 s after `node_modules` changed, then about 0.4 s for each call.

## What worked well
`--to` for G5, both the NO and the YES with its line; `uses` for G1, G2 and G6 in one call each; forward `--direct` for G9; G7 through the node `reader.each(visit)`, which lists all 9 places; the ambiguity message with names to paste.
