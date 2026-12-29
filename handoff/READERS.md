# Session `readers`
Read `COMMON.md` first. Reports: `round2/dr/dogfood.md`, `round1/go.md`, `round1/readers.md`, `round2/og/scale.md`, `round2/gm/friction.md`. Your files are in `round2/dr/`.

1. **Go split**, 5 files into about 35: `go-split.go`, `go-split.txt`, result in `go-split-files/`, table rows in `go-split-reader.diff`. Rerun the tool on the current code.
   Checked: identical output on this repository, shop and etcd.
2. **Lean reader split**, 2 files into 17: `lean-split.py`, `lean-split.txt`, `lean-split-imports.txt`, `lean-split-docs.py`, `lean-split-reader.diff`.
3. **Cache of reader output** (`kept` and its key in `cli/Cli/Reader.lean`): a changed file that Git ignores, a `replace => ../lib` folder or a submodule keeps an old
   `COMPLETE`, and an edit during a read is kept under the wrong tree (`round1/ask-repro/{ign,sub,race}.sh`). `treeOf` itself is in `Passed.lean`, which `checks` owns.
4. **Go: wrong `COMPLETE`**, 14 cases, `round1/go-bugs.sh`. Start with "what is not followed becomes a hole" (`round1/go-closed.diff`), then gRPC, then `can-be`. Several small PRs.
   Measure on a real project that answers do not become `OPEN` for nothing.
5. **Lean: wrong `NO`** when an elaborator of the project computes a value (R1 in `round2/dr/bugs.sh`). A false `OPEN` for a deleted file and a mix-up of `Lone.lean` with
   `sub/Lone.lean` (L6, L7), and a false user through `f._sparseCasesOn_1.else_eq` (`round2/ol/tries/else_eq`).
6. **A bound variable in a command is taken for a field** (`round2/ol/tries/bound`): needless `OPEN`. The reason "has an example or a command" is the most common one.
7. **TypeScript** T1 and T2 (`round1/readers-probes.sh`): a key with a space, and one with ` or `.
8. **P1:** a fork of Mitos beside an extension prints no holes and still shows "(proved)" (`cli/readers/proof/Check.lean`). Add a case to `Cheats`.
9. **Go:** `uses --in <file>` says "in library.go" and lists other files. If the cause is that names come without their file, fix it here. If it is in `Direct.lean`, tell
   the owner in the report, since `ask` has it on its list too.
10. **Proof:** `derive` and `acts_of_needs` (`round2/dr/theorem/`), used by the reader. That the fuel is enough is still an assumption: prove it or make it total.

Not in your list: the Lean check of the Go solver (it works, but none of the bugs is there), and real Go packages.
