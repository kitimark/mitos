| id | what is wrong | where it went wrong (traced) |
|---|---|---|
| P1 | An edit of the same size in the second of the last `git add` keeps the old tree id: `mitos run` says PASSED, `ask` answers about the old file | `Passed.lean` `treeOf` copies the Git index with a new mtime, so Git trusts its stat data |
| P2 | `mitos run $'bash bad.sh\ntrue'` passes, then `mitos run 'bash bad.sh'` is PASSED without a run | `Passed.lean` `keepPass`/`passed`: a text file, one line for each pass, the command is written with its line break |
| P3 | A pass stays valid after an ignored file or a file in a submodule changed | `treeOf` is the Git tree. A command reads more than that |
| P4 | Reader output kept for an old state: ignored Go file, `replace => ../lib`, submodule | `Reader.lean` cache key: files known to Git. The Go tool reads more |
| P5 | An edit during a read, put back afterwards, keeps a wrong output for that tree | `Wired.lean`: tree id is taken before the read and not compared after |
| P6 | `run --before --base <typo>` uses HEAD | `Before.lean`: a failed lookup falls back to HEAD |
| P7 | `run --before` runs in a copy that an earlier command changed | `Before.lean` keeps the folder and does not reset it |
| K1 | `lake lint` counts as a build, so `lake build` is left out and `run` says PASSED | `Ci.lean` puts lint and build in one class of command |
| K2 | `lake build A; ./tests.sh` counts as only a build and is left out | `Show.lean` `onlyBuilds` looks at the text of the command |
| K3 | `lake build A --wfail || true` stands in for `lake build` | `Show.lean` `strictOf` looks at the options and not at `|| true` |
| K4 | The left-out check was the only one that reads a changed lakefile | `Show.lean` `covers` compares compiled files and ignores the files read directly |
| K5 | Of a row with two commands, only the first one's folder counts | `Table.lean`: `head?` of the commands |
| K6 | A package in a folder named `checks` loses its imports | `Facts.lean`: files and checks are both strings in one name space, told apart by a prefix |
| K7 | `lean-toolchain` above the package is read by no check | `Facts.lean` looks only in the package's folder |
| K8 | Targets `@a/A`, `+Mod`, `A/File.lean` are dropped | `Lake.lean` `buildOf`: a target of unknown form gives no root and no `unknown` |
| K9 | With a TOML and a `lakefile.lean`, or `target` declarations, one is dropped | `Lake.lean`: reads the first form that it finds |
| K10 | CI runs `timeout 60 $X run`, `ci/$X.sh`, `env -i $X`, backticks, `{ run: … }`, `os.system(…)`: the answer is COMPLETE | `Scripts.lean`/`Shell.lean`/`Ci.lean`: a form that the text reader does not know yields no command, and nothing says so (15 forms) |
| K11 | A script name that fits two files is dropped | `Scripts.lean` `Files.find`: `none` for both "no file" and "two files" |
| K12 | `checks Search.lean` says COMPLETE, "only read", and no check compiles it | `mitos.toml` has `reads = ["cli/**"]`; the answer has "builds" and "reads" but does not warn if no check builds a Lean file |
| C1 | `[link]` in place of `[[link]]`, `back = "true"`, `never = ["a", 5]` are ignored | `Config.lean`: a value of the wrong kind is treated as absent |
| W1 | A relation that no line of a reader reports counts as read | `Wired.lean` `apart`: adds a part that says "read" for each relation the reader did not mention |
| W2 | A `name` line with a `hole` key, or a `read` line with `from`, loses the hole or link | `Found.lean` `parse`: takes the first key that fits, ignores the other keys |
| W3 | A lost call whose `to` is not exactly as asked is dropped | `Wired.lean`: string equality |
| W4 | A name listed with two files counts only for the last | `Found.lean`: map from name to one file |
| W5 | Python files plus hand-written links: COMPLETE though no code was read | `Wired.lean`: units come only from readers that ran |
| W6 | TypeScript without `tsconfig.json` and JavaScript is never read, and nobody says so | `Reader.lean`: a reader is turned on by a file; no reader, no unit |
| D1 | `if !Ready()` in a Go test: use not seen, COMPLETE | `Code.lean`: `!` counts as a letter of the word, as in Lean names |
| D2 | A module named `example.com/nats.go`: callers through an interface lost | `Direct.lean`: takes the text before the last `.` of a name as its folder |
| D3 | A function after `where`: "Nothing uses it" | `Direct.lean`: its name is `closure.go`, and the user `closure` counts as itself since both are cut to the declaration around them |
| D4 | A Go test is the only user: "Nothing uses it" | `Direct.lean` `unread`: decides which unread files matter by the file endings that some link has |
| D5 | `uses cli/Mitos/Views.lean`: "Nothing uses it", four files import it | the name of a file exists as a source of links, and imports are not a relation here |
| D6 | `uses reader.hole --in library.go`: says "7 in library.go" and lists other files | `Direct.lean`: the file of a Go name is unknown, so it counts as in each folder, and the heading does not say so |
| D7 | Two uses on one line: JSON names the wrong function in `of` | `Direct.lean`: key for "seen" lacks the function |
| D8 | A recursive function does not list itself | `Direct.lean` drops the start itself on purpose |
| G1 | Go: server registered through an interface method: no `serves`, COMPLETE | `services.go`: follows only direct calls of the function that registers |
| G2 | Go: `Methods: ms` with a variable: no `serves` | `services.go`: reads a literal, else nothing |
| G3 | Go: `reg := s.RegisterService; reg(…)` | `services.go`: static callee only |
| G4 | Go: `Invoke` on the project's own wrapper with a constant operation: no `sends` | `code.go`: `Invoke` counts only on grpc's own type |
| G5 | Go: the same through an interface of the project | the same |
| G6 | Go: `struct{ getter; putter }{}` as an interface: no `can-be` | `code.go`: goes over named types only |
| G7 | Go: constraint `interface{ ~int; Value() }`: no `can-be` | `code.go`: skips interfaces with type sets |
| G8 | Go: method of an embedded function type: value lost | `values.go`: receiver flow takes the type of the outer struct, which holds no function |
| G9 | Go: the same behind an interface | the same |
| G10 | Go: `new(f)` of Go 1.26 | `values.go` `builtin`: default gives nil, which means "no function" |
| G11 | Go: `panic(f)` then `recover()` | the same default |
| G12 | Go: `x.(struct{ f func() }).f()` | `values.go` `of`: default gives nil |
| G13 | Go: a function that hands over only itself is missing in the group "kept as values" | `code.go`: skips a use of the function in itself |
| G14 | Go: `main` does not lead to `init` | no rule for it, not listed as a limit |
| L1 | Lean: a value computed by the project's own `elab` leads nowhere: NO | reader takes the names in the compiled term; the elaborator leaves none; no hole |
| L2 | Lean: deleted file, not committed: needless OPEN | `Files.lean`: list from the Git index |
| L3 | Lean: `Lone.lean` and `sub/Lone.lean`: two things named one | `Files.lean`: compiled file found by the end of its path |
| L4 | Lean: `variable (n : Nat)` opens `uses S` with a field `n` | reader matches by the word, without scope |
| L5 | Lean, now fixed (5 of them): module with a quoted name, `open K in attribute`, indented `macro`, a comment sign in an interpolated text, a file that Git ignores: COMPLETE | `Files.lean`: a text form not known gave nothing |
| T1 | TypeScript: `x["get put"]()`: COMPLETE | `out.ts`: a group key is made by joining words with a space |
| T2 | TypeScript: key `"get or put"`: reader fails | `out.ts`: group name made by joining with " or " |
| X1 | A fork of Mitos beside an extension prints no holes and shows "(proved)" | `Check.lean`: trusts a module by its name |
| X2 | CI does not compile `Search.lean`, whose theorem the README promises | `lakefile.toml`: target list; nobody imports the module |
