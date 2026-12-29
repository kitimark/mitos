# Wrong answers of `cli/` in its issues and merged fixes that `why/bugs.md` does not have

Not used when the classes were written. 27 rows, one for each separate fault. #1805 (H26) and #1829 (H27) are still open.

| id | source | what was wrong | where |
|---|---|---|---|
| H1 | #1704 | A hand-written link names a function that no code has. The walk stops there: COMPLETE | `Wired`: the ends of a hand link were not looked up |
| H2 | #1705 | `checks` lacks a script that CI starts (only `lake` commands in `.github/` were read): COMPLETE | `Scripts` |
| H3 | #1709 | An extension runs `@[implemented_by quietly]` code and the answer says "(proved)" | `Check`, `Extension` |
| H4 | #1724 | 53 `def main` are one entry. A user is shown in the wrong file | Lean reader: one entry for each name |
| H5 | #1733 | A `match` helper that Lean shares counts as a use of the declaration that it is named after | Lean reader |
| H6 | #1781 | `import Main` of test data leads to each `Main.lean` of the repository: needless OPEN | Lean reader, module to file |
| H7 | #1752 | Two calls at once write one temporary file: "nothing is named" | `Reader`: fixed name `tmp-<file>` |
| H8 | #1755 | The reader is stopped by a signal, and `ask` says "nothing is named" | `Reader`, `Ask` |
| H9 | #1769 | Go: a function called through a field or parameter is missing: COMPLETE | Go reader: a call with no static callee gave nothing |
| H10 | #1776 | Go: a method that only a library calls is missing: COMPLETE | Go reader: no link into a library and back |
| H11 | #1790 | Calls that an extension asks for are missing if a package does not compile: COMPLETE | Go reader printed no line for it |
| H12 | #1791 | JavaScript without `tsconfig.json`: the reader does not start and nobody says so | `Reader` |
| H13 | #1794 | Lean: `@[to_additive b] def a`: a change of `a` breaks users of `b`, not listed: COMPLETE | Lean reader: nothing in `b` names `a` |
| H14 | #1780 | `lake build --wfail` is left out next to `lake build T`: PASSED | `Show.covered` did not look at options |
| H15 | #1780 | `PASSED on exactly these files: 0 of 0` | `Run` |
| H16 | #1788 | `setup` drafts `lake exe mk_all --check` without its option, and the draft then writes files | `Ci.commandsOf` drops options |
| H17 | #1801 | Go: what a kept function sends is tied to the code that keeps it: COMPLETE for the caller | Go reader: `sends` starts at the enclosing declaration |
| H18 | #1801 | Go: a wanted function that is named and not called is printed without `args`, the extension fails: needless OPEN | reader and extension |
| H19 | #1802 | The word `GRPCRoute` or `grpc` in a report counts as use of gRPC: needless OPEN | TypeScript reader: text search |
| H20 | #1802 | The TypeScript package `util` and the Go folder `util/` are one: needless OPEN | group of names by folder |
| H21 | #1804 | Go: `run(f)`: what one caller hands over counts for each caller: a wrong YES | Go reader and walk: one state for each name |
| H22 | #1807 | Go: a streaming client reaches all handlers of the server: a wrong YES | Go reader: a mention of the description is a use of all of it |
| H23 | #1826 | Lean: a coercion or an instance that is unfolded leaves no trace: COMPLETE | Lean reader |
| H24 | #1775 | A `[[rule]]` with a `*` says `[holds]` while a file that could have such a name was not read | `Ask`/`Rules`: names from what is listed only |
| H25 | #1797 | A Go module that does not load opens all answers about all others | Go reader: hole without ends |
| H26 | #1805 | etcd: a write goes through the Raft log, and `ask --to` says NO | not followed, and the answer did not say so |
| H27 | #1829 | `reads` of a row in `mitos.toml` is too narrow: COMPLETE without the check | the program believes the row |
