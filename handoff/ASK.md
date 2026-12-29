# Session `ask`
Read `COMMON.md` first. Reports: `round2/dl/dogfood.md`, `round1/core.md`, `round1/ask.md`, `round2/ol/scale.md`, `round2/lm/friction.md`. Your files are in `round2/dl/`.

**Fixes first**, each with a case:
1. `if !Ready()` in a Go test hides the use, and with a module such as `example.com/nats.go` callers through an interface are lost: `fix-direct.patch`, `bug-not.sh`, `bug-root.sh`.
2. A function after `where` or `let rec` gets "Nothing uses it" (`round2/ol/tries/where`; `Wired.direct` drops a user if `t == whole start`).
3. A Go test that is the only user: "Nothing uses it" (`round2/og/mini/gotest`; `Wired.unread` looks only at file endings that a link has).
4. `mitos uses cli/Mitos/Views.lean` says nothing uses it, though four files import it. Answer it or say that files are not followed.
5. `uses reader.hole --in cli/readers/go/library.go --use grpc` says 7 uses in that file and lists others. If the cause is in the Go reader, leave it to `readers` and say so.
6. The JSON field `of` names the wrong function if one line uses two (`round2/og/mini/go2`).
7. `mitos.toml`: a key or a value of the wrong kind is ignored: `[link]`, `back = "true"`, `never = ["a", 5]` (`round1/ask-repro/{more,toml}.sh`). Make it an error.
8. A relation that a reader never reports counts as read, and lines with a hole can be lost (B3 to B7 in `round1/ask.md`).

**Moves:** `Mitos/` into 16 files (`core-split.py`), then `Wired`, `Direct`, `Main` into `Commands/` (`dl-split.py`), in this order.

**Proofs** (`proto/`, and `proto-split/` for the split code), used by the real program:
`decide_no` and `walk_sound`; `wired` as `gather` (IO) and a pure `assemble` that loses nothing; `Homes` with `region_wide`, and `users_all`;
`Found.parse` through facts, with `Found.part_true`. Last, one file with the end-to-end statements for the owner to review.

Leave alone: #1814 (each line of a use), #1831 and #1805 are open issues of their own. Do not change what `must` with several names means, or `COMPLETE` for links
written by hand without a reader: list both for the owner to decide.
