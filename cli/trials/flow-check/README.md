# Trial: a proved checker behind the Go reader

This is an experiment. It never merges, and nothing here counts as accepted.

**Idea.** The Go reader works out which functions a value can be, and nobody proves that. Here it prints what it saw (the facts) and
what it worked out (the solution). A small checker in Lean tests that the solution leaves nothing out. It makes the links from it, or refuses.

| File | What it is |
|---|---|
| `Flow.lean` | The facts, what can happen when the program runs (`Step`), the checker, the theorems, and the rules `uses` and `serves` |
| `Examples.lean` | The theorem is not empty: a run that makes a call is there, and a solution without that call is refused |
| `Main.lean` | The runner. It reads a file of facts and prints `CHECKED` or `REFUSED`, with times |
| `reader.patch` | The change to `cli/readers/go` that prints the facts, and those of the gRPC registrations |
| `unknown-result/` | A program where `mitos` says a wrong `NO` |
| `drop.py` | Takes one entry out of a solution at a time. The checker has to refuse each |

## Run it

```bash
cd cli/trials/flow-check && lake build            # also prints the axioms
git apply --directory=cli/readers/go cli/trials/flow-check/reader.patch    # from the root, and only for the trial
(cd cli/readers/go && go build -o ../../trials/flow-check/reader .)
cd cli/trials/flow-check && mkdir facts
MITOS_FACTS=$PWD/facts ./reader <absolute path of a Git repository with Go code> > links.jsonl
.lake/build/bin/flow "facts/Go_module_..facts"    # one file for each module, and one .serves for gRPC
python3 drop.py "facts/Go_module_..facts" .lake/build/bin/flow
```

The path has to be absolute. With a relative one the reader reads no package and still says that it read everything.
For `unknown-result`, copy the folder to a Git repository of its own. `go run .` prints `HIT`, `mitos ask start --to target` says `NO`,
and the checker refuses the facts.

## What the theorems say

- `calls_known`: if `check` accepts, each call that can happen in a run is in the solution.
- `Rule.part_true`: then the links and holes satisfy `Part.True`, the sentence that Mitos trusts today.
- `complete_of_checked`: so what a `COMPLETE` answer lacks, no run has. It is made for one rule per unit.

Axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.

**They assume that each step of the real program is one of the facts.** Nothing checks that. "Proved" can only mean "nothing is lost
between the facts and the answer", and never "nothing in the code is missing".

## Measured, one run each, on 4 cores

- raft (hashicorp, `0f543c0`): 1,115 calls, checked in under 1 ms. etcd (`f85a0b3`), module `server`: 8,752 calls, 5 ms. All 17 modules pass.
- One entry dropped from the solution, 150 times each on raft and on etcd `server`: refused 300 of 300.
- Two bugs put into the solver of the reader: refused on etcd. A bug put into the part that makes the facts: accepted.
- The 23 cases in `eval/coverage/cases/go` and `go-uses` that `mitos` misses: **all pass**. The facts or the rule were never there.

## Open

- An unknown function can call what it is given. That is not modelled.
- Copies that the solver makes for libraries are taken as facts.
- The links are not compared with those that the reader prints today. A `YES` is not proved. There are no facts for `sends`.
- The next thing to measure: how many answers become `OPEN` if each place in the source needs a fact or a hole.
