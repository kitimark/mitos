# Mitos from first principles

A design proposal, not a plan. Nobody has agreed to it, and no code on `main` follows it. Written on 27 Dec 2026
against `main` at `b9fee9a`. [`Sketch.lean`](Sketch.lean) has the types and compiles with Lean alone.

**Short answer.** Keep the proved resolver. Stop proving readers for languages that have a compiler. Make the *build
unit* a first-class thing, so that an answer can say "that is all of them" and mean it. Everything else is an adapter
or a rule, and rules are data.

## 1. What the evidence says

| We believed | We measured |
|---|---|
| A proved reader makes the answer trustworthy | It makes what is read right, and reads little: 17 of 481 production gRPC calls ([results](../../reports/phase-4-results.md)) |
| A compiler's facts are too weak a base | `gofacts.go`, 322 lines over Go's type checker, gave an operation and a handler for 219 of 219 calls in Argo CD. Mitos today has 1 of them |
| The resolver is tied to our own extractors | It ran on the compiler's facts with no change to `core/` or its proofs |
| Agents need a better search | Agents found every place without it, 109 of 109, and single lookups saved nothing |
| Agents need every kind of link | Fresh agents read 33 to 86% fewer tokens on three questions that take several hops. That is three questions, chosen because the tool answers them |
| Leftover names are a problem | 0 clear mistakes in 399 commits |
| | Costly misses were in code that the agent had **not built**: `eval/score` in one gRPC change, `mitos-refute` in #1527, a nightly-only mutant case in #1656 |

## 2. Principles

1. **Answer what no single tool can.** A language server has definitions and uses inside one language. Mitos joins
   across languages, builds and repositories. It takes a language server's facts, and does not compete with it.
2. **The compiler reads.** Mitos parses a format only when no tool that defines the format can be asked.
3. **Prove the join, name the reader.** The part that is ours and that every answer uses is proved once. A reader that is
   not proved is named in each answer that rests on it.
4. **"None" is an answer only when everything that could hold one was read.** Otherwise name what was not read.
5. **A protocol is data.** gRPC, HTTP, a queue and a build system are rows of steps. None of them is a new engine.
6. **The subject is the tree on disk.** Pinned commits are for other repositories.
7. **An answer fits on one screen**, with `path:line`, and a count of what it left out.
8. **A part needs a case that happened, and a stop rule written before the test.**

## 3. Three shapes

| | A. Proved readers (today) | B. Compiler facts, proved join | C. Ask language servers live |
|---|---|---|---|
| Who reads code | Our Lean plugin, one for each form | The language's compiler | The language's server |
| What is proved | Reading and joining | Joining, and when an answer is whole | Nothing |
| New form of the same call | New model and proof | Nothing | Nothing |
| New language | Lexer, model, proof, corpus | One adapter | One client |
| New protocol | Models, plugins and rules | Rules | Code |
| "Nobody uses this" | Only for the forms that are read | Yes, with the list of unread units | No |
| Same answer again later | Yes | Yes, from stored facts | Depends on the server's state |
| What the caller must know | The question, and which forms are read | The question | Which server to ask, and how to join |

**Pick B.** A stays for formats that have no compiler. C is simpler and is right for one language, but it cannot say
when it is done, and each caller would write the join again.

## 4. The design

```text
 build tool ──► units ─────────────┐
 compiler   ──► adapter ──► facts ─┼─► engine (proved) ─► answer: evidence, unread, trusts ─► text, JSON, MCP
 YAML, …    ──► proved reader ─────┘        ▲
                                     rules (data)
```

| Module | Owns | Knows about |
|---|---|---|
| `core/` | `Fact`, `World`, `Rule`, `Answer`, the engine and its proofs | no language, no protocol |
| `readers/<language>/` | turning a unit into facts, in that language's own toolchain | one compiler |
| `rules/<protocol>` | steps, and small examples | names of relations |
| `mitos` | the store, the commands, the printer | the types of `core/` |

Each piece of state has one owner. Units come from the build tool alone. What was read comes from the reader alone. What
is missing is computed from those two, and nobody writes it down.

- **`Fact`**: in this unit, at this place, `subject` stands in relation `rel` to `object`. Names carry their kind:
  `go:pkg.T.M`, `rpc:/repo.Server/Get`, `lean:Mitos.Rules.Table`.
- **`World`**: the units, the facts, and which relations were read to the end in which unit.
- **`Rule`**: a question by name, and a list of joins. Today `Question` is a closed type in the spec, so a new one changes
  `core/`.
- **`Answer`**: `evidence`, `unread` and `trusts`. These are three separate things. Today `confirmed` mixes them.

### The theorem

`ask_whole` says: if an answer lists nothing unread, then any world that Mitos could reach by reading more gives the same
answer. `trusts_exact` says: an answer names each unproved reader that it rests on, and no other. Both are proved in the
sketch. The present core states which gaps can reach an answer, but not this, and it has no way to say that a list is
complete.

**It rests on three things that Lean cannot check:** that the build tool listed every unit, that a reader which says it
read a unit to the end did so, and that its facts are true. A second tool has to test those, as `compiler_oracle.py` does
for Go.

### Two rules on one engine

```lean
def grpc  : Rule := ⟨"answered by", "grpc",  [⟨"client-of", false⟩, ⟨"serves", true⟩]⟩
def build : Rule := ⟨"checked by",  "build", [⟨"in-unit", false⟩, ⟨"needs", true⟩, ⟨"compiles", true⟩]⟩
```

The sketch's joins are on one name. The real table also has joins on place, role and environment, which stay.

## 5. What it costs

- **A smaller claim.** The README says that extractors are accepted only with machine-checked proofs. For compiled
  languages this becomes: the join is proved, and the compiler is named.
- **A new trust boundary.** `docs/architecture.md` says never to run a project's build for an offline query, and that
  compiler data cannot be a premise. Here reading runs the toolchain, so an untrusted repository has to be read in the
  sandbox. A query still runs nothing.
- **It needs a project that builds.** A unit that does not compile is an unread unit. The proved readers work on any text.
- **One bad unit can spoil "all of them".** In Argo CD 14 files stay unread even with `gitops-engine`. If real answers
  nearly always list something unread, agents will recheck them and the gain is gone. This is the main risk.

## 6. What stays and what goes

| Part | |
|---|---|
| Resolver, its spec and proofs; JSON codec; snapshot checks against Git; `impact` and `path` | Stay |
| `GoGrpcStub`, `ProtoRpc`, `GhaUses`, `DeployBinding` | Stay. They read what no compiler explains |
| `GoGrpcClient`, `GoGrpcConn`, `GoGrpcServer`, `GoImport`, `GoEnv`, `GoMod`, `LeanImport`: 12,766 lines of Lean | Retire once a compiler adapter does at least as well on the same labels |
| The gate that accepts plugins | Shrinks to what the kept plugins need. How much is not measured |

## 7. The order, with stop rules

Not a rewrite in a new repository. Each step is useful alone, and `main` keeps working.

| Step | Shows | Stop if |
|---|---|---|
| 1. `build` on Mitos itself: which checks compile what this change touches, and which of them have you not run | The build unit is the right idea, on our own work | It misses any of the three real cases, or most warnings on ordinary changes are noise |
| 2. `ask_whole` for the real engine, and open question names | "All of them" can be said in the product | The theorem needs a condition that real tables do not meet |
| 3. The Go adapter on all 481 calls | It is not only Argo CD | Any wrong handler, or under 90% answered |
| 4. Agents on ordinary tasks, not on questions chosen for the tool | It helps | Tokens do not fall, or answers get worse |
| 5. A second language and HTTP | A protocol really is data | It needs a change in `core/` |
| 6. Retire the seven readers | Less to maintain | The labels get worse |

Steps 1 and 2 need no decision. Before step 3 the owner decides the smaller claim and the new trust boundary.
