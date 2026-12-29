# Do the bugs of `cli/` come from missing proofs or from a wrong abstraction?

**Neither by itself. The core is right, and what it is told is wrong.** No bug of the 57 is in a proved function, and 35 make the trusted sentence `Part.True` false: a reader says
"I read this" and lost something. More proofs about `cli/Mitos/` would find none of them. The largest group has one bad habit: at the border, "I do not understand this" and
"there is nothing" are one value. But 21 of the 57 need a fact about Go, Lean, Lake, Git or a shell, where neither a proof nor a type helps.

**Recommended: no new abstraction.** Keep one rule, *what reads an input from outside returns a value or an error, never a default*. Most of `cli/` follows it in the open stacks. Make
the shared TOML getters follow it too. I also built the larger design. It works, and it does not carry its weight.

## The 57 bugs by cause

The rule (`RULE.md`) came first. A second agent sorted blind. We agree on 43 of 57 (kappa 0.70), and on 21 of 27 older bugs that are not in the table (0.72).

| Cause | Agreed | Me / other | Agreed bugs |
|---|---|---|---|
| Silent: input not understood, taken as "nothing" | 13 | 20 / 13 | P6 K8 K9 K10 K11 C1 W2 W6 D4 G2 G3 G10 G11 |
| Identity: two things, one string | 8 | 11 / 9 | P2 K6 W4 D2 D3 D7 T1 T2 |
| Unknown rule of the outside world | 7 | 9 / 13 | K7 D1 G6 G8 G9 G14 L1 |
| Claim: one thing accepted for another | 6 | 6 / 11 | K1 K2 K3 K4 W1 X1 |
| Kept result used for another state | 5 | 6 / 5 | P1 P3 P4 P5 P7 |
| Plain slip or missing job | 4 | 5 / 6 | K12 D8 G13 X2 |
| We disagree | 14 | | K5 W3 W5 D5 D6 G1 G4 G5 G7 G12 L2 L3 L4 L5 |

- **Would a proof have found it?** Of the core: 0. Of the faulty function alone ("no item is dropped"): 20 where both say so. That is an upper bound, since a law is easy to state once the bug is known.
- **Would a type have made it impossible?** Both say yes only for K6 and D2. We agree badly here (kappa 0.22), so do not build on it.
- **Neither, for both of us:** P1 P3 P4 P7 K2 K3 K7 K12 D1 G4–G9 G14 L1 L2 L4 X1 X2.

**The hypotheses.** (1) holds. (2) Silence holds as a cause and is weak as a cure: it pays where the list of forms is short and closed. (3) Identity holds, and an injective key where one is
made is enough. (4) Evidence holds for about 5, but one has to know what Git or a tool reads. (5) Claims hold for 6 to 11, and each needs its own rule. (6) holds: 14 to 19 are unknown rules or slips.

## Prototypes (one run each)

| Design | Right without a rule for each | New wrong answers found | Needless `OPEN` | Lines | Proved |
|---|---|---|---|---|---|
| **Closed reading**, Lean: each key, line kind and target ends as a fact, unknown, or "nothing, because" | K8, C1, W2 (K9 took a rule) | 5 | 0. 39 answers on this repository, Batteries and Mathlib keep their bytes | +263 −92 | yes, of the `buildOf` that runs. All 30 suites pass |
| **Closed commands**, CI: a program that is not on a list of about 100 is unknown | 6 of 14 forms of K10 | – | this repository goes from `COMPLETE` to `OPEN` with 71 reasons | +17 −1 | no |
| **Claims**, Go: each mention of a function is used by a rule of that relation, or is a hole | 5 of 14 (A alone 2, B alone 3) | 0 in 22 new forms | 0 on etcd, Caddy, Go kit, Cobra (same bytes), 16 holes in grpc-go | +111 −3 | no |
| **Injective keys**, TypeScript | T1, T2 | – | not measured on a large project | +6 −4 | no |
| **Compare with a real run**, Go | sees 7 of 14, no expectation by hand | 1 in the same 22 | none, it is a test | 184 | no |

- The designs were written with the bugs in view. So I wrote new cases afterwards. Real builds by `lake` judged the targets, and a real run judged Go.
- **Why claims do not pay:** the `readers` stack repairs 13 of the 14 with real links (the last, `init`, is a written limit). A hole would only have opened the answer.
- **The run does not see** gRPC operations, calls by a library, `init`, or code that does not run.

## What is still wrong in the open stacks

`checks-cases.sh`: on `main` 12 of 17 are wrong. On the head of `checks` (#1875) 7 are, of which `ask` repairs 3 (#1848). With the closed reading, 0. The 4 that are left are the first two points here:

1. **Keys of `mitos checks` of the wrong kind** are dropped, and the answer is `COMPLETE`: `reads = ["**", 5]`, `pr = "false"`, `skip = [{…}]`. #1848 wrote strict getters of its own in
   `Config.lean` and left the shared ones lax. Here the abstraction is what is wrong, and it made one bug twice.
2. **`extraDepTargets`** in a lakefile: a changed C file that it builds leads to no check, `COMPLETE`.
3. **Go:** `reflect.ValueOf(&g).Elem().Set(…)` and then `g()`: `COMPLETE` without the function. It is rare, so a line under the limits is enough.
4. **Not said:** CI runs `go test ./...`, no row has it, and `mitos checks x.go` says `COMPLETE`. Only commands of Lake, scripts and variables are looked at.

## What the stacks should change, in this order

1. **`checks`, after #1848 has landed:** move its strict getters into `Toml.lean` in place of `str?`, `strs?` and `tables`, use them for the table of checks and the lakefiles, and delete the copy.
2. **`checks`:** open the answer for `extraDepTargets`.
3. **`readers`:** add the limit for `reflect`. The run as a suite is optional. **`ask`:** nothing.

Stop there. No types for names and commands across `cli/`, no general "fate" type, no list of harmless programs.

**Not solved by any of this:** unknown rules of a language, claims about shell commands, what a command reads outside of Git, and rows of `mitos.toml` that are too narrow. Tests against the real
tool (`Targets` does it for `lake build`) and written limits are the honest answer there.

**To repeat it:** the patches apply to 5ef25154 with `git apply`. `agree.py` prints the agreement. The 14 Go cases and variants A and B are in the handover branch.

**Added afterwards, on the owner's decision:** `ci-note.patch` is for the head of the `checks` stack (#1882, 378cef35). `mitos checks` names the commands of CI for other tools that no row has, and the
answer stays as it is. This is point 4 above. It knows about 33 tools by name, so one that is missing only loses a line.
