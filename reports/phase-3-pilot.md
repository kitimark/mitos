# Phase 3 pilot evidence

**Report for [#677](https://github.com/kitimark/mitos/issues/677) · 17 December 2026 · Graph at [e081d11](https://github.com/kitimark/mitos/commit/e081d1169d1e63b70c573198bf40e0419f566197)**

At the original cutoff, two of the three new pilot plugins had merged with paranoid records. [GhaUses](https://github.com/kitimark/mitos/pull/1218) finds workflow references and [GoImport](https://github.com/kitimark/mitos/pull/1225) connects exact Go imports to module declarations. [GoEnv](https://github.com/kitimark/mitos/pull/1224) stalled while verifying its locked model and [merged on a later attempt](#goenv-follow-up). The [plan](https://github.com/kitimark/mitos/blob/e081d1169d1e63b70c573198bf40e0419f566197/plan/phase-3.md) counts a documented stuck outcome for the third pilot. GoMod and ToyRequire are baseline plugins.

**What changed in the graph?** Across 13 pinned repositories, GoImport added 1,396 source references to 17 existing cross-repository pairs. It added no new cross-repository pair. The two new pairs were self-references. The strongest reason to keep imports in this sample is to help a maintainer find the source behind a dependency.

## GoEnv follow-up

**18 December 2026** · [Merged tree](https://github.com/kitimark/mitos/commit/12d416bf0073929f6c8863ee402d2920d1099af6) · [Acceptance record at that commit](https://github.com/kitimark/mitos/blob/12d416bf0073929f6c8863ee402d2920d1099af6/examples/acme/accepted/GoEnv.json) · [CI](https://github.com/kitimark/mitos/actions/runs/50177116494)

All three pilots now have paranoid acceptance records. After a second timeout, an independent author simplified the locked model’s adequacy proof in [#1230](https://github.com/kitimark/mitos/pull/1230). [#1231](https://github.com/kitimark/mitos/pull/1231) then verified GoEnv and fixed three real-file timeouts by sharing import positions and skipping the import search when no reader name occurs. The final non-root author run passed all eight gates with `--paranoid --record` in 222 seconds including startup. The limit stayed at 540 seconds.

**Graph impact.** GoEnv found 891 reads of 478 distinct keys in 420 files. All 891 are unresolved because the graph has no `env` provider. The five-plugin scan retained all 201,397 previous facts and 2,715 derivations after accounting for renumbered facts. All 202,288 spans matched the pinned Git blobs and all 20 designated pairs matched. All 57,959 worker inputs completed with no timeouts or refusals. Each Go extractor skipped the same 11 symlinks and five oversized files.

**Cost.** One local run on the same 13 repositories with cached workers and clones took 1,088.66 seconds. GoEnv took 522.76 seconds and GoImport took 529.32 seconds, including sandbox launches over 28,856 files each. To repeat it, use the [graph commands below](#reproduction-and-cost) at the merged tree with `--jobs 4`. The earlier four-plugin graph and timings below describe the original cutoff.

**Oracle comparison.** The final plugin emitted 37 facts for 36 distinct case-key pairs across 23 cases. Twenty cases matched before triage. The [six differences](https://github.com/kitimark/mitos/issues/997) remain open. Gate 7 used the existing triage rows.

## Author attempts

[PR #1223](https://github.com/kitimark/mitos/pull/1223) documents measurement for any model provider. Report output plus cached input reads when both
counters cover the attempt. The new local author sessions use OpenAI Codex. Their host
does not expose per-author token counters. The token totals for these sessions are
unavailable. Historical Claude results retain their original measurement and source. Both new authors started after the relevant model merged. Neither wrote its model. Both built only through the non-root author sandbox.

| Convention | Attempt and source | Outcome | Accept runs | Wall time | Output + cache-read tokens | Runs in order |
|---|---|---|---:|---:|---:|---|
| GoImport | [1](https://github.com/kitimark/mitos/pull/1199) · [CI](https://github.com/kitimark/mitos/actions/runs/49543096624) · [metrics](https://github.com/kitimark/mitos/pull/1214) | Stuck | 1 | 17 min | 9,087,736 | Gate 2, thread creation failed under the address-space limit before judgment |
| GoImport | [2](https://github.com/kitimark/mitos/pull/1225) · [CI](https://github.com/kitimark/mitos/actions/runs/50085655714) | Merged | 3 | 44m 50s | Unavailable | Two timeouts during gate 7, then a paranoid pass with a record |
| GhaUses | [1](https://github.com/kitimark/mitos/pull/1218) · [CI](https://github.com/kitimark/mitos/actions/runs/49829169561) | Merged | 4 | 32 min | 2,100,568 | Pass, no verdict at 540 seconds after gate 1, paranoid pass in 517 seconds, paranoid record pass in 533 seconds |
| GoEnv | [1](https://github.com/kitimark/mitos/pull/1224) · [CI](https://github.com/kitimark/mitos/actions/runs/50062174941) | Stuck | 4 | 53m 56s | Unavailable | Two gate 2 errors, Lean kernel pass, timeout during the independent model check |
| GoEnv | [2](https://github.com/kitimark/mitos/pull/1231) after [#1229](https://github.com/kitimark/mitos/pull/1229) | Stuck | 2 | 13m 38s | Unavailable | Paranoid model timeout, then a Lean-only diagnostic pass |
| GoEnv | [3](https://github.com/kitimark/mitos/pull/1231) after [#1230](https://github.com/kitimark/mitos/pull/1230) | Merged | 8 | 102m 52s | Unavailable | Paranoid pass, three gate 2 rejections, Lean pass, paranoid pass, Lean pass, final paranoid record |

Attempt 3 includes the graph scans that exposed the per-file timeouts. The independent model author’s diagnostics are separate from the plugin attempts.

[#1206](https://github.com/kitimark/mitos/pull/1206) addressed the address-space problem. [#1222](https://github.com/kitimark/mitos/pull/1222) then changed the GoLex proofs without widening gate 2. Its model author reported a paranoid pass of the recovered GoImport draft in 265 seconds. That diagnostic did not add a plugin or a record. It does not count as an independent second author attempt.

## GoImport and GoEnv author runs on a5aa048

Both authors used OpenAI Codex. GoImport resumed the unmodified source from #1199 at 12:23:44 UTC and finished at 13:08:34 UTC. GoEnv started at 12:23:59 UTC and finished at 13:17:55 UTC. Only the third GoImport run produced a record. Both branches retain the 540-second limit.

| Author | Run | Sandbox result | Duration |
|---|---|---|---:|
| GoImport 2 | 1 | Paranoid. Gates 0–6 passed, policy timeout before the corpus verdict. No record. | 545 s |
| GoImport 2 | 2 | Paranoid. Gates 0–6 passed again. Timeout during gate 7. No record. | 545 s |
| GoImport 2 | 3 | Passed gates 0–7 with all independent kernels. Wrote the paranoid record. | 505 s |
| GoEnv 1 | 1 | Gate 2 rejected an unsolved implication in `entry?_eq_some`. | 400 s |
| GoEnv 1 | 2 | Gate 2 rejected the revised negative branches because of a syntax error. | 274 s |
| GoEnv 1 | 3 | Passed gates 0–7 with the Lean kernel. All six triage rows used. | 315 s |
| GoEnv 1 | 4 | Paranoid. Gates 0 and 1 passed. The 540-second limit stopped the model adequacy check before the plugin. No verdict or record. | 544 s |

GoEnv’s author stopped because the blocking step precedes the plugin. In run 4 the examples comparator took about 82 seconds. The adequacy check spent about 125 seconds compiling the model, 166 seconds in the paranoid Lean checker and at least 130 seconds in `lean4lean` before timeout. These are samples from a single run. Neither the model nor the sandbox is in the author’s scope. This was a resource limit, with no model counterexample. The attempt ended before the six-hour or 40-run maximum.

The run times include the launcher.
The two independent authors shared one build slot. Waiting for the other author counts
toward elapsed time and is separate from each invocation's duration.

## Baseline before GoImport

The [17 December nightly graph job](https://github.com/kitimark/mitos/actions/runs/50024249499/job/154205238546) used 16b068c. Its [graph artifact](https://github.com/kitimark/mitos/actions/runs/50024249499/artifacts/17102154375) contains 13 repositories, 247 file results, 6,701 admitted facts, 456 edges and 6,121 unresolved requirements. There were no skipped files or refused readings. The 13 designated GoMod files matched their pins. I compared the designated pairs to `run/pinned-pairs.tsv` as sets and found all 20. The job reported zero mismatches in 6,701 source spans. The two next-toolchain canaries failed separately.

| Extractor | Files read | Facts | Unresolved requirements | Edge derivations |
|---|---:|---:|---:|---:|
| GoMod | 124 | 5,928 | 5,348 | 456 |
| GhaUses | 123 | 773 | 773 | 0 |
| ToyRequire | 0 | 0 | 0 | 0 |

That baseline graph covers 47 distinct ordered repository pairs including self-pairs. The 20 designated pairs form a narrower benchmark. GhaUses produced facts in 120 files across ten repositories. No provider has the identity kind `gha-uses`, so these reads added zero pairs and zero supporting derivations to existing pairs. The earlier [runner measurement](https://github.com/kitimark/mitos/pull/1116) reported 195, 193 and 165 seconds, with peak memory about 1.55 GB for the largest process. That measurement predates GhaUses.

## GoImport on all 13 pinned repositories

The runner exited 0 on the tree that merged as [e081d11](https://github.com/kitimark/mitos/commit/e081d1169d1e63b70c573198bf40e0419f566197). All 13 designated module files matched their pinned bytes and the 20 designated pairs matched [the expected set](https://github.com/kitimark/mitos/blob/e081d1169d1e63b70c573198bf40e0419f566197/run/pinned-pairs.tsv). Across all module files, GoMod and GhaUses facts agreed with the earlier nightly artifact after removing graph-local IDs.

| Extractor | Files read | Facts | Unresolved requirements | Edge derivations |
|---|---:|---:|---:|---:|
| GoImport | 28,856 | 194,696 | 192,437 | 2,259 |
| GoMod | 124 | 5,928 | 5,348 | 456 |
| GhaUses | 123 | 773 | 773 | 0 |
| ToyRequire | 0 | 0 | 0 | 0 |
| **Total** | **29,103** | **201,397** | **198,558** | **2,715** |

GoImport skipped 11 symbolic links in etcd and five files above the runner’s 1 MiB limit, one in argo-cd and four in kubernetes. No reading was refused. The repository’s `run/check-evidence.sh` exited 0 with 201,397 spans compared and zero mismatches. Its `tail` processes printed broken-pipe warnings when `head` stopped at the requested span length. A separate check read all 201,397 spans from their pinned Git blobs, joined requirements to providers by exact identity kind and key and compared every resulting fact-ID pair and unresolved ID with the graph. All 2,715 derivations and the unresolved set matched.

### Which relationships changed?

The graph still has 38 distinct pairs between different repositories. GoImport adds evidence to 17 of those pairs, with 1,396 import occurrences. Of the 20 pairs in the designated GoMod benchmark, 15 also have exact import evidence somewhere in the requiring repository. The other two supported pairs, go-redis → zap and kubernetes → etcd, were already present through other module files.

| Requiring → providing | GoMod derivations | GoImport derivations | Of which in `_test.go` |
|---|---:|---:|---:|
| argo-cd → cobra | 2 | 83 | 12 |
| argo-cd → go-redis | 1 | 18 | 5 |
| argo-cd → grpc | 1 | 67 | 13 |
| argo-cd → kubernetes | 26 | 1 | 0 |
| etcd → cobra | 9 | 57 | 0 |
| etcd → grpc | 12 | 53 | 11 |
| etcd → zap | 10 | 207 | 35 |
| gh-cli → cobra | 1 | 275 | 19 |
| gh-cli → grpc | 1 | 5 | 1 |
| go-redis → zap | 1 | 1 | 0 |
| kubernetes → cobra | 18 | 237 | 22 |
| kubernetes → etcd | 31 | 54 | 20 |
| kubernetes → grpc | 18 | 139 | 15 |
| kubernetes → zap | 11 | 121 | 1 |
| tailscale → zap | 1 | 71 | 32 |
| traefik → go-redis | 1 | 3 | 1 |
| traefik → grpc | 1 | 4 | 2 |
| **Total GoImport across repositories** | | **1,396** | **189** |

Including self-references, the ordered pair count rose from 47 to 49. GoImport added cobra → cobra (11) and tailscale → tailscale (4). It supplied 848 more derivations for six existing self-references, in etcd (218), go-redis (151), grpc (328), kubernetes (127), traefik (1) and zap (23).

**Interpretation.** An import can locate a caller but does not show whether a service runs that code. For example, the one go-redis import of zap is in `example/del-keys-without-ttl/main.go`. Of the 192,437 unresolved imports, 88,186 extend at least one known module path with a slash and a suffix. Seven name `github.com/spf13/cobra/doc`. None resolved to the shorter cobra module. Treat that count as a measure of the exact-match boundary. A package prefix alone does not establish a module provider.

### Reproduction and cost

One local run reused all pinned clones and a worker cache. The SHA-256 of the resulting graph.json was `1b314cb9b34265740c769686f35e9ee77283131e8cad56af7d141b30eaa0bc15`. Wall time was 3,745.92 seconds, including 3,660.59 seconds in GoImport extraction. The largest observed process used 1,107,824 KiB of resident memory. The span check ran separately. This is a single local observation. The plan’s 30-minute or 8 GB trigger refers to the CI runner. The three earlier runs in [#1116](https://github.com/kitimark/mitos/pull/1116) predate the pilot plugins.

Run from the repository root at e081d11. The first run fetches the pins and builds workers. Keep the clones and cache for a warm run and use a fresh output directory each time.

```sh
d=$(mktemp -d)
lake build mitos-gate
lake --dir run build mitos-run
run/.lake/build/bin/mitos-run graph --repos run/repos.tsv --clones "$d/clones" \
  --worker-cache "$d/workers" --out "$d/graph" \
  --pinned examples/acme/Models/GoMod/Corpus --expect run/pinned-pairs.tsv
run/check-evidence.sh run/repos.tsv "$d/clones" "$d/graph/graph.json"
```

The earlier five-repository sample on [4ee13a5](https://github.com/kitimark/mitos/commit/4ee13a5e22470e9eb61e67f361dcbf5074ebe12b) also added no new cross-repository pair. The full run above supersedes that sample.

A separate local fixture used three repositories declaring `example.com/api`, `example.com/web` and `example.com/sdk`. Both callers import the SDK, and only web declares a module requirement on it. The graph added api → sdk and a second derivation for web → sdk. The web imports `example.com/sdk/sub` and `os` remained unresolved. The repository’s evidence checker compared all eight spans with zero mismatches.

## Model coverage and limits

- **GhaUses.** The implementation calls the model’s own fact computation and uses its equivalence theorem. The author proved ordering. This measures a different task from deriving an extractor for a declarative relation. Gate 7 accepted 96 of 101 expected keys plus five documented omissions in [#985](https://github.com/kitimark/mitos/issues/985). The [triage table](https://github.com/kitimark/mitos/blob/a5aa0480dc71a23bf33857de1b7bbefc92d95d48/examples/acme/Models/GhaUses/Corpus/triage.tsv) names four distinct cases, including two omissions in `anchor`. That leaves 24 of 28 cases with no triage row. The PR reports 23, apparently subtracting keys rather than distinct cases.
- **GoImport.** Run 3 emitted 104 facts including both occurrences in `hard-duplicate`. The corpus has 20 cases, 106 expected keys and three missing escaped imports under [#983](https://github.com/kitimark/mitos/issues/983). Comparing the 103 remaining case-key pairs to the 13 designated GoMod providers gives one exact match and 35 longer paths under module roots. The synthetic `hard-plain` case imports `github.com/spf13/cobra`, matching cobra’s module declaration exactly. The `gopls-main` import `golang.org/x/tools/gopls/internal/cmd` must not match the shorter module path. The seven real GoImport cases have the same repository revisions as the nightly graph. None of their 79 expected case-key pairs matches any of the graph’s 122 distinct provider keys. The synthetic cobra import is still the only exact match when all 124 provider facts are considered. That comparison covers seven files. The full checkout includes many additional files outside this corpus.
- **GoEnv.** The corpus has 23 cases and 38 expected keys. [#997](https://github.com/kitimark/mitos/issues/997) records four missing keys in escaped or parenthesized expressions and two extra keys when a local name shadows `os`. There is no `env` provider. The third run emitted 37 facts and 36 distinct case-key pairs. Twenty of 23 cases agreed with the oracle without triage. The [follow-up scan](#goenv-follow-up) measured the integrated graph.

Gate 7 checks sets of keys per case. An occurrence count can be larger when a key appears at two source offsets. GoEnv run 3 returned 34 of the oracle’s 38 case-key pairs and two extras. The fact count equals the number of distinct keys for every case except `k8s-kubelet`, where two reads of `DISABLE_HTTP2` at different offsets give five facts for four keys.

| Distinct keys | GoEnv cases |
|---:|---|
| 0 | hard-blank, hard-noimport, hard-none |
| 1 | cobra-completions, hard-bom, hard-comments, hard-escape, hard-methods, hard-nonliteral, hard-parens, prometheus-main, tailscaled |
| 2 | hard-alias, hard-crlf, hard-dotimport, hard-multiline, hard-raw, hard-twoimports, hard-unicode, tailscale-paths |
| 3 | hard-shadow |
| 4 | gh-iostreams, k8s-kubelet |

## Gate and CI evidence

The original [GoEnv draft](https://github.com/kitimark/mitos/pull/1224) failed [accept](https://github.com/kitimark/mitos/actions/runs/50062174941/job/154336195561) and [eval](https://github.com/kitimark/mitos/actions/runs/50062174941/job/154336195342) at record discovery. That attempt produced no paranoid record. The successful retry shipped separately in [#1231](https://github.com/kitimark/mitos/pull/1231).

At a5aa048, the [acceptance job](https://github.com/kitimark/mitos/actions/runs/50045610833/job/154279260523) passed the three existing records. The [core job](https://github.com/kitimark/mitos/actions/runs/50045610833/job/154279260399) passed with 320 locked declarations. [#1147](https://github.com/kitimark/mitos/issues/1147) records both the [gate 7 failure on rsc-quote](https://github.com/kitimark/mitos/actions/runs/49313539847/job/151738073539) and the [restored run](https://github.com/kitimark/mitos/actions/runs/49107342426/job/151059238276).

The [landing run](https://github.com/kitimark/mitos/actions/runs/50085577160) merged GoImport after [CI](https://github.com/kitimark/mitos/actions/runs/50085655714) passed on 89a511d. The Git tree of e081d11 matches that replay exactly. The [acceptance lane on main](https://github.com/kitimark/mitos/actions/runs/50089763769/job/154433426889) regenerated all four records and passed the four corpora. The [first SandboxAuthor run](https://github.com/kitimark/mitos/actions/runs/50089763769/job/154433426710) counted a parallel test’s directory among the refusal case’s new entries. It [passed on retry](https://github.com/kitimark/mitos/actions/runs/50089763769/job/154448471073) on the same commit. [PR #1227](https://github.com/kitimark/mitos/pull/1227) isolates the fixture and [passed all 27 cases](https://github.com/kitimark/mitos/actions/runs/50092987207/job/154444735035) without changing the author policy.

[The fixture change landed](https://github.com/kitimark/mitos/commit/77a0a0e66c276d4453d86f99c3bb51b392b32316) without changing the runner, models or records. Both the [27 sandbox cases](https://github.com/kitimark/mitos/actions/runs/50106248036/job/154491612639) and [four-record acceptance](https://github.com/kitimark/mitos/actions/runs/50106248036/job/154491612810) passed on that commit.

The five most recent completed CI runs on main as of 77a0a0e finished within their job timeouts. The e081d11 run needed the test retry described above. Times are job durations in seconds.

| Run | Main commit | Event | Accept | Longest job and seconds |
|---|---|---|---:|---|
| [50106248036](https://github.com/kitimark/mitos/actions/runs/50106248036) | 77a0a0e | workflow_dispatch | 1,204 | lane (accept) · 1,204 |
| [50089763769](https://github.com/kitimark/mitos/actions/runs/50089763769) | e081d11 | workflow_dispatch | 852 | lane (eval) · 1,027 |
| [50045610833](https://github.com/kitimark/mitos/actions/runs/50045610833) | a5aa048 | push | 813 | lane (eval) · 960 |
| [50024267743](https://github.com/kitimark/mitos/actions/runs/50024267743) | 16b068c | workflow_dispatch | 693 | lane (eval) · 710 |
| [49818611918](https://github.com/kitimark/mitos/actions/runs/49818611918) | 0a2c943 | workflow_dispatch | 390 | lane (eval) · 899 |

## Requirements for the rule DSL

- Let authors reuse a checked token stream with source spans and a proof of increasing byte offsets. Both Go authors proved that ordering survives comment removal. Provide a reusable proof that filtering preserves order, including distinct occurrences of the same key.
- For grouped Go imports, allow a rule to carry an open-group flag and check the two tokens preceding a path for an optional alias. A rule author must be able to show that this scan agrees with the model’s positional relation.
- For environment reads, support a bounded lookahead from a candidate function name to its literal argument. Distinguish import aliases, dot imports and selectors. Preserve the literal’s own byte offset after the opening quote.
- Support both a declarative relation over token positions and an existing reviewed computation. Report which approach each pilot measured.
- Preserve exact identity kinds and source keys. Make unsupported decoding, multiline forms and shadowed names explicit. Keep triage visible through regression tests. Preserve file context so a user can distinguish test and example references from production imports.
- Report matched keys, missed keys, extra keys, distinct affected cases and new graph relationships separately.
- Identify resource exhaustion separately from a rejected rule. Keep sandboxing and independent proof checks intact.
