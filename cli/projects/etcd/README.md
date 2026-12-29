# etcd (commit `f85a0b355`, Go 1.27.5, one run each, no Lean on PATH)

**Verdict:** `ask A --to B` answers "does A reach B" in one screen. But `NO` is wrong across Raft, and a `YES`
can be a way that a run does not take. Read each step before you believe it.

## What a person has to do
- `mitos setup`. It writes `use = ["grpc"]`, needs no Lean, and reads 14 modules and 97 operations. `doctor` agrees.
- Add the three `[[link]]` rows of `mitos.toml` for what Raft applies. The row for `fsyncDBDir` is gone: #1787.

## Six questions, chosen before the tool was first tried
Lines / bytes printed, first trial then now. A first question takes 12 to 18 s (was 27), then 0.3 s.

| Question | Text search | Mitos then → now | Missing | Wrong names |
|---|---|---|---|---|
| who reaches `ensureLeadership` | 10 / 0.9k | 25 / 1.8k → 27 / 1.9k | none | operations: none of 7 |
| does `LeaseKeepAlive` reach it | 110 / 4.2k | 1045 / 79k (`--all`) → 1125 / 84k; `--to` 13 | none | not judged |
| does `Defragment` reach `fsyncDBDir` | 48 / 2.5k | missed → yes, `--to` 23 lines, no row | none | not judged |
| which operations reach `mkGteRange` | 116 / 6.3k | 28 / 2.0k → 28 / 2.1k | none | `KV/Put`, 1 of 13 |
| who reaches `NewTimeoutTransport` | 5 / 0.7k | 18 / 1.4k → the same | none | none |
| what does `storeTxnWrite.put` touch | 69 / 1.8k | 24 / 1.4k → the same | none | fake and tool `Lessor`s |

All six are `COMPLETE`, and every check of the real run passes.

## Wrong under `COMPLETE` (about 20 answers read against the code)
1. **`NO` across Raft** (#1805). `Lease/LeaseRevoke --to server/lease.lessor.Revoke`, `LeaseGrant` to `lessor.Grant` and `Auth/UserAdd`
   to `authStore.UserAdd` say "however far". `EtcdServer.Put --to applierV3backend.Put` says it without its row.
2. **A way that no run takes.** `KV/Put --to mkGteRange` is `YES` by `kv.Do` of the client, which sends a put or a range. Mitos does
   not know which one. `KV/Range --to ensureLeadership` and `Lease/LeaseKeepAlive --to mkGteRange` were `YES` too, because
   `newPipeStream(ssHandler)` joined the streams of the proxy. They are `NO` now (#1804).

**Is one way enough?** For `Defragment` and `LeaseKeepAlive`, yes. `KV/DeleteRange --to mkGteRange` shows the server's own
way through Raft, 19 lines, and not the one through the gRPC proxy. One way cannot tell you that there is no other.

Check: `MITOS_PROJECT=<etcd checkout> MITOS_PROJECT_NAME=etcd lake --dir cli test -- Projects`
