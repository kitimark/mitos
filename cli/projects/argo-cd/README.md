# Argo CD (commit `bc08f6ee4`, Go 1.27.5, one run each, no Lean on PATH)

**Verdict:** all ten questions are `COMPLETE` with every expected name, and `--to` prints short real ways for two of the first six.
The Kubernetes API and calls of the web UI over HTTP carry much of the work here, and they are in no answer.

## What a person has to do
- `mitos setup`. It writes `use = ["grpc"]` and needs no Lean. `doctor` lists 4 Go modules, 187 operations, and about
  600 lines on TypeScript that it cannot read, many for want of `node_modules`. Installing them was not tried.
- No `[[link]]` was needed. The UI in TypeScript no longer opens questions about Go (#1803).

## Six questions, chosen before the tool was first tried
Lines / bytes printed, first trial then now. A first question takes 17 to 31 s and 2.2 GB, then about 1 s.

| Question | Text search | Mitos then → now | Status | Missing | Wrong names |
|---|---|---|---|---|---|
| does `GenerateManifest` reach `lsLargeFiles` | 84 / 6.5k | `--all` 1520 / 110k → 2248 / 172k; `--to` 15 | COMPLETE | none | 3 operations, not judged |
| who sets up the TLS secret handler | 3 / 0.3k | 29 / 2.1k → 29 / 2.3k | COMPLETE | none | not judged, 87 → 116 operations |
| who calls `ApplicationService/List` | 4 / 0.5k | 15 / 1.2k → the same | COMPLETE | none | not judged, 150 → 370 codes |
| which operations does `app diff` reach | 18 / 2.1k | 20 / 1.9k → the same | COMPLETE | none | all but 8: 124 → 131 |
| does `ListResourceActions` run Lua discovery | 42 / 1.8k | `--all` 2032 → 2460 lines; `--to` 9 | COMPLETE | none | 4 operations, not judged |
| who reaches `GitlabProvider.RepoHasPath` | 7 / 0.8k | 28 / 2.9k → the same | COMPLETE | none | none |

Text search for `app diff` missed `ProjectService/GetDetailedProject`, which Mitos finds behind `getProject`.

## Four more questions: which API operations can a change affect?
Asked for a test plan on 2026-12-29 at `afca940b9`, and again at the commit above, before and after #1917. The right
operations were read out of the handlers by hand, not run. They are in `has`. "Too many" are operations of the API server.

| `--back --all` from | Status | Right | Missing | Too many | Why too many |
|---|---|---|---|---|---|
| `Cache.GetAppResourcesTree` | COMPLETE | 21 | none | 9 | a way through a mock (#1914) |
| `nativeHelmChart.loadRepoIndex` | COMPLETE | 23 | none | 13 → 12 | `Get` asks the repo-server only on a hard refresh, and these pass "normal" |
| `ClusterInformer.GetClusterServersByName` | COMPLETE | 20 | none | 9 → none | `kube.RunAllAsync` mixed its callers (#1892) |
| `kubectlResourceOperations.runResourceCommand` | COMPLETE | 1 | none | none | |

`lacks` has only names that are absent now, with those that #1917 removed. Add the other names when they are gone.

## Wrong under `COMPLETE` or `YES` (about 15 answers read against the code)
- `ListResourceActions --to RepoServerService/GenerateManifest` was `YES`, because `queryRepoServer(action)` got the
  function of every caller. `Get`, on that way, passes one that only fetches app details. It is `NO` now (#1804).
- `app diff`: 131 of 139 operations come from `headless`, which can run the whole server in the process of the command
  (`--core`). There is no way to ask for the calls to a remote server only.
- `ApplicationService/Sync --to appStateManager.SyncAppState` cannot be found: the server writes the request into the
  Application, and the controller reads it from Kubernetes (#1805).
- No direct call was missing from a `COMPLETE` answer that was read. #1807 removed two wrong ways that were here before.

Check: `MITOS_PROJECT=<argo-cd checkout> MITOS_PROJECT_NAME=argo-cd lake --dir cli test -- Projects`
