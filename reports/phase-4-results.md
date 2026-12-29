# What Phase 4 finds, misses and costs

[#1314](https://github.com/kitimark/mitos/issues/1314) · [Plan](../plan/phase-4.md#evidence-for-completion) · Before this: [extractors](phase-4-extractors.md), [query output](phase-4-query-output.md), [health probe](phase-4-trace-probe.md)

The last measurement of Phase 4, on 26 December 2026. It compares what Mitos reads and answers with hand labels and with readers that share no
code with it. Every number is from Mitos at `ac01248a`, unless its line names another commit. Nothing runs it again.

- **No wrong answer was found.** No answer is falsely unique, and no cited byte differs from Git. On the pinned repositories Mitos reads nothing that the other readers do not, apart from 4 gaps.
- **Eight of ten models miss nothing on the 13 pinned repositories.** GoGrpcClient misses 262 calls and GoGrpcServer 3 registrations and a handler. Mitos
  reports a gap at each of them.
- **A trace can start from few real calls: 17 of the 481 calls that production code makes on a generated gRPC client.** For 294 of the others, the file has no gap that says so.
- **All 82 labelled questions of the trace have the labelled answers and supports**, from real scans, in the text and in the JSON.
- **A scan of the 13 repositories takes 94 s**, a full replay of it 101 s, and a query 6 to 8 s.

## What each model reads

**Every file of the 13 pins.** One scan, and for each model its oracle of [`eval/oracle/`](../eval/oracle/README.md) on every file that the policy lets it read. A file has to
have the same role, or the same reason why it is not read. An observation has to have the same type and the same fields, as often as it stands there.

| Model | Files read | By the oracle | Matched | Missed | Extra | Distinct values | Of them missed |
|---|---:|---:|---:|---:|---:|---:|---:|
| GoMod | 124 | 6,287 | 6,287 | 0 | 0 | 1,981 | 0 |
| GoImport | 23,744 | 177,393 | 177,393 | 0 | 0 | 8,806 | 0 |
| GoEnv | 23,744 | 803 | 803 | 0 | 0 | 442 | 0 |
| GhaUses | 123 | 773 | 773 | 0 | 0 | 164 | 0 |
| GoGrpcStub | 213 | 407 | 407 | 0 | 0 | 407 | 0 |
| GoGrpcClient | 23,527 | 2,545 | 2,283 | **262** | 0 | 291 | 31 |
| GoGrpcConn | 23,527 | 1,560 | 1,560 | 0 | 0 | 94 | 0 |
| GoGrpcServer | 23,527 | 16,231 | 16,227 | **4** | 4 gaps | 15,549 | 4 |
| ProtoRpc | 153 | 288 | 288 | 0 | 0 | 283 | 0 |
| DeployBinding | 2,168 | 6 | 6 | 0 | 0 | 1 | 0 |

- **The 262 calls** stand on a client that the code also passes on or stores. The model then reads no call of that client and gives a `grpc.client-gap` at
  its constructor. All 262 have that gap. For 99 of them the only other use is a message, such as `t.Fatalf("… %v", tc, err)`. 259 are in tests. Of the 3 in production code one is a gRPC call: `benchmark/worker/benchmark_client.go:307` in grpc.
- **The 3 registrations and the handler** are in two files of Kubernetes. In one a variable has the name of the imported package (`v1beta1 := …`), and in the other the file's own package has it. Mitos gives a gap in place of each.
- **All fields against Git.** The 296,099 fields of all 206,033 observations, in 21,411 files, have the bytes and the blobs that Git holds at the pins.
- **What the pins do not have.** No file dials an address from an environment variable, and none has the form of DeployBinding. So the two models give only gaps
  there, and their positive cases are the small files below. ToyRequire and LeanImport have no file on the pins.
- **Not compared:** four files of gopls that Go 1.24.7 cannot parse. For the gRPC models Mitos reads two methods in them and nothing else. For the imports, that parser gives what comes before the error.

**Small files.** Each model's own corpus holds the hard cases, and [`testdata/upstream/`](../eval/oracle/testdata/upstream/) pins real files. The rows are distinct, as gate 7 compares them.

| Model | Corpus: cases, rows | Missed, extra | Upstream: files, rows | Missed, extra |
|---|---:|---:|---:|---:|
| GoMod | 8, 26 | 0, 0 | 13, 2,150 | 0, 0 |
| GoImport | 13, 28 | 3, 0 | 7, 79 | 0, 0 |
| GoEnv | 17, 25 | 4, 2 | 6, 13 | 0, 0 |
| GhaUses | 15, 29 | 5, 0 | 13, 72 | 0, 0 |
| GoGrpcStub | 15, 34 | 1, 1 | 12, 68 | 0, 0 |
| GoGrpcClient | 34, 163 | 24, 18 | 14, 53 | 1, 0 |
| GoGrpcConn | 44, 280 | 45, 43 | 14, 22 | 0, 0 |
| GoGrpcServer | 43, 317 | 39, 59 | 14, 137 | 2, 2 |
| ProtoRpc | 17, 30 | 0, 0 | 12, 76 | 0, 0 |
| DeployBinding | 83, 102 | 0, 0 | 5, 1 | 0, 0 |
| LeanImport | 31, 69 | 0, 0 | 31, 381 | 0, 0 |
| ToyRequire | 8, 8 | 0, 0 | none | |

Each of the 244 differences in the corpora is a reviewed row of a `triage.tsv`, and no row there is out of date. 120 of the 123 extra rows are gaps that Mitos reports. The other 3 are
readings that the oracle does not give: 2 reads of a shadowed `os` (#997), and a connection that a function literal uses (#1365).

## How many real gRPC calls a trace can start from

The oracles read one file and the same forms as the models. So they cannot say how many calls have another form. A program with Go's type checker can: it lists each call of
a method of a generated client, wherever the client comes from. It ran on every module of the 13 repositories, for Linux and without `_test.go` files.
The table has the files that Mitos reads as source. Apart from them are 161 calls in generated gateway files, 53 in examples and 31 in test folders.

| How the calling function gets the client | Calls in production code | Read by Mitos | Unread, in a file with no client gap |
|---|---:|---:|---:|
| From another function, into a local variable | 210 | 0 | 192 |
| From a field or a package variable | 193 | 0 | 53 |
| As a parameter | 56 | 0 | 46 |
| From the generated constructor, into a local variable | 15 | 14 | 0 |
| From a call, used at once | 4 | 3 | 1 |
| A local variable, set in another way | 3 | 0 | 2 |
| **All** | **481** | **17** | **294** |

| Repository | Calls | Read by Mitos |
|---|---:|---:|
| argo-cd | 221 | 3 |
| etcd | 126 | 2 |
| kubernetes | 82 | 6 |
| grpc | 47 | 5 |
| gh-cli | 4 | 0 |
| traefik | 1 | 1 |

- **What Mitos reads is right.** 17 of its 18 calls in production code are calls of a generated client for Go's type checker too. The other one is on a client of AWS in argo-cd, and a trace of it has no answer.
- **What it does not read is the usual form.** The model follows a client that is made and used in one block of one function. Code in use makes the client elsewhere: argo-cd gets it from a function such
  as `NewRepoServerClient()`, etcd keeps it in a field, and others pass it on.
- **The answer does not say so.** `mitos trace` at `server/application/application.go:594` of argo-cd, where a parameter calls `GenerateManifest`, prints `No gRPC call that Mitos knows covers this byte.` The scan has no gap for
  such a call, because the model reports a client only where it is made. At the call in `benchmark_client.go` the same line comes with `4 gaps of the scan can hide a call there.`
- **Since #1674 it does.** On the same scan of 26 December, at `73eddd2`, each of the 464 calls that Mitos does not read has a warning. At 452 of them, and at all 294 with no client gap, the
  answer names the methods of each generated client that the file imports, and the called method is among them at 451. The other 12 have a gap line as before. 307 of the 13,140 source files give this warning, and 230 of
  them have no call in the 481. The calls themselves are still not read.

**The 29 calls that Mitos knows in production code** are 18 on a client and 11 that name their method in a string. A trace of each, with no environment, since the pins name none:

| Question, for the 18 | One | Several, each can serve | Conflict | No answer | Confirmed | Supports |
|---|---:|---:|---:|---:|---:|---:|
| Operation | 13 | 0 | 0 | 5 | 8 | 13 |
| Declaration in a `.proto` file | 8 | 0 | 0 | 10 | 8 | 8 |
| Servers that register it | 4 | 5 | 0 | 9 | 4 | 19 |
| Methods that handle it | 5 | 0 | 2 | 11 | 4 | 10 |
| Configured target, and its source | 0 | 0 | 0 | 18 | 0 | 0 |

The 11 others have no answer to any question. The 13 operations are on the client type and the method that Go's type checker gives. Of the 5 calls with no operation, 4 ask grpc's health service, whose release is not on the pins, and one is the AWS client. The servers of all 13 are those of a text search for the registering functions,
less the registrations of another version of the service, which were read by hand.

## Why something has no answer

**182,261 of the 184,773 references of the pins have no answer.** The other 2,512 have one each. A separate program sorted them, and Mitos leaves the same references open.

| Kind | References | Distinct names | Why |
|---|---:|---:|---|
| Unresolved | 83,682 | 4,481 | An import of a package below a module of its own repository. The rule takes an import only when it names the root of a module (#1318) |
| Unresolved | 3,182 | 189 | The same, below a module of another pinned repository |
| Outside | 69,861 | 147 | An import of Go's standard library |
| Missing input | 18,612 | 1,316 | An import of a module that is not on the pins |
| Missing input | 5,348 | 1,175 | A requirement of such a module |
| No rule | 803 | 442 | A read of an environment variable |
| No rule | 773 | 164 | A workflow reference: 756 to an action or a workflow of a repository, 14 to a path of its own and 3 to an image |

Mitos has two reasons for these: `stopped` for the 180,685 imports and requirements, and `no_rule` for the other 1,576. It does not tell a standard package from a missing pin.

**The gaps of the scan are counted apart from these.** No reference on the pins has two providers, so there is no conflict among the dependencies.

| What | Count |
|---|---:|
| Files that were not read, once for each extractor | 85: 59 links and 26 that are too large |
| Unsupported forms | 1,524: 765 connections, 633 clients, 111 handlers, 7 registrations, 6 deployment files, 2 stubs |
| Left out by the policy, which is no gap | 33,651 |

## The trace against the hand labels

Each of the 12 cases of [`trace/testdata/status`](../eval/oracle/trace/README.md) was made into four Git repositories, scanned and asked with `mitos trace`: 32 traces, each as text and as JSON.

| Question | Asked | Distinct answers | Supports | Matched | Missed | Extra | Unique by the labels | Confirmed | **Falsely unique** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Operation | 14 | 13 | 13 | 13 | 0 | 0 | 13 | 13 | **0** |
| Servers | 14 | 24 | 24 | 24 | 0 | 0 | 1 | 1 | **0** |
| Handlers | 14 | 13 | 24 | 24 | 0 | 0 | 12 | 12 | **0** |
| Target | 20 | 15 | 16 | 16 | 0 | 0 | 11 | 3 | **0** |
| Source of the target | 20 | 12 | 13 | 13 | 0 | 0 | 8 | 3 | **0** |

- **Everything else matches too:** the outcome, the reasons and the gaps of all 82 questions, and in the text the supports, statuses, assumptions and positions of the JSON. A second run gave the same bytes.
- **13 answers are less sure than the labels.** They have the labelled value, and stay open because no file says what the workload `billing` runs. With such a file, `trace-labels` confirms all of them.
- **A target without a source** (`conflicting-target`): both targets stay, the outcome is `conflict`, and the one source is not confirmed.
- **Support taken away:** with one of two files gone, the other support stays and is the answer. With both gone, there is no target. A scan cannot forget one observation, so its file was left out.
  `trace-labels` takes the observation away and also checks that the other keys stay the same.
- **Partial answers:** a server file and a deployment file that are too large to read, and an unsupported deployment file, each leave their questions open and name the file.
- **The Kubernetes probe** has 10 labelled questions and no falsely unique answer (`trace-labels`). The [report on it](phase-4-trace-probe.md) follows the call in the whole repositories, at `b5533065`.

**Planted errors.** One change to one answer, six times: one of two witnesses dropped, the target without a source dropped, a target of the conflict confirmed, the conflict called one answer, a gap dropped, a position moved by a byte. The comparison with the labels shows each, and so
does the one of the text with the JSON. The comparison of the 13 pins shows a dropped registration, a changed operation, a declaration given twice and a changed role.

## The dependency answers

- **The 13 designated `go.mod` files have the 20 labelled pairs**, and no other (`scan-report --expect`, and a join of its own).
- **All files:** 2,512 supports for 131 distinct answers, each a consumer, a provider and a module, in 49 pairs. 11 of those are a repository with itself. No support is missed or extra against the join of what the oracles read (`refresh.sh --pins`).
- **Compared with the Phase 3 pilot,** the only difference is 203 supports in files that the policy now leaves out, and no pair is lost. [Each is counted by role](phase-4-extractors.md#what-changed-since-phase-3), at `c237228c`.
- **Text and JSON:** `providers`, `consumers` twice, `explain` and `graph` have the same supports, positions, scopes, statuses, assumptions, declarations and open references, and those of the evaluation's report.
  The outcome, reasons and gaps of 187,919 references, and the status and assumptions of 5,658 supports, are those of a second script.
- **Conflicts and unread `go.mod` files** were compared on four small repositories at `f761163`. [The result](phase-4-query-output.md#conflicts-and-incomplete-scans) still holds, since `core/`, `run/` and the plugins have not changed since.
- **Errors:** a missing file exits 1. A cut or changed file, another version, an unknown scope or context, and a query without its key exit 2. Each prints one JSON document with its code, and the message goes to standard error. An absent key exits 0.

## The response codec

Python's JSON reader took every document above, and `mitos` prints what the proved functions give: `document_reads_back` in `run/MitosRun/Answer.lean` says that the document of a command reads back as its whole result.

- **The proofs** ran again here: `mitos-gate core --paranoid` accepts all six contracts, the codec's `json` and `response` among them, with the external kernels. `lake check` finds the three standard axioms and no `sorry`. The 13 suites of `lake --dir run test` pass.
- **The case that drops one of two witnesses** is refuted: `print_drops_a_witness` breaks `print_exact`. So are the 8 other broken codecs of `cases-response` (`mitos-mutants --contract response`, one run, 858 s).

## Time and memory

The same machine for all: 4 cores at 2.1 GHz, 15 GB, no other heavy work running. The clones and the built plugins were there. The scans and the queries gave the same bytes each time, and every run ended with 0.

| Command | Flags | Runs | Median | Fastest and slowest | Peak memory |
|---|---|---:|---:|---:|---:|
| `mitos scan`, 120,862 files read | `--clones --worker-cache` | 3 | 94.1 s | 94.0 to 100.5 s | 1,106 MB |
| `mitos verify`, the marks of the file | `--clones --worker-cache` | 3 | 46.0 s | 44.9 to 47.4 s | 979 MB |
| `mitos verify`, everything read again | the same, and `--rescan` | 3 | 101.2 s | 100.7 to 101.9 s | 1,100 MB |

| Query on the snapshot of 60 MB, 5 runs each | Text | JSON | Peak memory, text and JSON |
|---|---:|---:|---:|
| `consumers google.golang.org/grpc` | 5.7 s (5.5 to 8.2) | 6.7 s (5.8 to 8.8) | 340 and 340 MB |
| `explain argo-cd grpc` | 5.7 s (5.6 to 7.2) | 6.8 s (6.0 to 8.0) | 340 and 340 MB |
| `providers` | 7.2 s (6.0 to 7.9) | 6.5 s (6.1 to 8.1) | 340 and 340 MB |
| `graph` | 7.2 s (6.9 to 9.7) | 8.2 s (7.8 to 10.2) | 389 and 1,000 MB |
| `trace` of `NodePrepareResources` in Kubernetes | 7.8 s (6.7 to 9.9) | 6.8 s (6.2 to 8.5) | 370 and 370 MB |

- `--rescan` compares all 206,033 observations with fresh ones, so it finds one that is left out. Peak memory is that of the largest process.
- The first use of a plugin builds its worker, which is not in these times.

## The Lean pilot, apart from the above

- **Imports (#1390):** all 426 labelled rows of three fixtures match, with none extra and no falsely unique answer (`lean-imports compare`). 7 answers are unique.
- **Impact and paths (#1391):** all 1,023 labelled rows of 31 views match, and nothing is confirmed that the labels leave open. The [pilot report](lean-impact-pilot.md) has the cost, at `7971b197`.
- **Declarations and proofs (#1392) were not measured.** That issue is open and outside the milestone, and only its labels are in `main`.

## Against the exit criteria

Each criterion of the [plan](../plan/phase-4.md#exit-criteria) was held against `main` at `224f219b`, on 26 December 2026. **Five of the six parts are met. Tracing is met in part.**

| Part | State | What shows it |
|---|---|---|
| Shared query contract, CLI and JSON | Met | The theorems `answer_right`, `answer_error` and `document_reads_back` in `run/MitosRun/Answer.lean`, the [examples of version 1](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/run/RunTest/Query/README.md), and the comparisons of text and JSON above |
| JSON codec | Met | The contracts `json` and `response`, their 19 broken codecs, which are all refuted, and the 318 files that the suite `JsonText` reads |
| Existing capabilities | Met | [The four extractors](phase-4-extractors.md) against other readers. The nightly scans the 13 pins, finds the 20 pairs, reads everything again and checks each span against Git |
| Tracing | **In part** | The [labelled cases](#the-trace-against-the-hand-labels) and the [Kubernetes probe](phase-4-trace-probe.md), but for the two points below |
| Formal guarantees | Met | All six contracts and all 12 plugins pass on the external kernels, with the three standard axioms. The 149 mutant cases and the cheat corpus end as they should |
| Evidence for completion | Met | This report. The nightly, the benchmark and `check-evidence.sh` read today's snapshot. The examples of the two READMEs ran on a new scan, and two statements of one were out of date |

**What tracing lacks:**

- **A form that Mitos cannot read has to show a gap.** It does in every labelled case. In real code, 294 calls stand in files with no such gap, as [counted above](#how-many-real-grpc-calls-a-trace-can-start-from). [#1674](https://github.com/kitimark/mitos/issues/1674) has the work, outside Phase 4. Its first half is done: the answer at each of them now has a warning from the imports of the file. The calls are still not read.
- **The labelled cases have to agree exactly.** The values, supports, outcomes, reasons and gaps do. 13 answers that the labels call unique stay open, for the reason given above. That errs on the careful side.

**The nightly was last red.** On 26 December at `8cbdb9c2` one mutant case was out of date, `pair_swaps_repo_and_path`, and all else passed. #1667 mended it and ran the 7 cases of its contract. No nightly has run since.

## What was not measured

- **Calls that no type names.** The count above has generated clients alone, on Linux, with cgo off. It has no call through a wrapper of its own, such as an interface that a person wrote.
- **A configured target in a real repository.** No pinned file has the form that Mitos reads, so only the small cases have one.
- **Which server runs.** A trace follows source and configuration. No file here shows a call that was made.
- **A first scan** with the clones to fetch and the workers to build, and any other machine.
- **Agents with and without Mitos, and MCP.** Both follow Phase 4.

## Repeat it

```sh
mitos scan --repos run/repos.tsv --out scan --worker-cache workers
mitos graph --snapshot scan/snapshot.jsonl --json > answers/graph.json          # and the other queries, each with and without --json
eval/oracle/refresh.sh --pins run/repos.tsv scan/clones scan/snapshot.jsonl answers/*.json
lake --dir eval/score exe trace-labels
```

`compare.py`, `spans.py` and `parts.py` are those of the [query output](phase-4-query-output.md#the-scripts). The main new ones are below. Short ones for the small files, the times, the errors and the 29 traces are not kept.

<details>
<summary>whole.go</summary>

It goes into `eval/oracle/`, beside `pins.go`. `PROTO_ORACLE` is the program below, and `MITOS_ROOT` the checkout.

`whole whole run/repos.tsv scan/clones scan/snapshot.jsonl run/test-files-reviewed.tsv out.json GoMod GoImport GoEnv GhaUses DeployBinding GoGrpcStub GoGrpcClient GoGrpcConn GoGrpcServer ProtoRpc`

```go
package main

import (
	"bufio"
	"encoding/json"
	"fmt"
	"io"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync"
)

// whole compares what one scan read with the oracle of each model, on every file of the pins.
//
//	whole <repos.tsv> <clones> <snapshot.jsonl> <reviewed tests> <out.json> <model>...

func underAny(file string, names ...string) bool {
	folders := strings.Split(filepath.Dir(file), "/")
	return slices.ContainsFunc(names, func(n string) bool { return slices.Contains(folders, n) })
}

// The file policy of the other models, from the table and the text of run/README.md.
func endByPath(model, file string) string {
	name := filepath.Base(file)
	pb := strings.HasSuffix(name, ".pb.go")
	switch model {
	case "GoGrpcStub":
		if pb {
			return goFileEnd(file)
		}
	case "GoGrpcClient", "GoGrpcConn", "GoGrpcServer":
		if strings.HasSuffix(name, ".go") && !pb {
			return goFileEnd(file)
		}
	case "ProtoRpc":
		if strings.HasSuffix(name, ".proto") {
			return goFileEnd(file)
		}
	case "DeployBinding":
		if strings.HasSuffix(name, ".yaml") || strings.HasSuffix(name, ".yml") {
			if underAny(file, "vendor") {
				return "excluded vendored"
			}
			if underAny(file, "testdata") {
				return "excluded testdata"
			}
			return "source"
		}
	default:
		return askedOf(file)[model]
	}
	return ""
}

type fileKey struct{ repo, path string }

type result struct {
	Model            string
	Asked, Read      int
	FileDifferences  int
	NotRead          map[string]int
	Contents         int
	WithRows         int
	ByType           map[string]*counts
	Partial, Refused []string
	RefusedRows      int
	Differences      []string
	differ           int
}

type counts struct{ Oracle, Mitos, Matched, Missed, Extra, Keys, KeysMissed, KeysExtra int }

// It stands beside eval/oracle/pins.go, whose readers it takes, and runs in place of its main.
func init() {
	if len(os.Args) > 1 && os.Args[1] == "whole" {
		whole(os.Args[2:])
		os.Exit(0)
	}
}

func must(err error) {
	if err != nil {
		fmt.Fprintln(os.Stderr, "whole:", err)
		os.Exit(2)
	}
}

func inBatches(read func([]string) ([]reading, error), files []string, size int) []reading {
	out := make([]reading, len(files))
	var wait sync.WaitGroup
	slots := make(chan struct{}, 4)
	for i := 0; i < len(files); i += size {
		j := min(i+size, len(files))
		slots <- struct{}{}
		wait.Add(1)
		go func() {
			defer func() { <-slots; wait.Done() }()
			rs, err := read(files[i:j])
			must(err)
			if len(rs) != j-i {
				must(fmt.Errorf("%d readings for %d files", len(rs), j-i))
			}
			copy(out[i:j], rs)
		}()
	}
	wait.Wait()
	return out
}

func whole(args []string) {
	repos, err := readRepos(args[0])
	must(err)
	tests, err := reviewedTests(args[3])
	must(err)
	models := args[5:]

	// The scan.
	type scanned struct {
		end  string
		rows []string
	}
	scan := map[string]map[fileKey]scanned{}
	in, err := os.Open(args[2])
	must(err)
	lines := json.NewDecoder(bufio.NewReaderSize(in, 1<<20))
	var manifest struct {
		Repos []struct{ Name, Url, Commit string }
	}
	must(lines.Decode(&manifest))
	for i, r := range manifest.Repos {
		if len(manifest.Repos) != len(repos) || (repoPin{r.Name, r.Url, r.Commit}) != repos[i] {
			must(fmt.Errorf("other pins"))
		}
	}
	for {
		var f struct {
			Extractor, Repo, Path, Role, End string
			Why                              json.RawMessage
			Found                            []struct {
				Type   string
				Fields []savedField
			}
		}
		if err := lines.Decode(&f); err == io.EOF {
			break
		} else {
			must(err)
		}
		if !slices.Contains(models, f.Extractor) {
			continue
		}
		end := f.Role
		if f.End != "read" {
			end = f.End + " " + strings.Trim(string(f.Why), `"`)
		}
		s := scanned{end: end}
		for _, o := range f.Found {
			var fields []Field
			for _, x := range o.Fields {
				fields = append(fields, Field{x.Name, x.Text})
			}
			s.rows = append(s.rows, o.Type+"\t"+fieldText(fields))
		}
		if scan[f.Extractor] == nil {
			scan[f.Extractor] = map[fileKey]scanned{}
		}
		if _, twice := scan[f.Extractor][fileKey{f.Repo, f.Path}]; twice {
			must(fmt.Errorf("%s reads %s:%s twice", f.Extractor, f.Repo, f.Path))
		}
		scan[f.Extractor][fileKey{f.Repo, f.Path}] = s
	}

	// The files, each content written once for the oracles.
	dir, err := os.MkdirTemp("", "whole-")
	must(err)
	defer os.RemoveAll(dir)
	want := map[string]map[fileKey]string{}
	content := map[fileKey]string{}
	for _, m := range models {
		want[m] = map[fileKey]string{}
	}
	written := map[string]bool{}
	for _, r := range repos {
		entries, err := readTree(filepath.Join(args[1], r.name+".git"), r.commit, func(f string) bool {
			return slices.ContainsFunc(models, func(m string) bool { return endByPath(m, f) != "" })
		})
		must(err)
		for _, e := range entries {
			for _, m := range models {
				byPath := endByPath(m, e.path)
				if byPath == "" {
					continue
				}
				end := endOf(e, byPath)
				if tests[[3]string{r.url, e.path, e.blob}] && !strings.Contains(end, " ") {
					end = "test"
				}
				k := fileKey{r.name, e.path}
				want[m][k] = end
				if !strings.Contains(end, " ") {
					content[k] = filepath.Join(dir, e.blob)
					if !written[e.blob] {
						must(os.WriteFile(content[k], e.text, 0o644))
						written[e.blob] = true
					}
				}
			}
		}
	}

	var results []*result
	for _, m := range models {
		res := &result{Model: m, NotRead: map[string]int{}, ByType: map[string]*counts{}}
		results = append(results, res)
		say := func(format string, a ...any) {
			res.differ++
			if res.differ <= 200 {
				res.Differences = append(res.Differences, fmt.Sprintf(format, a...))
			}
		}
		// Every file, its role or why it is not read.
		for k, end := range want[m] {
			res.Asked++
			if strings.Contains(end, " ") {
				res.NotRead[end]++
			} else {
				res.Read++
			}
			if got, ok := scan[m][k]; !ok || got.end != end {
				res.FileDifferences++
				say("file %s:%s: %q here, %q by Mitos", k.repo, k.path, end, got.end)
			}
		}
		for k := range scan[m] {
			if _, ok := want[m][k]; !ok {
				res.FileDifferences++
				say("file %s:%s only by Mitos", k.repo, k.path)
			}
		}
		// Each content once.
		var blobs []string
		for k, end := range want[m] {
			if !strings.Contains(end, " ") {
				blobs = append(blobs, content[k])
			}
		}
		slices.Sort(blobs)
		blobs = slices.Compact(blobs)
		res.Contents = len(blobs)
		read, size := oracles[m].read, 100
		if m == "GoMod" {
			read = each(func(file string) ([]Observation, error) {
				text, err := os.ReadFile(file)
				if err != nil {
					return nil, err
				}
				found, err := goModOccurrences("", file, text)
				return observationsOf(found, ""), err
			})
		}
		if m == "ProtoRpc" {
			read = protoFromFile
			size = len(blobs) + 1
		}
		if m == "DeployBinding" || m == "GhaUses" {
			size = 400
		}
		if m == "GoImport" || m == "GoEnv" {
			read = each(func(file string) ([]Observation, error) { return lenient(m, file) })
		}
		rows := map[string][]string{}
		refused := map[string]string{}
		for i, r := range inBatches(read, blobs, size) {
			if r.err != nil {
				refused[blobs[i]] = r.err.Error()
				continue
			}
			for _, o := range r.observations {
				rows[blobs[i]] = append(rows[blobs[i]], o.Type+"\t"+fieldText(o.Fields))
			}
		}
		keys := map[string]*[2]bool{}
		contents := map[string]bool{}
		for _, k := range slices.SortedFunc(maps.Keys(want[m]), func(a, b fileKey) int {
			return strings.Compare(a.repo+":"+a.path, b.repo+":"+b.path)
		}) {
			if strings.Contains(want[m][k], " ") {
				continue
			}
			mine := scan[m][k].rows
			if why, ok := refused[content[k]]; ok {
				res.Refused = append(res.Refused, fmt.Sprintf("%s:%s (%d rows by Mitos): %.160s", k.repo, k.path, len(mine), why))
				res.RefusedRows += len(mine)
				continue
			}
			a, b := count(rows[content[k]]), count(mine)
			if len(mine) > 0 {
				res.WithRows++
				contents[content[k]] = true
			}
			for row := range union(a, b) {
				typ, _, _ := strings.Cut(row, "\t")
				c := res.ByType[typ]
				if c == nil {
					c = &counts{}
					res.ByType[typ] = c
				}
				x, y := a[row], b[row]
				c.Oracle += x
				c.Mitos += y
				c.Matched += min(x, y)
				c.Missed += max(0, x-y)
				c.Extra += max(0, y-x)
				if x != y {
					say("%s:%s: %d by the oracle, %d by Mitos: %s", k.repo, k.path, x, y, strconv.Quote(row))
				}
				if keys[row] == nil {
					keys[row] = &[2]bool{}
				}
				keys[row][0] = keys[row][0] || x > 0
				keys[row][1] = keys[row][1] || y > 0
			}
		}
		for row, k := range keys {
			typ, _, _ := strings.Cut(row, "\t")
			c := res.ByType[typ]
			if k[0] {
				c.Keys++
			}
			if k[0] && !k[1] {
				c.KeysMissed++
			}
			if k[1] && !k[0] {
				c.KeysExtra++
			}
		}
		fmt.Printf("%s: %d files asked, %d read, %d contents, %d file differences, %d refused, %d row differences\n",
			m, res.Asked, res.Read, res.Contents, res.FileDifferences, len(res.Refused), res.differ-res.FileDifferences)
		for _, t := range slices.Sorted(maps.Keys(res.ByType)) {
			fmt.Printf("  %-26s %+v\n", t, *res.ByType[t])
		}
	}
	out, err := json.MarshalIndent(results, "", " ")
	must(err)
	must(os.WriteFile(args[4], out, 0o644))
}

// lenient reads what go/parser gives of a file whose syntax this release refuses, as pins.go does.
func lenient(model, file string) ([]Observation, error) {
	text, err := os.ReadFile(file)
	if err != nil {
		return nil, err
	}
	found, _, err := goOccurrences("", "", text)
	if err != nil {
		return nil, err
	}
	return observationsOf(found, map[string]string{"GoImport": "go.import", "GoEnv": "go.env-read"}[model]), nil
}

func observationsOf(found []occurrence, typ string) (out []Observation) {
	for _, o := range found {
		if typ != "" && o.typ != typ {
			continue
		}
		var fields []Field
		for cell := range strings.SplitSeq(o.text, "\t") {
			n, v, _ := strings.Cut(cell, "=")
			fields = append(fields, Field{n, v})
		}
		out = append(out, Observation{o.typ, fields})
	}
	return out
}

// protoFromFile runs the ProtoRpc oracle, a program of its own module: one file name in, one JSON line out.
func protoFromFile(files []string) ([]reading, error) {
	c := exec.Command(os.Getenv("PROTO_ORACLE"))
	c.Stdin, c.Stderr = strings.NewReader(strings.Join(files, "\n")+"\n"), os.Stderr
	out, err := c.Output()
	if err != nil {
		return nil, err
	}
	var readings []reading
	for line := range strings.Lines(string(out)) {
		var a struct {
			Rows []string
			Err  string
		}
		if err := json.Unmarshal([]byte(line), &a); err != nil {
			return nil, err
		}
		if a.Err != "" {
			readings = append(readings, reading{err: fmt.Errorf("%s", a.Err)})
			continue
		}
		var obs []Observation
		for _, r := range a.Rows {
			cells := strings.Split(r, "\t")
			var fields []Field
			for _, c := range cells[1:] {
				n, v, _ := strings.Cut(c, "=")
				fields = append(fields, Field{n, v})
			}
			obs = append(obs, Observation{cells[0], fields})
		}
		readings = append(readings, reading{observations: obs})
	}
	return readings, nil
}
```

</details>

<details>
<summary>stream.go</summary>

It goes into `eval/oracle/protorpc/`, and lets that oracle read the names of files from standard input.

```go
package main

import (
	"bufio"
	"encoding/json"
	"fmt"
	"os"
)

type answer struct {
	Rows []string
	Err  string
}

func init() {
	if len(os.Args) != 1 {
		return
	}
	in := bufio.NewScanner(os.Stdin)
	for in.Scan() {
		src, err := os.ReadFile(in.Text())
		var a answer
		if err == nil {
			a.Rows, err = protoRpc(src)
		}
		if err != nil {
			a = answer{Err: err.Error()}
		}
		out, _ := json.Marshal(a)
		fmt.Println(string(out))
	}
	os.Exit(0)
}
```

</details>

<details>
<summary>typed.go</summary>

Go 1.27.5 and `golang.org/x/tools` v0.54.0, with `CGO_ENABLED=0`. It ran once for each `go.mod` outside `vendor` and `testdata`, in a checkout of the pin.

```go
// typed <module dir> <repository root>: each call of a method of a generated gRPC client in the packages of one module,
// found with go/types. It shares no code with Mitos. One line for each: path, byte of the method's name, line, client type,
// method, and what the client expression is.
package main

import (
	"fmt"
	"go/ast"
	"go/types"
	"os"
	"path/filepath"
	"strings"

	"golang.org/x/tools/go/packages"
)

func isConn(t types.Type) bool {
	if p, ok := t.(*types.Pointer); ok {
		t = p.Elem()
	}
	n, ok := types.Unalias(t).(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "google.golang.org/grpc" &&
		(n.Obj().Name() == "ClientConnInterface" || n.Obj().Name() == "ClientConn")
}

// generated says that the interface has the constructor that protoc-gen-go-grpc writes: New<Name>(cc) <Name>.
func generated(n *types.Named) bool {
	o := n.Obj()
	if o.Pkg() == nil || !strings.HasSuffix(o.Name(), "Client") {
		return false
	}
	f, ok := o.Pkg().Scope().Lookup("New" + o.Name()).(*types.Func)
	if !ok {
		return false
	}
	s := f.Signature()
	return s.Params().Len() == 1 && isConn(s.Params().At(0).Type()) && s.Results().Len() == 1 && types.Identical(s.Results().At(0).Type(), n)
}

func main() {
	root, _ := filepath.Abs(os.Args[2])
	conf := &packages.Config{Dir: os.Args[1], Mode: packages.NeedName | packages.NeedFiles | packages.NeedCompiledGoFiles | packages.NeedImports |
		packages.NeedTypes | packages.NeedSyntax | packages.NeedTypesInfo | packages.NeedExportFile | packages.NeedModule}
	pkgs, err := packages.Load(conf, "./...")
	if err != nil {
		fmt.Fprintln(os.Stderr, "typed:", err)
		os.Exit(1)
	}
	bad := 0
	for _, p := range pkgs {
		if len(p.Errors) > 0 {
			bad++
			if bad <= 3 {
				fmt.Fprintln(os.Stderr, p.PkgPath, p.Errors[0])
			}
		}
		for _, f := range p.Syntax {
			var stack []ast.Node
			ast.Inspect(f, func(n ast.Node) bool {
				if n == nil {
					stack = stack[:len(stack)-1]
					return true
				}
				stack = append(stack, n)
				c, ok := n.(*ast.CallExpr)
				if !ok {
					return true
				}
				sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
				if !ok {
					return true
				}
				m, ok := p.TypesInfo.Uses[sel.Sel].(*types.Func)
				if !ok || m.Signature().Recv() == nil {
					return true
				}
				r, ok := types.Unalias(m.Signature().Recv().Type()).(*types.Named)
				if !ok || !generated(r) {
					return true
				}
				pos := p.Fset.PositionFor(sel.Sel.Pos(), false)
				rel, _ := filepath.Rel(root, pos.Filename)
				fmt.Printf("%s\t%d\t%d\t%s.%s\t%s\t%s\n", rel, pos.Offset, pos.Line, r.Obj().Pkg().Path(), r.Obj().Name(), m.Name(), form(p.TypesInfo, sel.X, stack))
				return true
			})
		}
	}
	fmt.Fprintf(os.Stderr, "%s: %d packages, %d with errors\n", os.Args[1], len(pkgs), bad)
}

// form says what the client is: how the function that calls gets it.
func form(info *types.Info, x ast.Expr, stack []ast.Node) string {
	switch x := ast.Unparen(x).(type) {
	case *ast.SelectorExpr:
		return "field or package variable"
	case *ast.CallExpr:
		return "result of a call"
	case *ast.Ident:
		v, ok := info.Uses[x].(*types.Var)
		if !ok {
			return "other"
		}
		if v.Parent() == v.Pkg().Scope() {
			return "package variable"
		}
		for i := len(stack) - 1; i >= 0; i-- {
			var ft *ast.FuncType
			var recv *ast.FieldList
			switch f := stack[i].(type) {
			case *ast.FuncDecl:
				ft, recv = f.Type, f.Recv
			case *ast.FuncLit:
				ft = f.Type
			default:
				continue
			}
			for _, l := range []*ast.FieldList{ft.Params, recv} {
				if l == nil {
					continue
				}
				for _, fd := range l.List {
					for _, id := range fd.Names {
						if info.Defs[id] == v {
							return "parameter"
						}
					}
				}
			}
			if f, ok := stack[i].(*ast.FuncDecl); ok {
				return set(info, f, v)
			}
		}
		return "other"
	}
	return "other"
}

// set says how a local variable gets the client.
func set(info *types.Info, f *ast.FuncDecl, v *types.Var) string {
	got := "local variable, other"
	ast.Inspect(f, func(n ast.Node) bool {
		a, ok := n.(*ast.AssignStmt)
		if !ok {
			return true
		}
		for i, l := range a.Lhs {
			id, ok := l.(*ast.Ident)
			if !ok || (info.Defs[id] != v && info.Uses[id] != v) {
				continue
			}
			r := a.Rhs[0]
			if len(a.Rhs) == len(a.Lhs) {
				r = a.Rhs[i]
			}
			c, ok := ast.Unparen(r).(*ast.CallExpr)
			if !ok {
				continue
			}
			name := ""
			switch g := ast.Unparen(c.Fun).(type) {
			case *ast.SelectorExpr:
				name = g.Sel.Name
			case *ast.Ident:
				name = g.Name
			}
			if n, ok := types.Unalias(v.Type()).(*types.Named); ok && name == "New"+n.Obj().Name() {
				got = "local variable, set by the generated constructor"
			} else {
				got = "local variable, set by another function"
			}
		}
		return true
	})
	return got
}
```

</details>

<details>
<summary>reach.py</summary>

```python
"""reach.py <snapshot.jsonl> <typedout>: of the calls on generated gRPC clients that go/types finds, which ones Mitos reads."""
import glob, json, sys
from collections import Counter, defaultdict
role, calls, gaps = {}, defaultdict(set), Counter()
for l in open(sys.argv[1], "rb"):
    if b'"GoGrpcClient"' not in l[:60]: continue
    r = json.loads(l); k = (r["repo"], r["path"]); role[k] = r.get("role") if r["end"] == "read" else r["end"]
    for o in r.get("found", []):
        if o["type"] == "grpc.client-call": calls[k].add(next(f["start"] for f in o["fields"] if f["name"] == "method"))
        if o["type"] == "grpc.client-gap": gaps[k] += 1
seen, table, read, quiet, by = set(), Counter(), Counter(), Counter(), defaultdict(Counter)
for f in glob.glob(sys.argv[2] + "/*.tsv"):
    repo = f.split("/")[-1][:-4]
    for l in open(f):
        path, byte, line, client, method, form = l.rstrip("\n").split("\t")
        if (repo, path, byte) in seen: continue
        seen.add((repo, path, byte)); k = (repo, path); w = role.get(k, "not asked")
        hit = int(byte) in calls[k]
        by[w][hit] += 1
        if w != "source": continue
        table[form] += 1; read[form] += hit
        if not hit: quiet[form] += gaps[k] == 0
        by["source " + repo][hit] += 1
mine = {(k, b) for k, bs in calls.items() for b in bs if role[k] == "source"}
theirs = {((r, p), int(b)) for r, p, b in seen}
print("role: calls, read by Mitos"); [print(f"  {w:26} {sum(c.values()):5} {c[True]:5}") for w, c in sorted(by.items())]
print("in source files, by what the client is: calls, read, in a file with no client gap at all")
for f, n in table.most_common(): print(f"  {f:50} {n:5} {read[f]:5} {quiet[f]:5}")
print("  total", sum(table.values()), sum(read.values()), sum(quiet.values()))
print("read by Mitos in source files:", len(mine), "of them on a generated gRPC client:", len(mine & theirs))
for (k, b) in sorted(mine - theirs): print("    other:", *k, b)
```

</details>

<details>
<summary>unresolved.py</summary>

The standard library is that of Go 1.24.7 and 1.27.5 together. It leaves `syscall/js` out on Linux, which the table counts with the standard library.

```python
"""unresolved.py <snapshot.jsonl> <graph.json> <go>...: why each reference of the pins has no answer. It shares no code with Mitos.
Each <go> is a Go installation, whose `go list std` says what the standard library is."""
import json, re, subprocess, sys
from collections import Counter, defaultdict

snapshot, graph, *gos = sys.argv[1:]
std = {"C"}
for g in gos:
    std |= set(subprocess.run([g, "list", "std"], capture_output=True, text=True, check=True, cwd="/", env={"HOME": "/tmp", "GOTOOLCHAIN": "local", "PATH": "/usr/bin"}).stdout.split())

head, *rows = [json.loads(l) for l in open(snapshot, "rb")]
declares, refs, gaps, forms = defaultdict(set), [], Counter(), Counter()
excluded = Counter()
for r in rows:
    if r["kind"] != "file": continue
    if r["end"] == "excluded": excluded[r["extractor"], r["why"]] += 1
    elif r["end"] != "read": gaps[r["extractor"], r["end"], str(r.get("why"))] += 1
    for o in r.get("found", []):
        f = {x["name"]: x["text"] for x in o["fields"]}
        if o["type"].endswith("-gap"): forms[o["type"], r["role"]] += 1
        if o["type"] == "go.module": declares[f["module"]].add((r["repo"], r["path"]))
        if o["type"] in ("go.import", "go.requirement", "go.env-read", "gha.uses"):
            refs.append((o["type"], r["repo"], r["role"], f.get("package") or f.get("module") or f.get("key") or f.get("value")))
answered = Counter(t for t, _, _, k in refs if t in ("go.import", "go.requirement") and k in declares)
open_ = [x for x in refs if not (x[0] in ("go.import", "go.requirement") and x[3] in declares)]
conflicts = Counter(t for t, _, _, k in refs if t in ("go.import", "go.requirement") and len(declares.get(k, ())) > 1)

def under(path):
    parts = path.split("/")
    for n in range(len(parts) - 1, 0, -1):
        if "/".join(parts[:n]) in declares: return "/".join(parts[:n])

def cause(t, repo, role, k):
    if t == "go.env-read": return "nothing declares an environment variable: no rule"
    if t == "gha.uses":
        if k.startswith("./"): return "a path in the same repository: no rule"
        if k.startswith("docker://"): return "an image: no rule"
        return "an action or a workflow of a repository: no rule"
    if t == "go.requirement": return "the module is not on the pins"
    if k in std: return "standard library"
    m = under(k)
    if m: return "a package below a module of " + ("its own repository" if any(r == repo for r, _ in declares[m]) else "another pinned repository")
    if "." not in k.split("/")[0]: return "no dot in the first part, and not in the standard library"
    return "the module is not on the pins"

table = Counter((t, cause(t, *rest)) for t, *rest in open_)
distinct = defaultdict(set)
for t, repo, role, k in open_: distinct[t, cause(t, repo, role, k)].add(k)
print("references", len(refs), "answered", dict(answered), "open", len(open_), "with several declarations", dict(conflicts))
for (t, c), n in sorted(table.items()): print(f"{t:16} {n:8} {len(distinct[t, c]):7} distinct  {c}   e.g. {sorted(distinct[t, c])[:3]}")
print("exclusions", sorted(excluded.items()))
print("files not read", sorted(gaps.items()), sum(gaps.values()))
print("unsupported forms", sorted(forms.items()), sum(forms.values()))

# The same from the answer of Mitos: the references without an answer, by type and reason.
res = json.load(open(graph))["result"]
ev = {e["id"]: e for e in res["evidence"]}
said, outcome = Counter(), Counter()
mine = Counter((t, r, k) for t, r, _, k in open_)
theirs = Counter()
for f in res["answer"]["findings"]:
    e = ev[f["subject"]]
    outcome[f["outcome"]] += 1
    if f["outcome"] != "unresolved": continue
    said[e["type"], *(x["kind"] for x in f["reasons"])] += 1
    fs = {x["name"]: x["text"] for x in e["fields"]}
    theirs[e["type"], e["repo"], fs.get("package") or fs.get("module") or fs.get("key") or fs.get("value")] += 1
print("mitos graph: outcomes", dict(outcome), "reasons", dict(said))
print("the same references are open:", mine == theirs)
g = res["coverage"]["gaps"]
print("gaps", Counter((x["kind"], x.get("extractor"), x.get("why")) for x in g if x["kind"] == "file"), Counter((x["kind"], ev[x["id"]]["type"]) for x in g if x["kind"] == "form"), len(g))
```

</details>

<details>
<summary>cases.py</summary>

`make` writes the repositories and `folders.tsv`. Its rows go to the end of `run/releases-reviewed.tsv` while the cases are scanned, each into `<case>/scan`. Then `check` asks and compares.

```python
"""cases.py make <mitos> <dir> | check <mitos> <dir>
The 12 cases of eval/oracle/trace/testdata/status as real repositories, scanned and traced with the built `mitos`,
against the hand labels. It shares no code with Mitos.

A withdrawn observation is a file left out, since a scan cannot forget one observation. An unread file is one too large to read."""
import copy, json, os, re, shutil, subprocess, sys
from collections import Counter, defaultdict

what, root, top = sys.argv[1:4]
fix = f"{root}/eval/oracle/trace/testdata/status"
mitos = f"{root}/run/.lake/build/bin/mitos"
cells = lambda s: [] if s == "-" else s.split(",")
def table(name): return [l.rstrip("\n").split("\t") for l in open(f"{fix}/{name}.tsv") if l[0] != "#"]
labels = defaultdict(list)
for r in table("observations"): labels[r[0]].append(r)
cases = {r[0]: dict(sites=cells(r[1]), envs=r[2].split(","), layers=cells(r[3]), remove=cells(r[4]), skip=cells(r[5]), withdraw=cells(r[6])) for r in table("cases")}
REPOS = ["checkout", "contracts", "deploy", "status"]

def make():
    rows = []
    for case, c in cases.items():
        d = f"{top}/{case}"
        for r in REPOS:
            shutil.copytree(f"{fix}/repos/{r}", f"{d}/{r}", dirs_exist_ok=True)
        for l in c["layers"]:
            shutil.copytree(f"{fix}/layers/{l}", d, dirs_exist_ok=True)
        gone = c["remove"] + [f"{labels[i][0][2]}/{labels[i][0][3]}" for i in c["withdraw"]]
        for f in gone: os.remove(f"{d}/{f}")
        for f in c["skip"]:
            with open(f"{d}/{f}", "a") as h: h.write(("// " if f.endswith(".go") else "# ") + "x" * (1 << 20) + "\n")
        pins, url = [], {}
        for r in REPOS:
            g = lambda *a: subprocess.run(["git", "-C", f"{d}/{r}", *a], check=True, capture_output=True, text=True).stdout.strip()
            g("init", "-q"); g("add", "-A", "-f")
            g("-c", "user.name=t", "-c", "user.email=t@example.test", "commit", "-qm", "pin", "--date", "2026-01-01T00:00:00Z")
            url[r] = (f"file://{d}/{r}", g("rev-parse", "HEAD"))
            pins.append(f"{r}\t{url[r][0]}\t{url[r][1]}\tMIT\n")
        open(f"{d}/repos.tsv", "w").write(open(f"{root}/run/repos.tsv").readline() + "".join(pins))
        for r in ("checkout", "status"):
            rows.append(f"folder\t{url[r][0]}\t{url[r][1]}\tgo.mod\t../contracts\t{url['contracts'][0]}\tgo.mod\tthe repository next to it in the fixture\n")
    open(f"{top}/folders.tsv", "w").writelines(rows)

# The name of the label's type, and for each field of the observation the field of the label that ends at the same byte.
READS = {
    "grpc.client-call": [("call", {"receiver": "receiver", "method": "method"}), ("client", {"client": "name", "constructor": "constructor"})],
    "grpc.raw-call": [("invoke", {"receiver": "receiver"})],
    "grpc.connection": [("connection", {"conn": "name", "dial": "dial", "key": "key"})],
    "go.import": [("import", {"package": "package"})],
    "go.module": [("module", {"module": "module"})],
    "go.requirement": [("requirement", {"module": "module", "version": "version"})],
    "grpc.stub-method": [("wire", {"operation": "operation"})],
    "proto.rpc": [("rpc", {"package": "package", "service": "service", "method": "method"})],
    "grpc.registration": [("registration", {"register": "register"})],
    "grpc.handler": [("registration", {"register": "register", "type": "handler"})],
    "go.method": [("handler", {"type": "receiver", "method": "method"})],
    "deploy.workload": [("workload", {k: k for k in ("environment", "workload", "program")})],
    "deploy.binding": [("binding", {k: k for k in ("environment", "workload", "key", "service")})],
}
ROLE = lambda r: r if r in ("test", "generated") else "production"

def ids(e):
    """The labels that an observation reads."""
    if e["type"] in ("go.main", "grpc.stub-service"): return []       # the labels leave these out
    out = []
    mine = {f["name"]: f for f in e["fields"]}
    for i, rows in labels.items():
        r = rows[0]
        if (r[2], r[3], r[4]) != (e["repo"], e["path"], ROLE(e["role"])): continue
        theirs = {x[6]: x for x in rows}
        if e["type"] == "go.replace":
            if r[5] == "requirement" and theirs["module"][9] == mine["module"]["text"]: out.append(i)
            continue
        for typ, names in READS.get(e["type"], []):
            if r[5] != typ: continue
            same = lambda f, x: f["start"] + f["len"] == int(x[7]) + int(x[8]) and (x[9] == f["text"] or x[9].endswith("." + f["text"]))
            pairs = [(mine[a], theirs[b]) for a, b in names.items() if a in mine and b in theirs]
            if pairs and all(same(*p) for p in pairs): out.append(i)
    return out or [f"{e['type']}@{e['repo']}/{e['path']}:{e['site']['start']}"]

TOPIC = {"operation": "Operation", "contract": "Declared in a .proto file", "registrations": "Servers that register it",
         "definitions": "Methods that handle it", "destination": "Configured target", "source": "Source of the configured target"}

def read_json(doc, site, env):
    """{question: (outcome, confirmed, sorted [(value, support)], reasons, gap files)} in the words of the labels."""
    res = doc["result"]
    ev = {e["id"]: e for e in res["evidence"]}
    trace = res["answer"]["trace"]
    assert trace["kind"] == "site", trace
    root_module = {e["repo"]: e for e in ev.values() if e["type"] == "go.module" and e["path"] == "go.mod"}
    if len(root_module) < 3:                                             # a module that no answer cites
        for r in REPOS:
            for i, rows in labels.items():
                if rows[0][2] == r and rows[0][5] == "module": root_module.setdefault(r, dict(repo=r, label=i, text=rows[0][9]))
    mod = lambda r: root_module[r].get("text") or root_module[r]["fields"][0]["text"]
    modid = lambda r: root_module[r].get("label") or ids(root_module[r])[0]
    spell = lambda name: "/".join([mod(name.split("/")[0]), *name.split("/")[1:]])
    by = {f["question"]: f for f in trace["findings"]}
    contract = {i for a in by["contract"]["answers"] for w in a["witnesses"] for i in w["key"]["support"]}
    out = {}
    for q, f in by.items():
        if q == "contract": continue
        got = []
        for a in f["answers"]:
            v, more = a["value"], []
            if v["kind"] == "operation": value = v["name"]
            elif v["kind"] == "registration":
                e = ev[v["id"]]; value = "/".join([mod(e["repo"]), *e["path"].split("/")[:-1]]); more = [modid(e["repo"])]
            elif v["kind"] == "definition": value = spell(v["name"])
            elif v["kind"] == "destination": value = f"{v['env']}/{v['service']}"
            elif v["kind"] == "source": value = f"{v['program']} -> {spell(v['definition'])}"
            for w in a["witnesses"]:
                s = set(w["key"]["support"]) | (contract if q != "destination" else set())
                got.append((value, tuple(sorted({x for i in s for x in ids(ev[i])} | set(more)))))
        words = set()
        for r in f["reasons"]:
            k = r["kind"]
            if k == "no_environment": words.add("no-environment-selected")
            elif k == "unknown_environment": words.add("unknown-environment")
            elif k == "rests_on" and r["question"] == "operation" and r["outcome"] == "unresolved": words.add("unknown-operation")
            elif k == "rests_on" and r["question"] == "destination": words.add({"unresolved": "no-destination", "conflict": "destination-conflict"}.get(r["outcome"], "-"))
            elif k == "no_rule" and q == "operation": words.add("method-not-literal")
            elif k == "stopped" and q == "destination" and r["wants"] == ["deploy.binding"] and not f["answers"]: words.add("no-binding")
            elif k == "unlinked" and q == "source":
                for i in r["support"]:
                    if ev[i]["type"] == "deploy.binding":
                        words.add("no-registration:" + next(x["text"] for x in ev[i]["fields"] if x["name"] == "service"))
        gaps = set()
        for n in f["gaps"]:
            g = res["coverage"]["gaps"][n]
            e = ev[g["id"]] if g["kind"] == "form" else g
            gaps.add(f"{e['repo']}/{e['path']}")
        out[q] = (f["outcome"], any(w["status"] == "confirmed" for a in f["answers"] for w in a["witnesses"]), sorted(got), words, gaps)
    return out

def raw_json(doc):
    """What the text has to say: per question its outcome, and each support by status, rule and ids."""
    res = doc["result"]; out = {}
    for f in res["answer"]["trace"]["findings"]:
        out[TOPIC[f["question"]]] = (f["outcome"], sorted((w["status"], w["key"]["rule"], tuple(w["key"]["support"]), tuple(x["name"] for x in w["assumes"]))
                                                         for a in f["answers"] for w in a["witnesses"]), len(f["gaps"]))
    ev = {e["id"]: e for e in res["evidence"]}
    cited = {i for f in res["answer"]["trace"]["findings"] for a in f["answers"] for w in a["witnesses"] for i in w["key"]["support"]}
    return out, {i: (f"{ev[i]['repo']}/{ev[i]['path']}", ev[i]["site"]["start"], ev[i]["site"]["len"]) for i in cited}

def raw_text(text):
    out, evidence, cur = {}, {}, None
    for line in text.splitlines():
        m = re.match(r"(%s): (.*)$" % "|".join(map(re.escape, TOPIC.values())), line)
        if m:
            h = m[2]
            cur = [{"not found": "unresolved", "confirmed": "one", "one found, not confirmed": "one"}.get(h) or ("alternatives" if "each can serve" in h else "conflict"), [], 0]
            out[m[1]] = cur
        elif m := re.match(r"    (confirmed|not confirmed) by (\S+)(?: \(.*?\))? from ((?:#\d+ ?)+), assuming (.*)$", line):
            cur[1].append(({"confirmed": "confirmed", "not confirmed": "inferred"}[m[1]], m[2], tuple(int(x[1:]) for x in m[3].split()), tuple(m[4].split(", "))))
        elif m := re.match(r"  Open: (\d+) gaps? of the scan can hide an answer", line): cur[2] = int(m[1])
        elif m := re.match(r"  #(\d+) .* at (\S+) bytes (\d+)\+(\d+)$", line): evidence[int(m[1])] = (m[2], int(m[3]), int(m[4]))
    return {k: (a, sorted(b), c) for k, (a, b, c) in out.items()}, evidence

def snap(case): return f"{top}/{case}/scan/snapshot.jsonl"

def ask(case, site, env, *more):
    m = next(r for r in labels[site] if r[6] == "method") if any(r[6] == "method" for r in labels[site]) else labels[site][0]
    if labels[site][0][5] == "invoke": m = next(r for r in labels[site] if r[6] == "receiver")
    a = [mitos, "trace", "--snapshot", snap(case), "--repo", m[2], "--path", m[3], "--byte", m[7], *([] if env == "-" else ["--env", env]), *more]
    p = subprocess.run(a, capture_output=True, text=True)
    assert p.returncode == 0 and (p.stderr == ""), (a, p.stderr)
    return p.stdout

outcomes, answers = table("outcomes"), defaultdict(list)
for r in table("answers"): answers[tuple(r[:4])].append((r[4], tuple(sorted(cells(r[5])))))
gapfile = {r[0]: r[4] for r in table("gaps")}

def compare(case, site, env, said):
    """[(kind, row)] for each row of the labels that differs, and the counts."""
    rows, diffs = [], []
    for c, s, e, q, outcome, unique, reasons, gaps in outcomes:
        if (c, s, e) != (case, site, env): continue
        got = said[q]
        want = Counter(answers[c, s, e, q]); have = Counter(got[2])
        n = dict(question=q, asked=1, values=len({v for v, _ in want}), supports=want.total(), matched=(want & have).total(), missed=(want - have).total(),
                 extra=(have - want).total(), unique=unique == "yes", confirmed=got[1], outcome=outcome, same_outcome=got[0] == outcome)
        rows.append(n); at = " ".join((c, s, e, q))
        if got[1] and unique != "yes": diffs.append(("FALSE UNIQUE", at))
        if not got[1] and unique == "yes": diffs.append(("not confirmed", at))
        if want != have: diffs.append(("supports", f"{at}: missed {dict(want - have)}, extra {dict(have - want)}"))
        if got[0] != outcome: diffs.append(("outcome", f"{at}: {got[0]}, labels {outcome}"))
        if not set(cells(reasons)) <= got[3]: diffs.append(("reasons", f"{at}: {got[3]}, labels {reasons}"))
        if {gapfile[g] for g in cells(gaps)} != got[4]: diffs.append(("gaps", f"{at}: {got[4]}, labels {gaps}"))
    return rows, diffs

def check():
    rows, diffs, texts, repeats, n = [], [], 0, 0, 0
    for case, c in cases.items():
        for site in c["sites"]:
            for env in dict.fromkeys(["-", *c["envs"]]):
                if not any(r[:3] == [case, site, env] for r in outcomes): continue
                a = ask(case, site, env, "--json"); t = ask(case, site, env, "--all"); n += 1
                doc = json.loads(a)
                r, d = compare(case, site, env, read_json(doc, site, env)); rows += r; diffs += d
                same = raw_json(doc) == raw_text(t); texts += not same
                if not same: print("TEXT DIFFERS", case, site, env, raw_json(doc), raw_text(t), sep="\n  ")
                repeats += (a, t) != (ask(case, site, env, "--json"), ask(case, site, env, "--all"))
    print(f"{n} traces, {len(rows)} of {len(outcomes)} questions; texts that differ from the JSON: {texts}; repeats with other bytes: {repeats}")
    for q in ("operation", "registrations", "definitions", "destination", "source"):
        m = [r for r in rows if r["question"] == q]
        t = lambda k: sum(r[k] for r in m)
        print(f"{q:14} asked {len(m):3} values {t('values'):3} supports {t('supports'):3} matched {t('matched'):3} missed {t('missed')} extra {t('extra')} labelled unique {t('unique'):3} confirmed {t('confirmed'):3}"
              f" false unique {sum(r['confirmed'] and not r['unique'] for r in m)} outcomes {dict(Counter(r['outcome'] for r in m))} same outcome {t('same_outcome')}")
    for d in diffs: print("  ", *d)
    # Planted errors: each has to show.
    finding = lambda d, q: next(f for f in d["result"]["answer"]["trace"]["findings"] if f["question"] == q)
    def planted(name, case, change):
        at = (case, "call-orders", "production")
        doc, text = json.loads(ask(*at, "--json")), ask(*at, "--all")
        base = compare(*at, read_json(doc, 0, 0))[1]
        d = copy.deepcopy(doc); change(d)
        found = [x[0] for x in compare(*at, read_json(d, 0, 0))[1] if x not in base]
        print("planted:", name, "| labels:", found or "NOT SEEN", "| text against JSON:", "differs" if raw_json(d) != raw_text(text) else "NOT SEEN")
    target = lambda d: finding(d, "destination")["answers"]
    planted("one of two witnesses of one answer dropped", "duplicate-binding", lambda d: target(d)[0]["witnesses"].pop())
    planted("the target with no source dropped", "conflicting-target", lambda d: target(d).pop())
    planted("a target of the conflict confirmed", "conflicting-target", lambda d: target(d)[0]["witnesses"][0].update(status="confirmed"))
    planted("the conflict called one answer", "conflicting-target", lambda d: finding(d, "destination").update(outcome="one"))
    planted("a gap dropped", "skipped-registration", lambda d: finding(d, "source").update(gaps=[]))
    def move(d):
        i = target(d)[0]["witnesses"][0]["key"]["support"][0]
        e = next(e for e in d["result"]["evidence"] if e["id"] == i); e["site"]["start"] += 1
        for f in e["fields"]: f["start"] += 1
    planted("a position moved by one byte", "base", move)

make() if what == "make" else check()
```

</details>
