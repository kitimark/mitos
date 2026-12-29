# The query output on the 13 pinned repositories

[#1366](https://github.com/kitimark/mitos/issues/1366) · [#1314](https://github.com/kitimark/mitos/issues/1314) · [#1375](https://github.com/kitimark/mitos/issues/1375) · [Architecture](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/docs/architecture.md#shared-query-contract) · [#1379](https://github.com/kitimark/mitos/issues/1379) · [The queries](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/run/README.md)

A single comparison on 25 December 2026, with the build that retires `mitos-run`. It reads what `mitos` prints, as text
and as JSON, with two Python scripts that share no code with Mitos, and compares both with the report of the evaluation, a join
of its own, the hand-labelled pairs and Git. **It found no difference.** Nothing runs it again.

## What was compared

One scan of the [13 pins](../run/repos.tsv) with the plugins of `b6858fb`: 120,862 files read, 206,033 observations, a snapshot of
60 MB. `scan-report` made the evaluation's report from it.

| Query | Supports | Unresolved shown | Text | JSON |
|---|---:|---:|---:|---:|
| `consumers google.golang.org/grpc` | 566 | 0 | 228 KB | 1.1 MB |
| `consumers example.com/nothing` | 0 | 0 | 576 B | 647 KB |
| `explain argo-cd grpc` | 68 | 0 | 30 KB | 703 KB |
| `providers` | 2,512 | counted | 1.0 MB | 2.6 MB |
| `graph` | 2,512 | 182,261 | 40 MB | 120 MB |

- **The edges.** The script joins the requirements and imports of the snapshot with the modules declared under the same text. Its 2,512 edges are
  those of the report.
- **Each answer.** For each query, the JSON has the report's supports: both repositories, the rule, both positions, the scope, the status and the
  assumptions. The text has the same ones, the same declarations and the same unresolved references.
- **The rest of the answer.** Both forms name the SHA-256 of the file and say that it is unverified. The files read and left out and all 1,609 gaps are
  those of the report.
- **The labels.** Between the 13 designated `go.mod` files, `graph` has exactly the 20 pairs of [pinned-pairs.tsv](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/run/pinned-pairs.tsv).
- **Git.** All 236,726 fields that `graph --json` cites, in 21,318 files, have the bytes that Git holds at their positions.
- **Errors.** `unreadable_snapshot` exits 1. `malformed_snapshot`, `unsupported_snapshot_version` and `invalid_request` exit 2. With `--json` each prints one document with its code.
- **Repeats.** Three more runs of each command gave the same bytes.

**Planted errors.** The script reports each of these: a support dropped from the JSON, one dropped from the text, a position moved by one byte, and a
gap dropped.

## Time and memory

Three runs of each on a 4-core cloud machine with nothing else running: the median, and the fastest and slowest. Memory is the highest of the three. No flags.

| Query | Text | JSON | Peak memory, text and JSON |
|---|---:|---:|---:|
| `consumers google.golang.org/grpc` | 5.5 s (4.3 to 7.1) | 5.7 s (5.1 to 6.6) | 358 and 359 MB |
| `consumers example.com/nothing` | 6.0 s (5.4 to 6.0) | 5.0 s (4.5 to 5.5) | 358 and 358 MB |
| `explain argo-cd grpc` | 4.5 s (4.4 to 6.5) | 4.7 s (4.6 to 4.8) | 358 and 358 MB |
| `providers` | 4.6 s (4.4 to 6.3) | 6.0 s (5.0 to 7.2) | 358 and 358 MB |
| `graph` | 6.4 s (5.5 to 7.5) | 6.8 s (6.8 to 7.1) | 407 and 1,018 MB |

The scan itself took 256 s once, with other work on the machine. Most of the time of a query is reading the file.

## `mitos trace`

Compared the same way on 26 December 2026, when the command was added.

- **The hand labels.** Each of the 12 cases of [`trace/testdata/status`](../eval/oracle/trace/README.md) became Git repositories, a real `mitos scan` and
  32 traces, which answer the 82 questions of its labels. A Python script read the JSON and the text. Every value, support and
  outcome was that of the labels, in both forms, and no answer was falsely unique. As in CI's `trace-labels`, 8 targets and 5 sources that the labels call unique are not confirmed,
  because no file says what the workload `billing` runs.
- **One of two witnesses.** In the case `duplicate-binding`, two files give the same target. The script reports a JSON answer from which one of them was dropped (#1314, #1375).
- **Other planted errors.** It also reports a changed label, a dropped support, a moved position, a confirmed answer that the labels do not call unique, and a status changed in the text.
- **Two cases are not the labelled ones to the letter.** A scan cannot withdraw one observation, so the file that holds it was left out. An unread file was made too large to read.
- **Real calls.** The 29 calls in the production code of the 13 pins took 4.5 to 6.9 s each for the text, one run each, most of it reading the file. 13 of the 18 client calls have an
  operation, and 4 have a confirmed server and method. A text has 1.7 to 7 KB and a JSON document 650 to 750 KB.

The scripts are not kept. CI compares the rules behind the command with the same labels, and theorems say that the document and the text hold the whole answer
(`document_reads_back` and `trace_shown` in `run/MitosRun/`).

## Conflicts and incomplete scans

On the pins every reference has one provider or none, and every `go.mod` was read. So four small repositories were scanned on 26 December 2026,
with Mitos at `f761163`. Two of them declare one module, one declares another module in two files, and one name has no declaration. In a second
scan of them, a `go.mod` is too large to read, another is a link, and a Go file is not UTF-8.

`providers`, `consumers`, `explain` and `graph` gave 72 answers on each scan, for each name, each pair and several scopes. The 36 that were asked on
the pins again are in the last column.

| Different, of those compared | Four repositories | With unread files | 13 pins |
|---|---:|---:|---:|
| Answers compared with the [other readers](../eval/oracle/README.md) (`refresh.sh --pins`) | 0 of 72 | not compared | 0 of 36 |
| Outcome, reasons and gaps of each reference | 0 of 95 | 0 of 95 | 0 of 199,261 |
| Status and assumptions of each support | 0 of 119 | 0 of 119 | 0 of 8,443 |

- **A conflict** shows each declaration that fits, and none is confirmed.
- **An unread `go.mod`** could declare any module. Each requirement and import names the two as gaps, and nothing is confirmed.
- **An unread Go file** is a gap of the scan and of no single answer. The pins have 15 that hold back imports, and their answers stay confirmed.
- **Planted errors.** Seven changes to one answer each show: a provider dropped, a conflict called one answer or confirmed, an assumption or a reason
  dropped, a gap invented, and a file not counted. `parts.py` reports all seven, and `refresh.sh --pins` the three that are about what it compares.

**The labels that no scan can match.** For the Kubernetes probe, all 10 labelled rows name a gap that lies outside the pins, such as the images of the
probed pods. No scan can see one. `trace-labels` now lists those rows by name.

## What it does not show

- **Dependency answers in the nightly.** The comparisons of this section and of the pins ran once. CI has the trace labels, the mutants and the proofs.
- **The `incomplete_scan` error** was not run here. The run suites test it.
- **The rules themselves.** The join uses the same reading of a `go.mod` line and of an import as the rules. The pairs are the only labels made by hand.

## The scripts

```sh
mitos scan --repos run/repos.tsv --out scan
scan-report scan/snapshot.jsonl --out report --pinned eval/oracle/testdata/upstream/GoMod --expect run/pinned-pairs.tsv
mitos graph --snapshot scan/snapshot.jsonl > answers/graph.txt          # and --json > answers/graph.json, for each query
python3 compare.py scan/snapshot.jsonl report/report.json run/pinned-pairs.tsv answers
python3 spans.py scan/clones answers/graph.json
```

For the conflicts, with each answer saved from `mitos <query> --json`:

```sh
bash make.sh four && bash make.sh unread unread
mitos scan --repos four/repos.tsv --out four-out          # and unread/repos.tsv
eval/oracle/refresh.sh --pins four/repos.tsv four-out/clones four-out/snapshot.jsonl four-answers/*.json
python3 parts.py four-out/snapshot.jsonl four-answers/*.json
```

The names of the answers on the pins are `consumers`, `absent`, `explain`, `providers` and `graph`, in the order of the table.

<details>
<summary>compare.py</summary>

```python
"""compare.py <snapshot.jsonl> <report.json> <pairs.tsv> <answers dir>. It shares no code with Mitos."""
import hashlib, json, re, sys
from collections import Counter, defaultdict

snapshot, report, pairs, answers = sys.argv[1:5]
bad = 0
def check(what, ok):
    global bad
    bad += not ok
    print("ok  " if ok else "FAIL", what)

def place(repo, rev, path, span):
    return f"{repo}@{rev}:{path} bytes {span['start']}+{span['len']}"

# 1. The snapshot itself, joined here: a requirement or an import, and a module declared with the same text.
head, *rows = [json.loads(l) for l in open(snapshot, "rb")]
rev = {r["name"]: r["commit"] for r in head["repos"]}
wants, declares = [], defaultdict(list)
for row in rows:
    if row["kind"] != "file": continue
    for f in row.get("found", []):
        name = {"go.requirement": "module", "go.import": "package", "go.module": "module"}.get(f["type"])
        if not name: continue
        field = next(x for x in f["fields"] if x["name"] == name)
        at = (row["repo"], place(row["repo"], rev[row["repo"]], row["path"], field), field["text"])
        (declares[at[2]] if f["type"] == "go.module" else wants).append((f["type"], at))
rule = {"go.requirement": "go.require", "go.import": "go.import-root"}
joined = Counter((w[0], d[0], rule[t], (w[1], d[1])) for t, w in wants for _, d in declares[w[2]])

# 2. The report of the evaluation.
r = json.load(open(report))
obs = {o["id"]: o for o in r["observations"]}
at = lambda i: place(obs[i]["repo"], obs[i]["rev"], obs[i]["path"], obs[i]["site"])
names = lambda a: tuple(x["extractor"]["name"] for x in a)
reported = Counter((e["requiringRepo"], e["providingRepo"], e["key"]["rule"], tuple(map(at, e["key"]["support"])),
                    e["scope"], e["status"], names(e["assumes"])) for e in r["edges"])
open_reported = Counter(map(at, r["unresolved"]))
check(f"report: {sum(reported.values())} edges are those of the join", Counter(k[:4] for k in reported.elements()) == joined)

# 3. JSON and text of each query.
def from_json(name):
    doc = json.load(open(f"{answers}/{name}.json"))
    assert doc["version"] == 1
    res = doc["result"]
    ev = {p["id"]: p for p in res["evidence"]}
    where = lambda i: place(ev[i]["repo"], ev[i]["rev"], ev[i]["path"], ev[i]["site"])
    got, unresolved = Counter(), Counter()
    for f in res["answer"]["findings"]:
        s = f["subject"]
        if f["outcome"] == "unresolved": unresolved[where(s)] += 1
        for a in f["answers"]:
            for w in a["witnesses"]:
                got[(ev[s]["repo"], ev[a["value"]["id"]]["repo"], w["key"]["rule"], tuple(map(where, w["key"]["support"])),
                     ev[s]["scope"], w["status"], tuple(x["name"] for x in w["assumes"]))] += 1
    return res, got, unresolved, Counter(where(i) for i in res["answer"]["providers"])

def from_text(name):
    got, unresolved, declared, cur, head = Counter(), Counter(), Counter(), None, []
    for line in open(f"{answers}/{name}.txt"):
        line = line.rstrip("\n")
        spot = re.search(r" at (\S+ bytes \d+\+\d+)", line)
        if m := re.match(r"(\S+) -> (\S+) \| direct, (\w+), scope (\w+), rule (\S+)$", line): cur = (m, [])
        elif line.startswith("Unresolved "): unresolved[re.findall(r" at (\S+ bytes \d+\+\d+)", line)[-1]] += 1
        elif line.startswith("  assumptions "):
            m, support = cur
            got[(m[1], m[2], m[5], tuple(support), m[4], m[3], tuple(line[14:].split(", ")))] += 1
        elif line.startswith("  declares ") or " declares " in line: declared[spot[1]] += 1
        elif re.match("  (requires|provides) ", line): cur[1].append(spot[1])
        elif line.startswith(("Snapshot ", "Coverage ")): head.append(line)
    return head, got, unresolved, declared

ident = "sha256:" + hashlib.sha256(open(snapshot, "rb").read()).hexdigest()
key = "google.golang.org/grpc"
at_key = {d[1] for _, d in declares[key]}
expected = {
    "consumers": lambda k: k[3][-1] in at_key,
    "absent": lambda k: False,
    "explain": lambda k: k[:2] == ("argo-cd", "grpc"),
    "providers": lambda k: True,
    "graph": lambda k: True,
}
for name, keep in expected.items():
    res, got, unresolved, declared = from_json(name)
    head, tgot, tunresolved, tdeclared = from_text(name)
    want = Counter({k: v for k, v in reported.items() if keep(k)})
    check(f"{name}: {sum(got.values())} supports in JSON are those of the report", got == want)
    check(f"{name}: the text has the same supports, positions, scopes, status and assumptions", tgot == got)
    check(f"{name}: {sum(declared.values())} declarations, the same in the text", tdeclared == declared)
    check(f"{name}: {sum(unresolved.values())} unresolved, the same in the text", tunresolved == unresolved)
    if name == "graph": check("graph: the unresolved are those of the report", unresolved == open_reported)
    if name == "providers": check("providers: counts the unresolved of the report", res["answer"]["unlisted"] == sum(open_reported.values()))
    check(f"{name}: names the snapshot's bytes and is unverified in both forms", res["request"]["snapshot"] == ident
          and res["verification"] == "unverified" and f"Snapshot {ident}, not verified." in head[0])
    cov, gaps = res["coverage"], Counter(g["kind"] for g in res["coverage"]["gaps"])
    files = Counter((g["repo"], g["path"], g["extractor"]) for g in cov["gaps"] if g["kind"] == "file")
    check(f"{name}: coverage and its {len(cov['gaps'])} gaps are the report's, and the text counts them",
          (cov["read"], cov["excluded"]) == (len(r["files"]), len(r["excluded"]))
          and files == Counter((s["repo"], s["path"], s["plugin"]) for s in r["skipped"])
          and gaps["form"] == sum(o["gap"] for o in r["observations"])
          and f"files read {cov['read']}, excluded by policy {cov['excluded']}, not read {gaps['file']}, " in head[1]
          and f"unsupported forms {gaps['form']}," in head[1])
    if name == "graph":
        hand = {tuple(l.rstrip("\n").split("\t")) for l in open(pairs) if l.strip() and l[0] != "#"}
        pins = {(p["repo"], p["path"]) for p in r["pinned"]}
        inside = lambda spot: tuple(re.match(r"([^@]+)@[0-9a-f]+:(.*) bytes ", spot).groups()) in pins
        found = {k[:2] for k in got if k[2] == "go.require" and all(map(inside, k[3]))}
        check(f"graph: the {len(hand)} hand-labelled pairs, and no other, between the designated files", found == hand)
print("differences:", bad)
sys.exit(bad > 0)
```

</details>

<details>
<summary>spans.py</summary>

```python
"""spans.py <clones dir> <answer.json>: each field of the evidence has the bytes that Git holds there."""
import json, subprocess, sys
from collections import defaultdict
clones, answer = sys.argv[1:]
files = defaultdict(list)
for p in json.load(open(answer))["result"]["evidence"]:
    files[(p["repo"], p["rev"], p["path"])] += [(f["start"], f["len"], f["text"]) for f in p["fields"]]
fields = bad = 0
for repo in sorted({k[0] for k in files}):
    mine = [k for k in files if k[0] == repo]
    git = subprocess.Popen(["git", "-C", f"{clones}/{repo}.git", "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    for k in mine:
        git.stdin.write(f"{k[1]}:{k[2]}\n".encode()); git.stdin.flush()
        kind, size = git.stdout.readline().split()[1:]
        data = git.stdout.read(int(size)); git.stdout.read(1)
        for start, length, text in files[k]:
            fields += 1; bad += data[start:start + length] != text.encode()
    git.stdin.close(); git.wait()
print(f"{fields} fields in {len(files)} files, {bad} with other bytes in Git")
sys.exit(bad > 0 or fields == 0)
```

</details>

<details>
<summary>make.sh</summary>

```bash
# make.sh <dir> [unread]: four repositories with pins in <dir>/repos.tsv. `unread` adds three files that a scan cannot read.
set -eu
d=$1; mkdir -p "$d"; d=$(cd "$d" && pwd)
w() { mkdir -p "$(dirname "$d/$1")"; printf "$2" > "$d/$1"; }
w web/go.mod 'module example.com/web\n\nrequire (\n\texample.com/sdk v1.0.0\n\texample.com/twice v0.1.0\n\texample.com/shared v0.2.0\n\texample.com/absent v0.3.0 // indirect\n)\n\nreplace example.com/sdk => ../sdk\n'
w web/a.go 'package a\n\nimport sdk "example.com/sdk"\nimport "os"\nimport "example.com/shared"\n\nvar x, y = os.Getenv("PORT"), os.Getenv("PORT")\n'
w web/a_test.go 'package a\n\nimport "example.com/sdk"\nimport "example.com/twice"\n'
w web/examples/e.go 'package main\n\nimport "example.com/shared"\n'
w web/vendor/x.go 'package x\n\nimport "example.com/sdk"\n'
w web/testdata/go.mod 'module example.com/data\n'
w web/.github/workflows/ci.yml 'jobs:\n  a:\n    steps:\n      - uses: actions/checkout@v4\n'
w sdk/go.mod 'module example.com/sdk\n'
w sdk/copy/go.mod 'module example.com/twice\n'
w sdk/other/go.mod 'module example.com/twice\n'
w sdk/shared/go.mod 'module example.com/shared\n'
w sdk/self.go 'package sdk\n\nimport "example.com/sdk"\nimport "example.com/sdk/sub"\n'
w fork/go.mod 'module example.com/shared\n\nrequire example.com/shared v0.0.1\n'
w fork/f.go 'package shared\n\nimport "example.com/twice"\n'
w idle/go.mod 'module example.com/idle\n'
if [ "${2:-}" = unread ]; then
  w sdk/huge/go.mod 'module example.com/absent\n//'
  head -c 1100000 /dev/zero | tr '\0' x >> "$d/sdk/huge/go.mod"
  mkdir "$d/idle/l" && ln -s ../go.mod "$d/idle/l/go.mod"
  w web/bad.go 'package a\n\nimport "example.com/sdk"\n// \377\n'
fi
printf '# name\turl\tcommit\tlicence (SPDX)\n' > "$d/repos.tsv"
for r in fork idle sdk web; do
  git -C "$d/$r" init -q; git -C "$d/$r" add -f .
  git -C "$d/$r" -c user.name=t -c user.email=t@example.test commit -qm pin
  printf '%s\tfile://%s\t%s\tMIT\n' "$r" "$d/$r" "$(git -C "$d/$r" rev-parse HEAD)" >> "$d/repos.tsv"
done
```

</details>

<details>
<summary>parts.py</summary>

```python
"""parts.py <snapshot.jsonl> <answer.json>...: the parts of a dependency answer that refresh.sh --pins leaves out.
It shares no code with Mitos."""
import hashlib, json, sys
from collections import Counter

snapshot, *answers = sys.argv[1:]
raw = open(snapshot, "rb").read()
files = [r for r in map(json.loads, raw.splitlines()[1:]) if r["kind"] == "file"]
ends = Counter(r["end"] for r in files)
unread = Counter((r["repo"], r["path"], r["extractor"]) for r in files if r["end"] not in ("read", "excluded"))
assumes = {"go.require": ["GoMod"], "go.import-root": ["GoImport", "GoMod"]}
seen, bad = Counter(), Counter()
def check(what, ok):
    seen[what] += 1
    bad[what] += not ok

for name in answers:
    r = json.load(open(name))["result"]
    evidence, gaps = {e["id"]: e for e in r["evidence"]}, r["coverage"]["gaps"]
    check("the snapshot, unverified", (r["request"]["snapshot"], r["verification"], r["diagnostics"])
          == ("sha256:" + hashlib.sha256(raw).hexdigest(), "unverified", []))
    check("files read and left out", (r["coverage"]["read"], r["coverage"]["excluded"]) == (ends["read"], ends["excluded"]))
    check("files not read", Counter((g["repo"], g["path"], g["extractor"]) for g in gaps if g["kind"] == "file") == unread)
    # Only a go.mod that was not read could hold another declaration, and so change an answer.
    doubt = [i for i, g in enumerate(gaps) if g["kind"] == "file" and g["extractor"] == "GoMod"]
    used = set(r["answer"]["providers"])
    for f in r["answer"]["findings"]:
        asks = evidence[f["subject"]]["type"] in ("go.requirement", "go.import")
        found, reasons = f["answers"], f["reasons"]
        used |= {f["subject"]} | {a["value"]["id"] for a in found}
        check("outcome", f["outcome"] == ["unresolved", "one", "conflict"][min(len(found), 2)])
        check("gaps of an answer", sorted(f["gaps"]) == (doubt if asks else []))
        if found: check("reasons", reasons == [])
        elif asks: check("reasons", [(x["kind"], x["support"], x["wants"]) for x in reasons] == [("stopped", [f["subject"]], ["go.module"])])
        else: check("reasons", reasons == [{"kind": "no_rule"}])
        for a in found:
            for w in a["witnesses"]:
                check("assumptions", [x["name"] for x in w["assumes"]] == assumes[w["key"]["rule"]])
                check("status", (w["status"] == "confirmed") == (len(found) == 1 and not doubt))
    check("every id is in the evidence", used <= set(evidence))
for what in seen: print(f"{what}: {seen[what]} compared, {bad[what]} different")
sys.exit(bad.total() > 0)
```

</details>
