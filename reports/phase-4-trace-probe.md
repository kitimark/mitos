# The health probe of Kubernetes, traced

[#1364](https://github.com/kitimark/mitos/issues/1364) · [Hand labels](../eval/oracle/trace/README.md#the-kubernetes-probe) · [`mitos trace`](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/run/README.md#where-does-a-grpc-call-go)

Kubernetes checks a pod over gRPC with one call: `client.Check` at `pkg/probe/grpc/grpc.go:103`. This follows that call with
`mitos trace` and compares each answer with a reader of our own, which uses Go's type checker and shares no code with Mitos.
One comparison, on 26 December 2026, with Mitos at `b5533065`. Nothing runs it again.

**Mitos gives no wrong answer. It names the operation and the two servers that register it, and it leaves open what the two
repositories do not say.** Nothing about this call is confirmed, and nothing should be.

## The input

[`probe-repos.tsv`](../eval/oracle/trace/probe-repos.tsv) has two pins. The 13 pins of `run/repos.tsv` have grpc v1.85.0, and Kubernetes
requires v1.82.1.

| Repository | Commit |
|---|---|
| `kubernetes` | `c50e5395f1ae2d4a2c05f28fdcc38c0916cc1a32`, as in `run/repos.tsv` |
| `grpc` | `ebd8f06a09426fbece97157c95c3917abff28f4e`, which [`releases-reviewed.tsv`](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/run/releases-reviewed.tsv) gives as v1.82.1 |

## What the call gets

| Question | `mitos trace` | The Go reader and the source |
|---|---|---|
| Operation | `/grpc.health.v1.Health/Check`, not confirmed | The same, from the same generated method (`health/grpc_health_v1/health_grpc.pb.go:98` in grpc) |
| Declaration | Not found | Right: `health.proto` is in neither repository |
| Servers | 2, not confirmed: `interop/xds/server/server.go:279` and `:331` in grpc | The same 2, and no other in production code |
| Handler | Not found, with 2 gaps | `Server.Check` at `health/server.go:61` in grpc, for both |
| Target | Not found | Right: the address is `status.PodIP` and the port of the probe, known when the pod runs (`pkg/kubelet/prober/prober.go:196` and `:204`) |
| Source of the target | Not found | Follows from the target |

- **The operation is what Kubernetes sends.** Its own `Probe` function, run against a server that writes down the method it is asked for, asked for
  `/grpc.health.v1.Health/Check`.
- **It is not confirmed because of the declaration.** The rules want the `.proto` file, and they look for it in the repository of the generated code.
- **The two servers are candidates and not the pod.** Both are in grpc's own interop test server, and nothing in its path says that it is one. No file ties either to a probed pod.
- **The handler is a known limit.** Both servers get it from `health.NewServer()`, and #1364 leaves a handler that a function returns as a gap (its
  decision 6). Mitos reports the gap at both registrations, and does not say that there is no handler.

## Test doubles stay out

The two repositories register the health service 14 times. The snapshot has the same 14, and no other. `mitos trace` offers the two in production code.

| Where | Registrations | Role in Mitos |
|---|---:|---|
| Kubernetes, `pkg/probe/grpc/grpc_test.go` | 5 | test |
| Kubernetes, the `agnhost` image under `test/` | 1 | test |
| grpc, four `_test.go` files | 4 | test |
| grpc, `examples/` | 2 | example |
| grpc, `interop/xds/server/server.go` | 2 | source |

Kubernetes also has a `NewHealthClient` of its own, for storage drivers (`pkg/volume/csi/health_client.go:36`). It is not the generated client, and no answer uses it.

## Without the right grpc

Three more scans: Kubernetes alone, Kubernetes with grpc v1.85.0, and the 13 pins. In each, no question has an answer. The gap for the missing client is
the requirement of `google.golang.org/grpc v1.82.1` in Kubernetes' `go.mod`, of which Mitos says that no repository of the scan is known to be
the release. The generated file is the same in both releases, and Mitos still does not take it from the wrong one.

## Against the hand labels

`trace-labels`, which CI runs, reads the seven labelled files and gives no false unique answer. The whole repositories give two differences, both known:

- **Servers.** The labels have none, because the two of grpc are in a file that they do not list.
- **The reason for the target.** The labels say that nothing maps the address to a service. Mitos says that no environment was given. With `--env production` it says
  that it found no connection to an address from an environment variable, which is the real reason. The scan names no environment, so giving one cannot help here.

Of the 44 labelled fields, 36 are in the snapshot with the same bytes. The other 8 are parts that no model reads: how the connection is made and its
address (6), the name of a Go constant (1) and the variable that holds a handler (1).

## The other calls of the two repositories

They have 11 calls on a generated client in production code, the probe included.

- **Operation.** All 11 are those of the Go reader, from the same generated methods.
- **Three confirmed servers.** `NodePrepareResources`, `NodeUnprepareResources` and `NodeWatchResources` in `pkg/kubelet/cm/dra/plugin/dra_plugin.go` have a confirmed
  server and method. The Go reader finds the same one registration in production code for each, and the same method. The earlier check of these was a text search.
- **Not compared.** The servers of the other seven calls.

## What this does not show

- **Which server answers a probe.** No file of the two repositories says it.
- **Calls that Mitos reports as gaps**, such as a client that is stored in a field. The Go reader started from the calls that Mitos found. For the health service
  a search of the text shows that Kubernetes makes one client, the one here.
- **The copy of etcd in `vendor/`**, which registers the health service too. Mitos leaves `vendor/` out.
- **A deployed service.** The hand-made fixture covers that part.

## How it was run

A scan of the two pins reads 72,398 files and gives 116,576 observations and a snapshot of 38 MB. The first took 161 s with the clones and the build of the plugins. `mitos verify --rescan`
accepted the snapshot in 60 s. One run each, on 4 cores. A trace takes 2.8 to 2.9 s and 260 MB (six runs).

```sh
mitos scan --repos eval/oracle/trace/probe-repos.tsv --out probe
mitos trace --snapshot probe/snapshot.jsonl --repo kubernetes --path pkg/probe/grpc/grpc.go --byte 3216    # and --json
goread call kubernetes pkg/probe/grpc/grpc.go 3216
goread servers grpc/interop/xds google.golang.org/grpc/health/grpc_health_v1 Health Check server/server.go
python3 -I check.py work
```

`goread` ran once for each of the 11 calls, and once for each Go module that has a registration, in full checkouts at the pinned commits. A text search for the registering functions
chose the files. `check.py` compares the 11 answers with it, the 14 registrations and the labels with the snapshot, and the 18,156 fields that the answers cite with Git. It found no difference, and it reports each
of four planted errors: another operation, a dropped server, a position moved by one byte, and `agnhost` as production code.

<details>
<summary>goread (Go 1.27.5, golang.org/x/tools v0.54.0)</summary>

```go
// goread reads the source with go/types and shares no code with Mitos.
//
//	goread call <module dir> <file> <byte>            the call at that byte, what it invokes, and how its connection is dialled
//	goread servers <module dir> <package> <service> <method> <file> [<file> ...]   each call of Register<service>Server
package main

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"strconv"

	"golang.org/x/tools/go/packages"
)

func die(err error) {
	if err != nil {
		fmt.Fprintln(os.Stderr, "goread:", err)
		os.Exit(1)
	}
}

func load(dir string, files ...string) []*packages.Package {
	conf := &packages.Config{Dir: dir, Tests: true, Mode: packages.NeedName | packages.NeedFiles | packages.NeedCompiledGoFiles |
		packages.NeedImports | packages.NeedDeps | packages.NeedTypes | packages.NeedSyntax | packages.NeedTypesInfo | packages.NeedModule}
	var ask []string
	for _, f := range files {
		ask = append(ask, "./"+filepath.Dir(f))
	}
	pkgs, err := packages.Load(conf, ask...)
	die(err)
	for _, p := range pkgs {
		for _, e := range p.Errors {
			die(e)
		}
	}
	return pkgs
}

// find gives the package and the syntax of a file. A test variant holds the same file twice, and the first one does.
func find(pkgs []*packages.Package, file string) (*packages.Package, *ast.File) {
	var p0 *packages.Package
	var f0 *ast.File
	packages.Visit(pkgs, func(p *packages.Package) bool {
		for _, f := range p.Syntax {
			if f0 == nil && p.Fset.Position(f.Package).Filename == file {
				p0, f0 = p, f
			}
		}
		return f0 == nil
	}, nil)
	if f0 == nil {
		die(fmt.Errorf("%s is in no package that was loaded", file))
	}
	return p0, f0
}

// place names a position as <folder of the clone>/<path>:<line> byte <offset>.
func place(fs *token.FileSet, pos token.Pos) string {
	p := fs.Position(pos)
	top := filepath.Dir(p.Filename)
	for top != "/" {
		if _, err := os.Stat(filepath.Join(top, ".git")); err == nil {
			break
		}
		top = filepath.Dir(top)
	}
	name, err := filepath.Rel(filepath.Dir(top), p.Filename)
	die(err)
	return fmt.Sprintf("%s:%d byte %d", name, p.Line, p.Offset)
}

func callee(info *types.Info, c *ast.CallExpr) types.Object {
	switch f := ast.Unparen(c.Fun).(type) {
	case *ast.Ident:
		return info.Uses[f]
	case *ast.SelectorExpr:
		return info.Uses[f.Sel]
	}
	return nil
}

func full(o types.Object) string {
	if f, ok := o.(*types.Func); ok {
		return f.FullName()
	}
	return fmt.Sprint(o)
}

// wire gives the constant that a method of the generated client passes to Invoke or NewStream. The client is the type
// of the generated package that implements the whole interface of m, since two services can have a method of one name.
func wire(pkgs []*packages.Package, m *types.Func) (string, string) {
	whole := m.Signature().Recv().Type().Underlying().(*types.Interface)
	pkg, name := m.Pkg().Path(), m.Name()
	var value, at string
	packages.Visit(pkgs, func(p *packages.Package) bool {
		if p.PkgPath != pkg || value != "" {
			return value == ""
		}
		for _, f := range p.Syntax {
			for _, d := range f.Decls {
				fd, ok := d.(*ast.FuncDecl)
				if !ok || fd.Recv == nil || fd.Name.Name != name {
					continue
				}
				if !types.Implements(p.TypesInfo.Defs[fd.Name].(*types.Func).Signature().Recv().Type(), whole) {
					continue
				}
				ast.Inspect(fd, func(n ast.Node) bool {
					if c, ok := n.(*ast.CallExpr); ok {
						if o := callee(p.TypesInfo, c); o != nil && (o.Name() == "Invoke" || o.Name() == "NewStream") {
							for _, a := range c.Args {
								if v := p.TypesInfo.Types[a].Value; v != nil && v.Kind() == constant.String {
									value, at = constant.StringVal(v), place(p.Fset, fd.Name.Pos())
								}
							}
						}
					}
					return true
				})
			}
		}
		return true
	}, nil)
	return value, at
}

func call(root, file, at string) {
	b, err := strconv.Atoi(at)
	die(err)
	pkgs := load(root, file)
	p, f := find(pkgs, filepath.Join(root, file))
	tf := p.Fset.File(f.Package)
	pos := tf.Pos(b)
	var sel *ast.SelectorExpr
	var fn *ast.FuncDecl
	ast.Inspect(f, func(n ast.Node) bool {
		if n == nil || pos < n.Pos() || pos >= n.End() {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncDecl:
			fn = x
		case *ast.CallExpr:
			if s, ok := x.Fun.(*ast.SelectorExpr); ok && s.Sel.Pos() <= pos && pos < s.Sel.End() {
				sel = s
			}
		}
		return true
	})
	if sel == nil {
		die(fmt.Errorf("no method call at byte %d", b))
	}
	m := p.TypesInfo.Uses[sel.Sel].(*types.Func)
	fmt.Println("call:", place(p.Fset, sel.Sel.Pos()), "in", fn.Name.Name)
	fmt.Println("method:", m.FullName(), "of receiver type", p.TypesInfo.TypeOf(sel.X))
	fmt.Println("generated client:", place(p.Fset, m.Pos()))
	value, where := wire(pkgs, m)
	fmt.Println("operation:", value, "from", where)
	id, ok := sel.X.(*ast.Ident)
	if !ok {
		return
	}
	// The call whose result the function gives to the variable.
	made := func(o types.Object) (r *ast.CallExpr) {
		ast.Inspect(fn, func(n ast.Node) bool {
			if a, ok := n.(*ast.AssignStmt); ok && len(a.Rhs) == 1 {
				for _, l := range a.Lhs {
					if x, ok := l.(*ast.Ident); ok && p.TypesInfo.Defs[x] == o {
						r, _ = a.Rhs[0].(*ast.CallExpr)
					}
				}
			}
			return true
		})
		return
	}
	client := made(p.TypesInfo.Uses[id])
	if client == nil {
		return
	}
	fmt.Println("client made by:", full(callee(p.TypesInfo, client)), "at", place(p.Fset, client.Pos()))
	c, ok := client.Args[0].(*ast.Ident)
	if !ok {
		return
	}
	if dial := made(p.TypesInfo.Uses[c]); dial != nil {
		fmt.Println("connection made by:", full(callee(p.TypesInfo, dial)), "at", place(p.Fset, dial.Pos()))
		for _, a := range dial.Args {
			fmt.Printf("  argument at %s: %s, constant %v\n", place(p.Fset, a.Pos()), types.ExprString(a), p.TypesInfo.Types[a].Value != nil)
		}
	}
}

func servers(root, pkg, service, method string, files []string) {
	pkgs := load(root, files...)
	for _, file := range files {
		p, f := find(pkgs, filepath.Join(root, file))
		ast.Inspect(f, func(n ast.Node) bool {
			c, ok := n.(*ast.CallExpr)
			if !ok {
				return true
			}
			o := callee(p.TypesInfo, c)
			if o == nil || o.Pkg() == nil || o.Pkg().Path() != pkg || o.Name() != "Register"+service+"Server" {
				return true
			}
			name := c.Fun
			if s, ok := name.(*ast.SelectorExpr); ok {
				name = s.Sel
			}
			t := p.TypesInfo.TypeOf(c.Args[1])
			obj, _, _ := types.LookupFieldOrMethod(t, true, p.Types, method)
			fmt.Printf("%s | package %s | handler %s | %s at %s\n",
				place(p.Fset, name.Pos()), p.Name, t, method, place(p.Fset, obj.Pos()))
			return true
		})
	}
}

func main() {
	root, err := filepath.Abs(os.Args[2])
	die(err)
	switch os.Args[1] {
	case "call":
		call(root, os.Args[3], os.Args[4])
	case "servers":
		servers(root, os.Args[3], os.Args[4], os.Args[5], os.Args[6:])
	}
}
```

</details>

<details>
<summary>check.py</summary>

```python
"""check.py <dir>: `mitos trace --json` against what goread says, the hand labels and Git. It shares no code with Mitos.

The folder has probe.jsonl (the snapshot), traces/*.json, goread.txt, labels/ (testdata/kubernetes) and src/<repository>, the clones."""
import glob, json, re, subprocess, sys
from collections import Counter
from functools import cache

top = sys.argv[1]
bad = 0
def check(what, ok):
    global bad
    bad += not ok
    print("ok  " if ok else "FAIL", what)

@cache
def blob(repo, path):
    return subprocess.run(["git", "-C", f"{top}/src/{repo}", "show", f"HEAD:{path}"], capture_output=True, check=True).stdout

# What goread says. Kubernetes compiles the copy of grpc in vendor/, so the copy has to be the file of the release.
VENDOR = "kubernetes/vendor/google.golang.org/grpc/"
operation, servers, call, copies = {}, {}, None, set()
def at(text):
    path, byte = re.match(r"(\S+):\d+ byte (\d+)", text).groups()
    if path.startswith(VENDOR):
        copies.add(path[len(VENDOR):])
        path = "grpc/" + path[len(VENDOR):]
    return path, int(byte)
for line in open(f"{top}/goread.txt"):
    if m := re.match(r"call: (.*) in ", line): call = at(m[1])
    elif m := re.match(r"operation: (\S+) from (.*)", line): operation[call] = (m[1], at(m[2]))
    elif " | handler " in line:
        place, _, handler, method = line.rstrip("\n").split(" | ")
        name, where = method.split(" at ", 1)
        servers.setdefault(name, {})[at(place)] = (handler[len("handler "):], at(where))
check(f"the {len(copies)} vendored files are those of grpc v1.82.1", copies and all(
    blob("kubernetes", VENDOR.split("/", 1)[1] + p) == blob("grpc", p) for p in copies))

# A production file, by its path alone.
def production(path):
    return not (path.endswith("_test.go") or {"test", "testdata", "examples"} & set(path.split("/")[1:-1]))

# 1. Each trace.
seen, fields = set(), 0
for name in sorted(glob.glob(f"{top}/traces/*.json")):
    result = json.load(open(name))["result"]
    ev = {e["id"]: e for e in result["evidence"]}
    spot = lambda i: (f"{ev[i]['repo']}/{ev[i]['path']}", ev[i]["site"]["start"])
    wrong = 0
    for e in ev.values():
        data = blob(e["repo"], e["path"])
        for f in e["fields"]:
            fields += 1
            wrong += data[f["start"]:f["start"] + f["len"]] != f["text"].encode()
    trace = result["answer"]["trace"]
    found = {f["question"]: f for f in trace["findings"]}
    where = spot(trace["id"])
    seen.add(where)
    title = f"{where[0]} byte {where[1]}"
    want, stub = operation[where]
    got = found["operation"]["answers"]
    check(f"{title}: {want}, from the same generated method, and the bytes of Git",
          [a["value"]["name"] for a in got] == [want] and not wrong
          and all(stub in map(spot, w["key"]["support"]) for a in got for w in a["witnesses"]))
    method = want.rsplit("/", 1)[1]
    if method not in servers: continue
    mine = {p: v for p, v in servers[method].items() if production(p[0])}
    regs = {spot(a["value"]["id"]): {w["status"] for w in a["witnesses"]} for a in found["registrations"]["answers"]}
    check(f"  its {len(mine)} production registrations, and no other: {sorted(regs.values(), key=str)}", set(regs) == set(mine))
    defs = {spot(i) for a in found["definitions"]["answers"] for w in a["witnesses"] for i in w["key"]["support"]
            if ev[i]["type"] == "go.method"}
    print(f"      handler methods: goread {sorted({v[1] for v in mine.values()})}, mitos {sorted(defs)} ({found['definitions']['outcome']})")
    if defs: check("  the same handler methods", defs == {v[1] for v in mine.values()})
check(f"all {len(operation)} calls were traced", seen == set(operation))
print(f"      {fields} fields of evidence were looked up in Git")

# 2. The snapshot: every registration of the health service, and the fields of the labels.
health, spans, calls = {}, {}, set()
for line in open(f"{top}/probe.jsonl", "rb"):
    row = json.loads(line)
    path = f"{row.get('repo')}/{row.get('path')}"
    for f in row.get("found", []):
        by = {x["name"]: x for x in f["fields"]}
        if f["type"] == "grpc.registration" and by["register"]["text"] == "RegisterHealthServer":
            health[(path, by["register"]["start"])] = row["role"]
        if f["type"] == "grpc.client-call" and row["role"] == "source": calls.add((path, by["method"]["start"]))
        for x in f["fields"]: spans.setdefault((path, x["start"]), set()).add(x["text"])
check(f"the {len(servers['Check'])} registrations of the health service, and no other", set(health) == set(servers["Check"]))
check(f"their roles: {dict(Counter(health.values()))}", all((r == "source") == production(p) for (p, _), r in health.items()))
check(f"the {len(calls)} production client calls of the snapshot are those that were traced", calls == seen)
missing = []
rows = [l.rstrip("\n").split("\t") for l in open(f"{top}/labels/observations.tsv") if l[0] != "#"]
for r in rows:
    path, byte, text = f"{r[2]}/{r[3]}", int(r[7]), r[9]
    # The labels give `package.Name` as one field, and the models as two.
    parts = text.split(".") if r[6] in ("constructor", "register") else [text]
    for p in parts:
        if p not in spans.get((path, byte), ()): missing.append((r[0], r[6]))
        byte += len(p) + 1
print(f"      {len(rows) - len(set(missing))} of {len(rows)} labelled fields are in the snapshot. The others: {sorted(set(missing))}")
print("differences:", bad)
sys.exit(bad > 0)
```

</details>

<details>
<summary>The test that asks for the name on the wire</summary>

It ran in `pkg/probe/grpc` of Kubernetes through `go test -overlay`, so the checkout stayed as it is.

```go
package grpc

import (
	"net"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
)

// The real Probe against a server that registers nothing and says which method was asked for.
func TestWireName(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	var asked []string
	s := grpc.NewServer(grpc.UnknownServiceHandler(func(_ any, st grpc.ServerStream) error {
		m, _ := grpc.MethodFromServerStream(st)
		asked = append(asked, m)
		return status.Error(codes.Unimplemented, m)
	}))
	go s.Serve(l)
	r, out, err := New().Probe("127.0.0.1", "", l.Addr().(*net.TCPAddr).Port, 5*time.Second, ProbeOptions{})
	s.GracefulStop()
	t.Logf("asked %q, result %v, %s, %v", asked, r, out, err)
}
```

</details>
