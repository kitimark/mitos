package main

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// Three small repositories. The positions, roles and answers below are written by hand.
var pinnedRepos = map[string]map[string]string{
	"web": {
		"go.mod":          "module example.com/web\n\nrequire example.com/sdk v1.0.0\n\nrequire example.com/twice v0.1.0\n",
		"a.go":            "package a\n\nimport sdk \"example.com/sdk\"\nimport \"os\"\n\nvar x, y = os.Getenv(\"PORT\"), os.Getenv(\"PORT\")\n",
		"a_test.go":       "package a\n\nimport \"example.com/sdk\"\n",
		"vendor/x.go":     "package x\n\nimport \"example.com/sdk\"\n",
		"testdata/go.mod": "module example.com/data\n",
		"listed.go":       "package a\n",
		"README.md":       "example.com/sdk\n",
	},
	"sdk": {
		"go.mod":       "module example.com/sdk\n",
		"copy/go.mod":  "module example.com/twice\n",
		"other/go.mod": "module example.com/twice\n",
		"self.go":      "package sdk\n\nimport \"example.com/sdk\"\n",
	},
}

type entry struct {
	extractor, repo, path, end string
	found                      []saying
}

type saying struct {
	typ    string
	fields []savedField
}

func one(typ, name string, start int, text string) saying {
	return saying{typ, []savedField{{name, start, text}}}
}

func handWritten() []entry {
	const sdk = "example.com/sdk"
	required := func(path, version string) saying {
		return saying{"go.requirement", []savedField{{"module", 0, path}, {"version", 0, version}}}
	}
	return []entry{
		{"GoMod", "web", "go.mod", "source", []saying{one("go.module", "module", 7, "example.com/web"),
			required(sdk, "v1.0.0"), required("example.com/twice", "v0.1.0")}},
		{"GoMod", "web", "testdata/go.mod", "source", []saying{one("go.module", "module", 7, "example.com/data")}},
		{"GoMod", "sdk", "go.mod", "source", []saying{one("go.module", "module", 7, sdk)}},
		{"GoMod", "sdk", "copy/go.mod", "source", []saying{one("go.module", "module", 7, "example.com/twice")}},
		{"GoMod", "sdk", "other/go.mod", "source", []saying{one("go.module", "module", 7, "example.com/twice")}},
		{"GoImport", "web", "a.go", "source", []saying{
			{"go.import", []savedField{{"alias", 18, "sdk"}, {"package", 23, sdk}}}, one("go.import", "package", 48, "os")}},
		{"GoImport", "web", "a_test.go", "test", []saying{one("go.import", "package", 19, sdk)}},
		{"GoImport", "web", "vendor/x.go", "excluded vendored", nil},
		{"GoImport", "sdk", "self.go", "source", []saying{one("go.import", "package", 21, sdk)}},
		{"GoEnv", "web", "a.go", "source", []saying{one("go.env-read", "key", 75, "PORT"), one("go.env-read", "key", 94, "PORT")}},
		{"GoEnv", "web", "a_test.go", "test", nil},
		{"GoEnv", "web", "vendor/x.go", "excluded vendored", nil},
		{"GoEnv", "sdk", "self.go", "source", nil},
		{"GoImport", "web", "listed.go", "test", nil},
		{"GoEnv", "web", "listed.go", "test", nil},
	}
}

type object = map[string]any

// fixture has the repositories as commits, and what the oracles read of them.
type fixture struct {
	args   []string // repos.tsv, the clones and the snapshot
	repos  []repoPin
	listed string // the table of listed test files, with web/listed.go
	pins   []object
	oracle *pinned
}

func pinFixture(t *testing.T, repositories map[string]map[string]string) *fixture {
	t.Helper()
	dir := t.TempDir()
	table, pins := "# name\turl\tcommit\tlicence (SPDX)\n", []object{}
	listed := "# repository\tcommit\tpath\tblob\treason\n"
	for _, name := range []string{"web", "sdk"} {
		clone := filepath.Join(dir, "clones", name+".git")
		git := func(args ...string) string {
			cmd := exec.Command("git", append([]string{"-C", clone, "-c", "user.name=t", "-c", "user.email=t@example.test"}, args...)...)
			out, err := cmd.Output()
			must(t, err)
			return strings.TrimSpace(string(out))
		}
		must(t, os.MkdirAll(clone, 0o755))
		git("init", "-q")
		for path, text := range repositories[name] {
			must(t, os.MkdirAll(filepath.Join(clone, filepath.Dir(path)), 0o755))
			must(t, os.WriteFile(filepath.Join(clone, path), []byte(text), 0o644))
		}
		git("add", "-f", ".")
		git("commit", "-qm", "pin")
		url, commit := "https://example.com/"+name, git("rev-parse", "HEAD")
		if _, ok := repositories[name]["listed.go"]; ok {
			listed += url + "\t" + commit + "\tlisted.go\t" + git("rev-parse", "HEAD:listed.go") + "\ta stub\n"
		}
		table += name + "\t" + url + "\t" + commit + "\tMIT\n"
		pins = append(pins, object{"name": name, "url": url, "commit": commit})
	}
	args := []string{filepath.Join(dir, "repos.tsv"), filepath.Join(dir, "clones"), filepath.Join(dir, "snapshot.jsonl")}
	must(t, os.WriteFile(args[0], []byte(table), 0o644))
	reviewed := filepath.Join(dir, "listed.tsv")
	must(t, os.WriteFile(reviewed, []byte(listed), 0o644))
	repos, err := readRepos(args[0])
	must(t, err)
	oracle, err := readPins(repos, args[1], reviewed)
	must(t, err)
	return &fixture{args, repos, reviewed, pins, oracle}
}

// scanned writes a snapshot with the entries.
func (f *fixture) scanned(t *testing.T, entries []entry) {
	t.Helper()
	lines := []object{{"version": 6, "repos": f.pins}, {"kind": "file", "extractor": "LeanImport", "repo": "web", "path": "x.lean"}}
	for _, e := range entries {
		line := object{"kind": "file", "extractor": e.extractor, "repo": e.repo, "path": e.path}
		if end, why, left := strings.Cut(e.end, " "); left {
			line["end"], line["why"] = end, why
		} else {
			line["end"], line["role"] = "read", e.end
		}
		var found []object
		for _, s := range e.found {
			found = append(found, object{"type": s.typ, "fields": s.fields})
		}
		line["found"] = found
		lines = append(lines, line)
	}
	var snapshot strings.Builder
	for _, line := range lines {
		must(t, json.NewEncoder(&snapshot).Encode(line))
	}
	must(t, os.WriteFile(f.args[2], []byte(snapshot.String()), 0o644))
}

func (f *fixture) differs(t *testing.T, entries []entry) (bool, string) {
	t.Helper()
	f.scanned(t, entries)
	mitos, err := readScan(f.args[2], f.repos)
	must(t, err)
	var out strings.Builder
	r := &report{out: &out}
	compareScans(r, f.oracle, mitos)
	return r.differences > 0, out.String()
}

func TestPinsScan(t *testing.T) {
	f := pinFixture(t, pinnedRepos)
	if differs, out := f.differs(t, handWritten()); differs {
		t.Fatalf("the hand-written scan differs:\n%s", out)
	}
	at := func(extractor, path string) func([]entry) *entry {
		return func(es []entry) *entry {
			return &es[slices.IndexFunc(es, func(e entry) bool { return e.extractor == extractor && e.path == path })]
		}
	}
	for name, change := range map[string]func([]entry){
		"one of two equal reads is missing": func(es []entry) { e := at("GoEnv", "a.go")(es); e.found = e.found[:1] },
		"a read stands at another byte":     func(es []entry) { at("GoEnv", "a.go")(es).found[1].fields[0].Start = 75 },
		"an alias is lost":                  func(es []entry) { f := &at("GoImport", "a.go")(es).found[0]; f.fields = f.fields[1:] },
		"a test file counts as source":      func(es []entry) { at("GoImport", "a_test.go")(es).end = "source" },
		"a vendored file is read":           func(es []entry) { at("GoImport", "vendor/x.go")(es).end = "source" },
		"a requirement is missing":          func(es []entry) { e := at("GoMod", "go.mod")(es); e.found = e.found[:2] },
		"a file is missing":                 func(es []entry) { *at("GoEnv", "a_test.go")(es) = entry{extractor: "LeanImport"} },
	} {
		t.Run(name, func(t *testing.T) {
			es := handWritten()
			change(es)
			if differs, out := f.differs(t, es); !differs {
				t.Fatalf("no difference:\n%s", out)
			}
		})
	}
}

// graphOf is the answer to `mitos graph --json` on the hand-written scan. An id is the position of the
// observation in it.
func graphOf(entries []entry) object {
	scopes := map[string]string{"source": "runtime", "test": "test"}
	var evidence []object
	for _, e := range entries {
		for _, s := range e.found {
			scope := scopes[e.end]
			evidence = append(evidence, object{"id": len(evidence), "repo": e.repo, "path": e.path, "type": s.typ, "scope": scope, "fields": s.fields})
		}
	}
	answered := func(id int, rule, status string, providers ...int) object {
		var answers []object
		for _, p := range providers {
			answers = append(answers, object{"value": object{"kind": "occurrence", "id": p},
				"witnesses": []object{{"key": object{"rule": rule, "support": []int{id, p}}, "status": status}}})
		}
		return object{"subject": id, "answers": answers, "reasons": []object{}}
	}
	open := func(id int, kind, rule string) object {
		return object{"subject": id, "answers": []object{}, "reasons": []object{{"kind": kind, "rule": rule}}}
	}
	link := func(consumer, provider, kind, key, scope string) object {
		return object{"consumer": consumer, "provider": provider, "ident": object{"kind": kind, "key": key}, "scope": scope}
	}
	return object{"version": 1, "result": object{
		"request": object{"query": object{"kind": "graph"}, "scopes": []string{"runtime", "dev", "test", "build"}},
		"answer": object{
			"providers": []int{0, 3, 4, 5, 6},
			"findings": []object{
				answered(1, "go.require", "confirmed", 4), answered(2, "go.require", "inferred", 5, 6),
				answered(7, "go.import-root", "confirmed", 4), open(8, "stopped", "go.import-root"),
				answered(9, "go.import-root", "confirmed", 4), answered(10, "go.import-root", "confirmed", 4),
				open(11, "no_rule", ""), open(12, "no_rule", ""),
			},
			"unlisted": 0,
			"edges": []object{
				link("web", "sdk", "go-module", "example.com/sdk", "runtime"),
				link("web", "sdk", "go-module", "example.com/twice", "runtime"), link("web", "sdk", "go-module", "example.com/twice", "runtime"),
				link("web", "sdk", "go-package", "example.com/sdk", "runtime"), link("web", "sdk", "go-package", "example.com/sdk", "test"),
				link("sdk", "sdk", "go-package", "example.com/sdk", "runtime"),
			},
		},
		"evidence": evidence,
	}}
}

func TestPinsAnswers(t *testing.T) {
	f := pinFixture(t, pinnedRepos)
	check := func(t *testing.T, response object) (bool, string) {
		t.Helper()
		file := filepath.Join(t.TempDir(), "response.json")
		text, err := json.Marshal(response)
		must(t, err)
		must(t, os.WriteFile(file, text, 0o644))
		var out strings.Builder
		r := &report{out: &out}
		must(t, compareResponse(r, f.oracle, file))
		return r.differences > 0, out.String()
	}
	narrowed := func(query object, scopes []string, providers, findings []int, unlisted int) object {
		g := graphOf(handWritten())
		result := g["result"].(object)
		result["request"] = object{"query": query, "scopes": scopes}
		answer := result["answer"].(object)
		delete(answer, "edges")
		all := answer["findings"].([]object)
		var kept []object
		for _, f := range all {
			if slices.Contains(findings, f["subject"].(int)) {
				kept = append(kept, f)
			}
		}
		answer["providers"], answer["findings"], answer["unlisted"] = providers, kept, unlisted
		return g
	}
	every := []string{"runtime", "dev", "test", "build"}
	for name, response := range map[string]object{
		"graph":     graphOf(handWritten()),
		"providers": narrowed(object{"kind": "providers"}, every, []int{0, 3, 4, 5, 6}, []int{1, 2, 7, 9, 10}, 3),
		"consumers": narrowed(object{"kind": "consumers", "key": "example.com/sdk"}, every, []int{4}, []int{1, 7, 9, 10}, 0),
		"consumers of a declaration that nothing uses": narrowed(object{"kind": "consumers", "key": "example.com/web"}, every, []int{0}, nil, 0),
		"consumers of a key without a declaration": narrowed(object{"kind": "consumers", "ident_kind": "env", "key": "PORT"}, every,
			nil, []int{11, 12}, 0),
		"consumers in tests":             narrowed(object{"kind": "consumers", "key": "example.com/sdk"}, []string{"test"}, []int{4}, []int{9}, 0),
		"explain":                        narrowed(object{"kind": "explain", "consumer": "web", "provider": "sdk"}, every, []int{4, 5, 6}, []int{1, 2, 7, 9}, 3),
		"explain a repository by itself": narrowed(object{"kind": "explain", "consumer": "sdk", "provider": "sdk"}, every, []int{4, 5, 6}, []int{10}, 0),
	} {
		t.Run(name, func(t *testing.T) {
			if differs, out := check(t, response); differs {
				t.Fatalf("the hand-written answer differs:\n%s", out)
			}
		})
	}
	answer := func(g object) object { return g["result"].(object)["answer"].(object) }
	finding := func(g object, i int) object { return answer(g)["findings"].([]object)[i] }
	for name, change := range map[string]func(object){
		"a declaration is missing":     func(g object) { answer(g)["providers"] = []int{0, 4, 5, 6} },
		"a reference is missing":       func(g object) { answer(g)["findings"] = answer(g)["findings"].([]object)[1:] },
		"one of two providers is lost": func(g object) { f := finding(g, 1); f["answers"] = f["answers"].([]object)[:1] },
		"a conflict is confirmed": func(g object) {
			finding(g, 1)["answers"].([]object)[0]["witnesses"].([]object)[0]["status"] = "confirmed"
		},
		"another support": func(g object) {
			finding(g, 0)["answers"].([]object)[0]["witnesses"].([]object)[0]["key"].(object)["support"] = []int{2, 4}
		},
		"an answer is given to a read":       func(g object) { finding(g, 6)["answers"] = finding(g, 0)["answers"] },
		"an edge is missing":                 func(g object) { answer(g)["edges"] = answer(g)["edges"].([]object)[1:] },
		"an edge has the wrong scope":        func(g object) { answer(g)["edges"].([]object)[4]["scope"] = "runtime" },
		"a reference is hidden in the count": func(g object) { answer(g)["unlisted"] = 1 },
	} {
		t.Run(name, func(t *testing.T) {
			g := graphOf(handWritten())
			change(g)
			if differs, out := check(t, g); !differs {
				t.Fatalf("no difference:\n%s", out)
			}
		})
	}
}

func TestPinsRefuses(t *testing.T) {
	f := pinFixture(t, pinnedRepos)
	f.scanned(t, handWritten())
	args := f.args
	if differs, err := comparePins(&strings.Builder{}, f.listed, args); differs || err != nil {
		t.Fatalf("the whole program: %v, %v", differs, err)
	}
	write := func(name, text string) string {
		file := filepath.Join(t.TempDir(), name)
		must(t, os.WriteFile(file, []byte(text), 0o644))
		return file
	}
	for name, bad := range map[string][]string{
		"no snapshot":               args[:2],
		"a snapshot of version 5":   {args[0], args[1], write("old", `{"version":5}`)},
		"a snapshot of other pins":  {args[0], args[1], write("other", `{"version":6,"repos":[]}`)},
		"clones that are not there": {args[0], t.TempDir(), args[2]},
		"an error response":         append(slices.Clone(args), write("error", `{"version":1,"error":{"code":"incomplete_scan"}}`)),
		"a trace":                   append(slices.Clone(args), write("trace", `{"version":1,"result":{"request":{"query":{"kind":"trace"},"scopes":["runtime"]}}}`)),
	} {
		t.Run(name, func(t *testing.T) {
			if _, err := comparePins(&strings.Builder{}, f.listed, bad); err == nil {
				t.Fatal("accepted")
			}
		})
	}
}

// A workflow is read by a Lean program, so this has a repository and a subtest of its own.
func TestPinsWorkflow(t *testing.T) {
	t.Run("GhaUses", func(t *testing.T) {
		const file = ".github/workflows/ci.yml"
		f := pinFixture(t, map[string]map[string]string{"web": {
			file:                               "jobs:\n  a:\n    steps:\n      - uses: actions/checkout@v4\n",
			".github/workflows/old/ci.yml":     "jobs: {}\n",
			".github/actions/setup/action.yml": "runs: {}\n",
		}, "sdk": {"README.md": ""}})
		step := one("gha.uses", "value", 33, "actions/checkout@v4")
		if differs, out := f.differs(t, []entry{{"GhaUses", "web", file, "source", []saying{step}}}); differs {
			t.Fatalf("the hand-written scan differs:\n%s", out)
		}
		if differs, _ := f.differs(t, []entry{{"GhaUses", "web", file, "source", []saying{step, step}}}); !differs {
			t.Fatal("a step that is read twice is no difference")
		}
	})
}

func TestGoFileEnd(t *testing.T) {
	for path, want := range map[string]string{
		"main.go": "source", "vendor/a/x_test.go": "excluded vendored", "a/testdata/x.go": "excluded testdata",
		"_a/x.go": "excluded ignored", "a/.x.go": "excluded ignored", "examples/x_test.go": "test",
		"examples/test/x.go": "example", "test/x.pb.go": "test", "a/mocks/x.go": "test", "contest/x.go": "source",
		"a/x.pb.go": "generated", "a/x.pb.gw.go": "generated", "a/zz_generated.x.go": "generated", "a/x_pb.go": "source",
	} {
		if got := goFileEnd(path); got != want {
			t.Errorf("%s: %s, want %s", path, got, want)
		}
	}
}
