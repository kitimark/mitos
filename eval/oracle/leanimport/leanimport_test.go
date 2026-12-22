package leanimport

import (
	"crypto/sha1"
	"fmt"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

var fixtures = []string{"headers", "workspace", "mitos"}

func each(t *testing.T, names []string, check func(*testing.T, *labels)) {
	for _, name := range names {
		t.Run(name, func(t *testing.T) {
			l, err := load(filepath.Join("testdata", name))
			if err != nil {
				t.Fatal(err)
			}
			check(t, l)
		})
	}
}

func same(t *testing.T, what string, got, want []string) {
	t.Helper()
	for _, g := range got {
		if !slices.Contains(want, g) {
			t.Errorf("%s: no label for %q", what, g)
		}
	}
	for _, w := range want {
		if !slices.Contains(got, w) {
			t.Errorf("%s: nothing supports the label %q", what, w)
		}
	}
	if len(got) != len(want) {
		t.Errorf("%s: %d labels and %d rows", what, len(want), len(got))
	}
}

func joined(rows [][]string) []string {
	var out []string
	for _, r := range rows {
		out = append(out, row(r...))
	}
	return out
}

func TestPins(t *testing.T) {
	rows, err := table("testdata/mitos", "pins.tsv")
	if err != nil {
		t.Fatal(err)
	}
	for _, r := range rows {
		data, err := os.ReadFile(filepath.Join("testdata/mitos/repos", r[0], r[3]))
		if err != nil {
			t.Errorf("%v: run eval/oracle/trace/fetch-pins.sh eval/oracle/leanimport/testdata/mitos", err)
			continue
		}
		if got := fmt.Sprintf("%x", sha1.Sum(fmt.Appendf(nil, "blob %d\x00%s", len(data), data))); got != r[4] {
			t.Errorf("%s/%s has blob %s, not %s", r[0], r[3], got, r[4])
		}
	}
}

func TestHeaders(t *testing.T) {
	each(t, fixtures, func(t *testing.T, l *labels) {
		var names []string
		for _, f := range l.files {
			names = append(names, f.name)
			src, err := l.read(f.name)
			if err != nil {
				t.Error(err)
				continue
			}
			if err := checkHeader(f, src); err != nil {
				t.Errorf("%s: %v", f.name, err)
			}
			if role := roleOf(f.name, src); role != f.role {
				t.Errorf("%s: role %s, labelled %s", f.name, role, f.role)
			}
		}
		tree, err := l.tree()
		if err != nil {
			t.Fatal(err)
		}
		same(t, "files", tree, names)
	})
}

func TestTargets(t *testing.T) {
	each(t, fixtures[1:], func(t *testing.T, l *labels) {
		configs := map[string][]target{}
		for _, x := range l.targets {
			configs[x.config] = append(configs[x.config], x)
		}
		for _, c := range l.contexts {
			for _, p := range c.packages {
				if p.mapping != "unexamined" && configs[path.Join(p.repo, p.dir, p.config)] == nil {
					t.Errorf("%s: no target of %s is labelled", c.name, p.name)
				}
			}
		}
		for config, targets := range configs {
			src, err := l.read(config)
			if err != nil {
				t.Error(err)
				continue
			}
			if strings.HasSuffix(config, ".lean") {
				for _, x := range targets {
					name := x.tokens[0]
					if !strings.HasSuffix(src[:name.at], "\nlean_"+x.kind+" ") || !strings.HasPrefix(src[name.at:], name.text+" where") {
						t.Errorf("%s: %s declares no such target", x.id, config)
					}
				}
				continue
			}
			found := blocks(src)
			if len(found) != len(targets) {
				t.Errorf("%s: %d targets and %d labels", config, len(found), len(targets))
				continue
			}
			for i, x := range targets {
				for k, key := range x.keys() {
					if found[i].kind != x.kind || found[i].values[key] != x.tokens[k] {
						t.Errorf("%s: %s is %v, labelled %v", x.id, key, found[i].values[key], x.tokens[k])
					}
				}
			}
		}
	})
}

func TestProviders(t *testing.T) {
	each(t, fixtures[1:], func(t *testing.T, l *labels) {
		commits := map[string]string{}
		if rows, err := table(l.dir, "pins.tsv"); err == nil {
			for _, r := range rows {
				if old, ok := commits[r[0]]; ok && old != r[2] {
					t.Errorf("pins.tsv has two commits of %s", r[0])
				}
				commits[r[0]] = r[2]
			}
		}
		modules := l.deriveModules()
		same(t, "modules.tsv", modules, joined(l.modules))
		built := map[string]bool{}
		for _, m := range modules {
			cells := strings.Split(m, "\t")
			built[cells[2]+"/"+cells[3]] = true
		}
		var answers, outcomes []string
		for _, c := range l.contexts {
			if err := l.checkPackages(c, commits); err != nil {
				t.Error(err)
			}
			toolchain, err := l.read(path.Join(c.repo, c.dir, "lean-toolchain"))
			if err != nil || toolchain != "leanprover/lean4:v4.37.1\n" {
				t.Errorf("%s: toolchain %q, %v", c.name, toolchain, err)
			}
			for _, ask := range c.asks {
				i := slices.IndexFunc(l.files, func(f file) bool { return f.name == ask })
				if i < 0 || !slices.ContainsFunc(modules, func(m string) bool {
					return strings.HasPrefix(m, c.name+"\t") && strings.Contains(m, "\t"+splitName(ask)+"\t")
				}) {
					t.Errorf("%s: %s is not a module there", c.name, ask)
					continue
				}
				for _, o := range l.files[i].imports {
					a, outcome := l.resolve(c, o)
					answers, outcomes = append(answers, a...), append(outcomes, outcome)
				}
			}
		}
		for _, f := range l.files {
			asked := slices.ContainsFunc(l.contexts, func(c context) bool { return slices.Contains(c.asks, f.name) })
			if built[f.name] && !asked && len(f.imports) > 0 {
				t.Errorf("%s: no context asks about its imports", f.name)
			}
			for _, o := range f.imports {
				if !built[f.name] {
					why := "no-context"
					if unsupported(o.module) {
						why += ",unsupported-component"
					}
					outcomes = append(outcomes, row("-", o.id, "unresolved", "no", why))
				}
			}
		}
		same(t, "answers.tsv", answers, joined(l.answers))
		same(t, "outcomes.tsv", outcomes, joined(l.outcomes))
	})
}

// TestLean compares the labels with Lean's header parsers. test.sh sets LEAN_COMPARE when lean is on
// PATH, because the rest of the check needs no Lean.
func TestLean(t *testing.T) {
	if os.Getenv("LEAN_COMPARE") == "" {
		t.Skip("LEAN_COMPARE is not set")
	}
	each(t, fixtures, func(t *testing.T, l *labels) {
		args := []string{"--run", "parse.lean"}
		for _, f := range l.files {
			args = append(args, filepath.Join(l.dir, "repos", f.name))
		}
		out, err := exec.Command("lean", args...).Output()
		if err != nil {
			t.Fatal(err)
		}
		got := map[string][]string{}
		for line := range strings.Lines(string(out)) {
			kind, rest, _ := strings.Cut(strings.TrimSuffix(line, "\n"), "\t")
			name, cells, _ := strings.Cut(rest, "\t")
			got[kind+" "+name] = append(got[kind+" "+name], cells)
		}
		for i, f := range l.files {
			name := args[i+2]
			full, lake := got["file "+name], got["lake "+name]
			if len(full) != 1 || len(lake) != 1 {
				t.Errorf("%s: Lean printed %d and %d rows", f.name, len(full), len(lake))
				continue
			}
			var imports, lakeImports, implicit []string
			if f.implicit != "-" {
				implicit = []string{row("-", "-", "Init"), row("meta", "-", "Init")}
			}
			for _, o := range f.imports {
				cells := []string{}
				for _, x := range o.tokens {
					cells = append(cells, x.cell())
				}
				module := strings.Join(o.module, "|")
				imports = append(imports, row(append(cells, module)...))
				lakeImports = append(lakeImports, row(o.tokens[1].word(), o.tokens[3].word(), module))
			}
			lakeImports = slices.Concat(implicit, lakeImports)
			agree := slices.Equal(got["import "+name], imports) && slices.Equal(got["implicit "+name], implicit)
			lakeAgrees := lake[0] == "ok" && slices.Equal(got["lake-import "+name], lakeImports)
			state, _, _ := strings.Cut(f.state, ":")
			switch state {
			case "ok":
				if want := row("ok", f.module.cell(), f.prelude.cell(), fmt.Sprint(f.end)); full[0] != want || !agree || !lakeAgrees {
					t.Errorf("%s: Lean reads %q %q, Lake %q %q", f.name, full, got["import "+name], lake, got["lake-import "+name])
				}
			case "invalid":
				if !strings.HasPrefix(full[0], "invalid\t") {
					t.Errorf("%s: Lean accepts it", f.name)
				}
			case "unsupported":
				if !strings.HasPrefix(full[0], "ok\t") || lake[0] != "ok" {
					t.Errorf("%s: a parser refuses it, so it is invalid", f.name)
				}
			}
		}
	})
}

func (t token) cell() string {
	if !t.present() {
		return "-"
	}
	return fmt.Sprintf("%d:%s", t.at, t.text)
}

func (t token) word() string {
	if !t.present() {
		return "-"
	}
	return t.text
}

// TestRefusals plants wrong labels that the right labels cannot show to be caught.
func TestRefusals(t *testing.T) {
	src := "import A\nimport B\n"
	a := occurrence{"a-1", "x", []token{{}, {}, {0, "import"}, {}, {7, "A"}}, []string{"A"}}
	b := occurrence{"a-2", "x", []token{{}, {}, {9, "import"}, {}, {16, "B"}}, []string{"B"}}
	header := func(end int, imports ...occurrence) file {
		return file{name: "x", state: "ok", implicit: "Init,meta Init", end: end, imports: imports}
	}
	if err := checkHeader(header(len(src), a, b), src); err != nil {
		t.Errorf("the right labels: %v", err)
	}
	for name, f := range map[string]file{
		"an import after the end":  header(9, a),
		"an import between labels": header(len(src), b),
		"labels out of order":      header(len(src), b, a),
		"a header that ends late":  header(len(src)+1, a, b),
	} {
		if checkHeader(f, src) == nil {
			t.Errorf("accepted %s", name)
		}
	}
	for _, c := range []struct {
		glob, module string
		want         bool
	}{
		{"A", "A", true}, {"A", "A.B", false}, {"A.+", "A", false}, {"A.+", "A.B", true},
		{"A.*", "A", true}, {"A.*", "A.B.C", true}, {"A.+", "AB.C", false},
	} {
		if got := globHolds(c.glob, components(c.module)); got != c.want {
			t.Errorf("%s holds %s: %v", c.glob, c.module, got)
		}
	}
}
