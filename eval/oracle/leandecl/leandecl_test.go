package leandecl

import (
	"crypto/sha1"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

var fixtures = []string{"cases", "mitos"}

func each(t *testing.T, check func(*testing.T, *labels)) {
	for _, name := range fixtures {
		t.Run(name, func(t *testing.T) {
			l, err := load(filepath.Join("testdata", name))
			if err != nil {
				t.Fatal(err)
			}
			check(t, l)
		})
	}
}

// same compares two lists as sets, and refuses a repeated label.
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

func TestPins(t *testing.T) {
	rows, err := table("testdata/mitos", "pins.tsv")
	if err != nil {
		t.Fatal(err)
	}
	for _, r := range rows {
		data, err := os.ReadFile(filepath.Join("testdata/mitos/repos", r[0], r[3]))
		if err != nil {
			t.Errorf("%v: run eval/oracle/trace/fetch-pins.sh eval/oracle/leandecl/testdata/mitos", err)
			continue
		}
		if got := fmt.Sprintf("%x", sha1.Sum(fmt.Appendf(nil, "blob %d\x00%s", len(data), data))); got != r[4] {
			t.Errorf("%s/%s has blob %s, not %s", r[0], r[3], got, r[4])
		}
	}
}

func TestFiles(t *testing.T) {
	each(t, func(t *testing.T, l *labels) {
		var names []string
		for _, f := range l.files {
			names = append(names, f.name)
			src, err := l.read(f.name)
			if err != nil {
				t.Error(err)
				continue
			}
			repo, path, _ := strings.Cut(f.name, "/")
			role := roleOf(path, src)
			if strings.Contains(repo, "@") { // the output of a mutant
				role = "cheat"
			}
			if role != f.role {
				t.Errorf("%s: role %s, labelled %s", f.name, role, f.role)
			}
			if dotted := "." + strings.ReplaceAll(strings.TrimSuffix(path, ".lean"), "/", "."); f.module != "-" && !strings.HasSuffix(dotted, "."+f.module) {
				t.Errorf("%s: module %s", f.name, f.module)
			}
		}
		found, err := tree(filepath.Join(l.dir, "repos"))
		if err != nil {
			t.Fatal(err)
		}
		same(t, "files.tsv", found, names)
	})
}

func TestDeclarations(t *testing.T) {
	each(t, func(t *testing.T, l *labels) {
		for _, d := range l.decls {
			if !d.name.present() {
				continue
			}
			src, err := l.read(d.file)
			if err != nil {
				t.Error(err)
				continue
			}
			if err := checkDeclaration(d, src); err != nil {
				t.Errorf("%s: %v", d.id, err)
			}
		}
		for _, e := range l.envs {
			names := map[string]string{}
			for _, d := range l.decls {
				if !l.visible(e, d) {
					continue
				}
				if other := names[d.qualified]; other != "" {
					t.Errorf("%s: %s and %s are both %s", e.name, other, d.id, d.qualified)
				}
				names[d.qualified] = d.id
			}
		}
	})
}

func TestUses(t *testing.T) {
	each(t, func(t *testing.T, l *labels) {
		ids := map[string]bool{}
		for _, u := range l.uses {
			if _, ok := l.file(u.file); !ok || ids[u.id] {
				t.Errorf("%s: a repeated id, or no such file", u.id)
			}
			ids[u.id] = true
			if c, ok := l.decl(u.constant); ok && !l.seen(u.file, c) {
				t.Errorf("%s: no environment of %s has %s", u.id, u.file, u.constant)
			}
		}
		for _, f := range l.files {
			src, err := l.read(f.name)
			if err != nil {
				t.Error(err)
				continue
			}
			var got, want []string
			for _, x := range spelled(src, l.names) {
				got = append(got, fmt.Sprintf("%d:%s", x.at, x.text))
			}
			kinds := lex(src)
			for _, u := range l.uses {
				if u.file != f.name {
					continue
				}
				want = append(want, fmt.Sprintf("%d:%s", u.name.at, u.name.text))
				if !strings.HasPrefix(src[min(u.name.at, len(src)):], u.name.text) {
					t.Errorf("%s: other bytes are at %d", u.id, u.name.at)
				} else if f.role == "config" {
					if u.class != "config" {
						t.Errorf("%s: %s in a config file", u.id, u.class)
					}
				} else if err := l.checkUse(u, src, kinds); err != nil {
					t.Errorf("%s: %v", u.id, err)
				}
			}
			same(t, f.name, got, want)
		}
		for _, d := range l.decls {
			i := slices.IndexFunc(l.uses, func(u use) bool { return u.class == "binder" && u.constant == d.id })
			watched := slices.ContainsFunc(l.uses, func(u use) bool { return u.class == "reference" && u.constant == d.id })
			if watched && d.name.present() && i < 0 {
				t.Errorf("%s has uses and no binder", d.id)
			}
		}
	})
}

func TestDependencies(t *testing.T) {
	each(t, func(t *testing.T, l *labels) {
		for _, err := range l.checkDependencies() {
			t.Error(err)
		}
		for _, r := range l.rows["helpers.tsv"] {
			e, ok := l.env(r[0])
			owner, known := l.decl(r[4])
			if !ok || !known || !slices.Contains(e.members, r[1]+"/"+r[2]) || !strings.HasPrefix(r[3], owner.qualified+".") {
				t.Errorf("helpers.tsv: %q", r)
			}
		}
	})
}

func TestEnvironments(t *testing.T) {
	each(t, func(t *testing.T, l *labels) {
		for _, e := range l.envs {
			if e.toolchain != "leanprover/lean4:v4.37.1" {
				t.Errorf("%s: toolchain %s", e.name, e.toolchain)
			}
			for _, m := range e.members {
				if f, ok := l.file(m); !ok || f.module == "-" {
					t.Errorf("%s: %s is no labelled module", e.name, m)
				}
			}
		}
		var sets, got, want []string
		for _, r := range l.rows["records.tsv"] {
			if e, _ := l.env(r[1]); !slices.Contains(e.members, r[2]+"/"+r[3]) && r[9] != "no-source" {
				t.Errorf("records.tsv: %s has no %s/%s", r[1], r[2], r[3])
				continue
			}
			if v, err := l.verdict(r); err != nil || v != r[9] {
				t.Errorf("%s %s %s: verdict %s, %v, labelled %s", r[0], r[1], r[3], v, err, r[9])
			}
		}
		for _, r := range l.rows["unexamined.tsv"] {
			if !slices.Contains(sets, r[0]) {
				sets = append(sets, r[0])
			}
			want = append(want, r[0]+" "+r[1]+" "+r[2]+"/"+r[3]+" "+r[4])
		}
		for _, r := range l.rows["records.tsv"] {
			if !slices.Contains(sets, r[0]) {
				t.Errorf("unexamined.tsv has no set %s", r[0])
			}
		}
		for _, set := range sets {
			got = append(got, l.unexamined(set)...)
		}
		same(t, "unexamined.tsv", got, want)
		for _, r := range l.rows["outcomes.tsv"] {
			c, constant := l.decl(r[3])
			if !slices.Contains(l.names, c.qualified[strings.LastIndex(c.qualified, ".")+1:]) {
				t.Errorf("%s: names.tsv does not have the name of %s", r[0], r[3])
			}
			if _, ok := l.env(r[2]); !ok || !constant || !slices.Contains(sets, r[1]) || r[4] != "references" && r[4] != "dependencies" {
				t.Errorf("%s: no such set, environment, constant or relation", r[0])
				continue
			}
			if o := l.outcome(r[1], r[2], r[3], r[4]); !slices.Equal(o, r[5:]) {
				t.Errorf("%s: %q, labelled %q", r[0], o, r[5:])
			}
		}
	})
}

func TestSubstitutions(t *testing.T) {
	each(t, func(t *testing.T, l *labels) {
		if err := l.checkSubstitutions(); err != nil {
			t.Error(err)
		}
		if err := l.checkCompiled(); err != nil {
			t.Error(err)
		}
	})
}

func TestLinks(t *testing.T) {
	l, err := load("testdata/mitos")
	if err != nil {
		t.Fatal(err)
	}
	src, err := l.read("mitos/core/comparator.json")
	if err != nil {
		t.Fatal(err)
	}
	var config struct {
		Theorems    []string `json:"theorem_names"`
		Definitions []string `json:"definition_names"`
	}
	if err := json.Unmarshal([]byte(src), &config); err != nil {
		t.Fatal(err)
	}
	var got, want []string
	for field, names := range map[string][]string{"theorem_names": config.Theorems, "definition_names": config.Definitions} {
		for _, n := range names {
			if strings.Contains(n, ".resolve") { // the other names are about impact
				got = append(got, field+" "+n)
			}
		}
	}
	challenge, _ := l.env("challenge")
	core, _ := l.env("core")
	for _, r := range l.rows["links.tsv"] {
		name, err := parseToken(r[1])
		if err != nil {
			t.Fatal(err)
		}
		want = append(want, r[0]+" "+name.text)
		stub, a := l.decl(r[2])
		solution, b := l.decl(r[3])
		if !strings.HasPrefix(src[name.at-1:], `"`+name.text+`"`) || !a || !b || stub.qualified != name.text || solution.qualified != name.text ||
			!slices.Contains(challenge.members, stub.file) || !slices.Contains(core.members, solution.file) {
			t.Errorf("links.tsv: %q", r)
		}
	}
	same(t, "links.tsv", got, want)
}

// TestLex plants text that a careless reader would take for code, or code for text.
func TestLex(t *testing.T) {
	for _, c := range []struct{ src, want string }{
		{`a -- b`, `cc----`},
		{`/- /- -/ -/a`, `-----------c`},
		{`/-- d -/a`, `ddddddddc`},
		{`"-- \" a"b`, `sssssssssc`},
		{`r#"a" "#b`, `ssssssssc`},
		{`'"' a`, `sssc` + `c`},
		{`'\'' a`, `ssss` + `cc`},
		{`n' "a"`, `cccsss`},
		{`s!"a{f {x}}b"c`, `ssss` + `sccccc` + `sssc`},
		{`"a{b}"c`, `ssssssc`},
	} {
		if got := string(lex(c.src)); got != c.want {
			t.Errorf("%s: %s, not %s", c.src, got, c.want)
		}
	}
	src := "theorem a (n : Nat := 1) : n = n := by simp\n"
	kinds := lex(src)
	if inBody(src, kinds, 9, strings.Index(src, "n = n")) || !inBody(src, kinds, 9, strings.Index(src, "simp")) {
		t.Error("the body of a theorem does not start at its own :=")
	}
}
