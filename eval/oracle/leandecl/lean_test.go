package leandecl

import (
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"sync"
	"testing"
	"unicode/utf16"
	"unicode/utf8"
)

// TestLean builds the environments of the cases fixture and compares the labels with what Lean records:
// the positions in each .ilean, the constants in each type and value, and the calls in the C output.
// test.sh sets LEAN_COMPARE when lean is on PATH, because the rest of the check needs no Lean.
func TestLean(t *testing.T) {
	if os.Getenv("LEAN_COMPARE") == "" {
		t.Skip("LEAN_COMPARE is not set")
	}
	l, err := load("testdata/cases")
	if err != nil {
		t.Fatal(err)
	}
	facts, err := filepath.Abs("facts.lean")
	if err != nil {
		t.Fatal(err)
	}
	for _, e := range l.envs {
		t.Run(e.name, func(t *testing.T) {
			t.Parallel()
			out := t.TempDir()
			if e.name == "demo" { // these files build, but no environment lists them
				e.members = append(slices.Clone(e.members), "demo/Demo/Lonely.lean", "demo/tests/Attack.lean")
			}
			l.build(t, e, out)
			if t.Failed() {
				return
			}
			for _, m := range e.members {
				if !e.fails[m] {
					l.comparePositions(t, e, m, out)
				}
			}
			l.compareConstants(t, e, facts, out)
			l.compareCalls(t, e, out)
		})
	}
}

func artifact(out, module, suffix string) string {
	return filepath.Join(out, strings.ReplaceAll(module, ".", "/")+suffix)
}

// build compiles each member once the members it imports are done.
func (l *labels) build(t *testing.T, e environment, out string) {
	done := map[string]chan struct{}{}
	for _, m := range e.members {
		done[m] = make(chan struct{})
	}
	slots := make(chan struct{}, 4)
	var wait sync.WaitGroup
	for _, m := range e.members {
		wait.Add(1)
		go func() {
			defer wait.Done()
			defer close(done[m])
			imports, err := l.closure(e, m)
			if err != nil {
				t.Error(err)
				return
			}
			for _, i := range imports {
				<-done[i]
			}
			slots <- struct{}{}
			defer func() { <-slots }()
			f, _ := l.file(m)
			base := artifact(out, f.module, "")
			if err := os.MkdirAll(filepath.Dir(base), 0o755); err != nil {
				t.Error(err)
				return
			}
			repo, path, _ := strings.Cut(m, "/")
			cmd := exec.Command("lean", "-R", ".", "-o", base+".olean", "-i", base+".ilean", "-c", base+".c", path)
			cmd.Dir = filepath.Join(l.dir, "repos", repo)
			cmd.Env = append(os.Environ(), "LEAN_PATH="+out)
			if log, err := cmd.CombinedOutput(); (err != nil) != e.fails[m] {
				t.Errorf("%s: %v, labelled fails=%v\n%s", m, err, e.fails[m], log)
			}
		}()
	}
	wait.Wait()
}

// watched maps each qualified name with uses to the declaration that has it in the environment.
func (l *labels) watched(e environment) map[string]declaration {
	out := map[string]declaration{}
	for _, u := range l.uses {
		if d, ok := l.decl(u.constant); ok && u.class != "module" && l.visible(e, d) {
			out[d.qualified] = d
		}
	}
	return out
}

// offset turns Lean's zero-based line and UTF-16 column into a byte.
func offset(src string, line, column int) int {
	at := 0
	for range line {
		at += strings.IndexByte(src[at:], '\n') + 1
	}
	for column > 0 {
		r, size := utf8.DecodeRuneInString(src[at:])
		at, column = at+size, column-utf16.RuneLen(r)
	}
	return at
}

func (l *labels) comparePositions(t *testing.T, e environment, member, out string) {
	src, err := l.read(member)
	if err != nil {
		t.Error(err)
		return
	}
	f, _ := l.file(member)
	data, err := os.ReadFile(artifact(out, f.module, ".ilean"))
	if err != nil {
		t.Error(err)
		return
	}
	var ilean struct{ References []json.RawMessage }
	if err := json.Unmarshal(data, &ilean); err != nil {
		t.Error(err)
		return
	}
	watched := l.watched(e)
	var got, want []string
	add := func(kind, constant string, span []any) {
		at := offset(src, int(span[0].(float64)), int(span[1].(float64)))
		if src[at] == '@' { // Lean records @name both with and without its @
			return
		}
		row := fmt.Sprintf("%s %s %d-%d", kind, constant, at, offset(src, int(span[2].(float64)), int(span[3].(float64))))
		if !slices.Contains(got, row) {
			got = append(got, row)
		}
	}
	for i := 0; i+1 < len(ilean.References); i += 2 {
		var key []any
		var value struct {
			Definition []any
			Usages     [][]any
		}
		if json.Unmarshal(ilean.References[i], &key) != nil || json.Unmarshal(ilean.References[i+1], &value) != nil {
			t.Errorf("%s: another .ilean format", member)
			return
		}
		if len(key) != 3 {
			continue
		}
		name, _ := key[2].(string)
		d, ok := watched[name]
		if !ok {
			continue
		}
		if value.Definition != nil {
			add("binder", d.id, value.Definition)
		}
		for _, u := range value.Usages {
			add("use", d.id, u)
		}
	}
	for _, u := range l.uses {
		if u.file != member {
			continue
		}
		kind := map[string]string{"binder": "binder", "reference": "use", "quoted": "use"}[u.class]
		if kind == "" || u.class == "quoted" && !strings.HasSuffix(src[:u.name.at], "``") { // Lean does not look up `name
			continue
		}
		want = append(want, fmt.Sprintf("%s %s %d-%d", kind, u.constant, u.name.at, u.name.at+len(u.name.text)))
	}
	same(t, member+" .ilean", got, want)
}

// compareConstants finds a row for each constant that holds a watched one, and a constant for each row.
func (l *labels) compareConstants(t *testing.T, e environment, facts, out string) {
	watched := l.watched(e)
	var modules, names []string
	for _, m := range e.members {
		if f, _ := l.file(m); !e.fails[m] {
			modules = append(modules, f.module)
		}
	}
	for name := range watched {
		names = append(names, name)
	}
	cmd := exec.Command("lean", "--run", facts, strings.Join(modules, ","), strings.Join(names, ","))
	cmd.Env = append(os.Environ(), "LEAN_PATH="+out)
	data, err := cmd.Output()
	if err != nil {
		t.Error(err)
		return
	}
	got := map[string]bool{}
	for line := range strings.Lines(string(data)) {
		r := strings.Split(strings.TrimSpace(line), "\t")
		holder, part, constant := r[1], r[2], watched[r[3]].id
		own := false
		for _, d := range l.decls {
			if d.qualified == holder && l.visible(e, d) {
				got[strings.Join([]string{d.id, part, constant}, " ")], own = true, true
			}
		}
		if own {
			continue
		}
		covered := slices.ContainsFunc(l.rows["helpers.tsv"], func(h []string) bool {
			f, _ := l.file(h[1] + "/" + h[2])
			return h[0] == e.name && f.module == r[0] && h[3] == holder && h[4] == constant && h[5] == part
		})
		for _, h := range l.rows["dependencies.tsv"] {
			d, _ := l.decl(h[0])
			if h[3] == "helper" && h[2] == constant && strings.HasPrefix(holder, d.qualified+".") {
				covered, got[h[0]+" helper "+h[1]+" "+constant] = true, true
			}
		}
		if !covered {
			t.Errorf("%s: no label for %q", e.name, r)
		}
	}
	var want, seen []string
	for _, r := range l.rows["dependencies.tsv"] {
		d, _ := l.decl(r[0])
		c, _ := l.decl(r[2])
		if !slices.Contains(e.members, d.file) || !l.visible(e, d) || !l.visible(e, c) || r[3] == "unkept" || r[3] == "shared" {
			continue
		}
		if r[3] == "helper" {
			want = append(want, r[0]+" helper "+r[1]+" "+r[2])
		} else {
			want = append(want, r[0]+" "+r[1]+" "+r[2])
		}
	}
	for row := range got {
		seen = append(seen, row)
	}
	same(t, e.name+" constants", seen, want)
}

// compareCalls reads which of the two functions the C body of a definition calls.
func (l *labels) compareCalls(t *testing.T, e environment, out string) {
	for _, r := range l.rows["compiled.tsv"] {
		if r[0] != e.name {
			continue
		}
		d, _ := l.decl(r[1])
		f, _ := l.file(d.file)
		data, err := os.ReadFile(artifact(out, f.module, ".c"))
		if err != nil {
			t.Error(err)
			continue
		}
		symbol := func(id string) string {
			d, _ := l.decl(id)
			return "l_" + strings.ReplaceAll(strings.ReplaceAll(d.qualified, "_", "__"), ".", "_")
		}
		body := regexp.MustCompile(`(?ms)^(?:LEAN_EXPORT|static) [^\n]*\b(?:_init_)?` + symbol(r[1]) + `(?:___closed__\d+)?\([^\n]*\{$.*?^\}`)
		text := strings.Join(body.FindAllString(string(data), -1), "\n")
		calls := func(id string) bool { return strings.Contains(text, symbol(id)+"(") }
		if !calls(r[3]) || r[2] != r[3] && calls(r[2]) {
			t.Errorf("%s in %s: the C output does not call %s\n%s", r[1], r[0], r[3], text)
		}
	}
}
