package main

import (
	"bytes"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"
	"time"
)

func copyCorpus(t *testing.T, model string) string {
	t.Helper()
	from := filepath.Join("testdata", model)
	dir := filepath.Join(t.TempDir(), model, "Corpus")
	must(t, os.MkdirAll(filepath.Join(dir, "cases"), 0o755))
	must(t, os.WriteFile(filepath.Join(dir, "pins.tsv"), read(t, filepath.Join(from, "pins.tsv")), 0o644))
	entries, err := os.ReadDir(filepath.Join(from, "cases"))
	must(t, err)
	for _, e := range entries {
		name := filepath.Join("cases", e.Name())
		must(t, os.WriteFile(filepath.Join(dir, name), read(t, filepath.Join(from, name)), 0o644))
	}
	return dir
}

func addCase(t *testing.T, dir, name string, src []byte) {
	t.Helper()
	must(t, os.WriteFile(filepath.Join(dir, "cases", name), src, 0o644))
	pins := append(read(t, filepath.Join(dir, "pins.tsv")), []byte(name+"\t"+name+"\t-\t-\t-\n")...)
	must(t, os.WriteFile(filepath.Join(dir, "pins.tsv"), pins, 0o644))
}

func TestFixtureCorpora(t *testing.T) {
	for model := range oracles {
		t.Run(model, func(t *testing.T) {
			dir := copyCorpus(t, model)
			line, _, err := refresh(dir, false)
			if err != nil || !strings.Contains(line, ", written (") {
				t.Fatalf("first run: %q, %v", line, err)
			}
			got := read(t, filepath.Join(dir, "expected.tsv"))
			want := read(t, filepath.Join("testdata", model, "want.tsv"))
			if !bytes.Equal(got, want) {
				t.Fatalf("expected.tsv differs from the golden\ngot:\n%s\nwant:\n%s", got, want)
			}
			path := filepath.Join(dir, "expected.tsv")
			old := time.Date(2000, 1, 2, 3, 4, 5, 0, time.UTC)
			must(t, os.Chtimes(path, old, old))
			line, _, err = refresh(dir, false)
			if err != nil || !strings.Contains(line, ", unchanged (") {
				t.Fatalf("second run: %q, %v", line, err)
			}
			if fi, err := os.Stat(path); err != nil || !fi.ModTime().Equal(old) {
				t.Fatalf("the unchanged run touched expected.tsv: %v, %v", fi.ModTime(), err)
			}
			names := dirNames(t, dir)
			if !slices.Equal(names, []string{"cases", "expected.tsv", "pins.tsv"}) {
				t.Fatalf("the corpus holds %v", names)
			}

			// A hard link outside the corpus sees the new bytes only when the file is
			// rewritten in place, not replaced by a renamed new file.
			outside := filepath.Join(t.TempDir(), "link")
			must(t, os.Link(path, outside))
			must(t, os.WriteFile(path, []byte("# stale\n"), 0o644))
			line, _, err = refresh(dir, false)
			if err != nil || !strings.Contains(line, ", written (") {
				t.Fatalf("stale run: %q, %v", line, err)
			}
			if got := read(t, outside); !bytes.Equal(got, want) {
				t.Fatalf("expected.tsv was not written in place: the link holds %q", got)
			}
			if names := dirNames(t, dir); !slices.Equal(names, []string{"cases", "expected.tsv", "pins.tsv"}) {
				t.Fatalf("the corpus holds %v", names)
			}
		})
	}
}

func TestSummaryNamesTheTools(t *testing.T) {
	for model, want := range map[string]*regexp.Regexp{
		"GoImport":      regexp.MustCompile(`^GoImport: [0-9]+ cases, \d+ rows, written \(go1\.\d+\.\d+\)$`),
		"GoGrpcStub":    regexp.MustCompile(`^GoGrpcStub: [0-9]+ cases, \d+ rows, written \(go1\.\d+\.\d+\)$`),
		"GoGrpcClient":  regexp.MustCompile(`^GoGrpcClient: [0-9]+ cases, \d+ rows, written \(go1\.\d+\.\d+\)$`),
		"GoGrpcServer":  regexp.MustCompile(`^GoGrpcServer: [0-9]+ cases, \d+ rows, written \(go1\.\d+\.\d+\)$`),
		"GoGrpcConn":    regexp.MustCompile(`^GoGrpcConn: [0-9]+ cases, \d+ rows, written \(go1\.\d+\.\d+\)$`),
		"GoEnv":         regexp.MustCompile(`^GoEnv: [0-9]+ cases, \d+ rows, written \(go1\.\d+\.\d+\)$`),
		"GhaUses":       regexp.MustCompile(`^GhaUses: [0-9]+ cases, \d+ rows, written \(lean 4\.\d+\.\d+(-rc\d+)?, L4YAML [0-9a-f]{8}\)$`),
		"DeployBinding": regexp.MustCompile(`^DeployBinding: [0-9]+ cases, \d+ rows, written \(lean 4\.\d+\.\d+(-rc\d+)?, L4YAML [0-9a-f]{8}\)$`),
		"LeanImport":    regexp.MustCompile(`^LeanImport: [0-9]+ cases, \d+ rows, written \(lean 4\.\d+\.\d+(-rc\d+)?\)$`),
	} {
		t.Run(model, func(t *testing.T) {
			line, _, err := refresh(copyCorpus(t, model), false)
			if err != nil || !want.MatchString(line) {
				t.Fatalf("%q, %v", line, err)
			}
		})
	}
}

func TestCheckMode(t *testing.T) {
	dir := copyCorpus(t, "GoImport")
	path := filepath.Join(dir, "expected.tsv")
	want := read(t, filepath.Join("testdata", "GoImport", "want.tsv"))

	out, differs, err := refresh(dir, true)
	if err != nil || !differs || !strings.Contains(out, ", differs (") || !strings.Contains(out, "+plain\tgo.import\tpackage=fmt") {
		t.Fatalf("no expected.tsv: %q, %v, %v", out, differs, err)
	}
	if _, err := os.Stat(path); !os.IsNotExist(err) {
		t.Fatal("--check wrote expected.tsv")
	}

	stale := bytes.Replace(want, []byte("plain\tgo.import\tpackage=fmt\n"), []byte("plain\tgo.import\tpackage=fmts\n"), 1)
	must(t, os.WriteFile(path, stale, 0o644))
	out, differs, err = refresh(dir, true)
	if err != nil || !differs || !strings.Contains(out, "-plain\tgo.import\tpackage=fmts") || !strings.Contains(out, "+plain\tgo.import\tpackage=fmt\n") {
		t.Fatalf("stale expected.tsv: %q, %v, %v", out, differs, err)
	}
	if got := read(t, path); !bytes.Equal(got, stale) {
		t.Fatal("--check changed expected.tsv")
	}

	must(t, os.WriteFile(path, want, 0o644))
	out, differs, err = refresh(dir, true)
	if err != nil || differs || !strings.Contains(out, ", unchanged (") {
		t.Fatalf("matching expected.tsv: %q, %v, %v", out, differs, err)
	}
	if names := dirNames(t, dir); !slices.Equal(names, []string{"cases", "expected.tsv", "pins.tsv"}) {
		t.Fatalf("the corpus holds %v", names)
	}
}

var refusals = []struct{ model, file, needle string }{
	{"GoImport", "syntax", "go/parser refuses it"},
	{"GoImport", "tab-key", "a package with a control character"},
	{"GoImport", "not-utf8-key", "a package that is not UTF-8"},
	{"GoImport", "empty-key", "an empty package"},
	{"GoImport", "del-key", "a package with a control character"},
	{"GoEnv", "syntax", "go/parser refuses it"},
	{"GoGrpcStub", "syntax", "go/parser refuses it"},
	{"GoGrpcClient", "syntax", "go/parser refuses it"},
	{"GoGrpcServer", "syntax", "go/parser refuses it"},
	{"GoGrpcConn", "syntax", "go/parser refuses it"},
	{"GhaUses", "two-docs", "expected a single document, found 2"},
	{"GhaUses", "jobs-list", "jobs is not a mapping"},
	{"GhaUses", "no-jobs", "the workflow has no jobs"},
	{"GhaUses", "uses-mapping", "the uses of a step of jobs.a is not a scalar"},
	{"GhaUses", "surrogate", "unicode escape out of range"},
	{"GhaUses", "newline-key", "a value with a control character"},
	{"GhaUses", "bad-yaml", "L4YAML refuses it"},
	{"GhaUses", "empty-uses", "an empty value"},
	{"GhaUses", "not-utf8", "the file is not UTF-8"},
	{"GhaUses", "repeated-key", "the key 'uses' is repeated"},
	{"GhaUses", "repeated-jobs", "the key 'jobs' is repeated"},
	{"GhaUses", "repeated-job", "the key 'a' is repeated"},
	{"GhaUses", "repeated-steps", "the key 'steps' is repeated"},
	{"GhaUses", "nested-repeat", "the key 'k' is repeated"},
	{"GhaUses", "complex-key", "a key is not a scalar"},
	{"GhaUses", "own-alias", "the alias 'j' is not resolved"},
	{"GhaUses", "no-document", "expected a single document, found 0"},
	{"LeanImport", "not-utf8", "the file is not UTF-8"},
	{"LeanImport", "quotation", "an import of another form"},
	{"LeanImport", "tab", "a at with a control character"},
	{"LeanImport", "newline-name", "a name with a control character"},
	{"DeployBinding", "not-utf8", "the file is not UTF-8"},
	{"DeployBinding", "colon-value", "L4YAML refuses it"},
	{"DeployBinding", "percent-value", "L4YAML refuses it"},
	{"DeployBinding", "at-value", "L4YAML refuses it"},
	{"DeployBinding", "dash-value", "L4YAML refuses it"},
	{"DeployBinding", "nested-under-value", "L4YAML refuses it"},
	{"DeployBinding", "between-indents", "L4YAML refuses it"},
}

// One corpus holds every refused case of a model, because each GhaUses, DeployBinding or LeanImport refresh starts Lean.
func TestRefusedCaseWritesNothing(t *testing.T) {
	for model := range oracles {
		t.Run(model, func(t *testing.T) {
			t.Parallel()
			dir := copyCorpus(t, model)
			needles := map[string]string{}
			for _, r := range refusals {
				if r.model == model {
					addCase(t, dir, "refused-"+r.file, read(t, filepath.Join("testdata", "refuse", model, r.file)))
					needles[model+"/refused-"+r.file+": "] = r.needle
				}
			}
			sentinel := []byte("left as it was\n")
			must(t, os.WriteFile(filepath.Join(dir, "expected.tsv"), sentinel, 0o644))
			_, _, err := refresh(dir, false)
			if err == nil {
				t.Fatal("refresh accepted the cases")
			}
			lines := strings.Split(err.Error(), "\n")
			if last := lines[len(lines)-1]; last != model+": expected.tsv not written" {
				t.Errorf("the last line is %q", last)
			}
			for name, needle := range needles {
				if !slices.ContainsFunc(lines, func(l string) bool {
					return strings.HasPrefix(l, name) && strings.Contains(l, needle)
				}) {
					t.Errorf("no line %q with %q in\n%s", name, needle, err)
				}
			}
			if got := read(t, filepath.Join(dir, "expected.tsv")); !bytes.Equal(got, sentinel) {
				t.Fatalf("expected.tsv changed to %q", got)
			}
		})
	}
}

func TestCorpusShape(t *testing.T) {
	refused := []struct {
		name, needle string
		edit         func(t *testing.T, dir string)
	}{
		{"stray case file", "cases/ holds", func(t *testing.T, dir string) {
			must(t, os.WriteFile(filepath.Join(dir, "cases", "stray"), []byte("package p\n"), 0o644))
		}},
		{"pin with no file", "cases/ holds", func(t *testing.T, dir string) {
			must(t, os.Remove(filepath.Join(dir, "cases", "plain")))
		}},
		{"case pinned twice", "case plain is listed twice", func(t *testing.T, dir string) {
			addCase(t, dir, "plain", []byte("package p\n"))
		}},
		{"bad case name", `"../up" is not a case name`, func(t *testing.T, dir string) {
			pins := append(read(t, filepath.Join(dir, "pins.tsv")), []byte("../up\tx.go\t-\t-\t-\n")...)
			must(t, os.WriteFile(filepath.Join(dir, "pins.tsv"), pins, 0o644))
		}},
		{"no case", "pins.tsv lists no case", func(t *testing.T, dir string) {
			must(t, os.WriteFile(filepath.Join(dir, "pins.tsv"), []byte("# header only\n"), 0o644))
		}},
	}
	for _, r := range refused {
		t.Run(r.name, func(t *testing.T) {
			dir := copyCorpus(t, "GoImport")
			r.edit(t, dir)
			if _, _, err := refresh(dir, false); err == nil || !strings.Contains(err.Error(), r.needle) {
				t.Fatalf("want %q, got %v", r.needle, err)
			}
			if _, err := os.Stat(filepath.Join(dir, "expected.tsv")); !os.IsNotExist(err) {
				t.Fatalf("expected.tsv was written")
			}
		})
	}
	for _, r := range []struct {
		name, needle string
		edit         func(t *testing.T, dir string)
	}{
		{"linked case file", "cases/plain is not a regular file", func(t *testing.T, dir string) {
			outside := filepath.Join(t.TempDir(), "plain")
			must(t, os.Rename(filepath.Join(dir, "cases", "plain"), outside))
			must(t, os.Symlink(outside, filepath.Join(dir, "cases", "plain")))
		}},
		{"case directory", "cases/plain is not a regular file", func(t *testing.T, dir string) {
			must(t, os.Remove(filepath.Join(dir, "cases", "plain")))
			must(t, os.Mkdir(filepath.Join(dir, "cases", "plain"), 0o755))
		}},
		{"linked cases", "cases is not a directory", func(t *testing.T, dir string) {
			outside := filepath.Join(t.TempDir(), "cases")
			must(t, os.Rename(filepath.Join(dir, "cases"), outside))
			must(t, os.Symlink(outside, filepath.Join(dir, "cases")))
		}},
		{"linked pins.tsv", "pins.tsv is not a regular file", func(t *testing.T, dir string) {
			outside := filepath.Join(t.TempDir(), "pins.tsv")
			must(t, os.Rename(filepath.Join(dir, "pins.tsv"), outside))
			must(t, os.Symlink(outside, filepath.Join(dir, "pins.tsv")))
		}},
		{"expected.tsv directory", "expected.tsv is not a regular file", func(t *testing.T, dir string) {
			must(t, os.Mkdir(filepath.Join(dir, "expected.tsv"), 0o755))
		}},
	} {
		t.Run(r.name, func(t *testing.T) {
			dir := copyCorpus(t, "GoImport")
			r.edit(t, dir)
			for _, check := range []bool{false, true} {
				if _, _, err := refresh(dir, check); err == nil || !strings.Contains(err.Error(), r.needle) {
					t.Fatalf("check %v: want %q, got %v", check, r.needle, err)
				}
			}
			if fi, err := os.Lstat(filepath.Join(dir, "expected.tsv")); err == nil && fi.Mode().IsRegular() {
				t.Fatalf("expected.tsv was written")
			}
		})
	}
	t.Run("linked expected.tsv", func(t *testing.T) {
		dir := copyCorpus(t, "GoImport")
		outside := filepath.Join(t.TempDir(), "expected.tsv")
		sentinel := []byte("left as it was\n")
		must(t, os.WriteFile(outside, sentinel, 0o644))
		must(t, os.Symlink(outside, filepath.Join(dir, "expected.tsv")))
		for _, check := range []bool{false, true} {
			if _, differs, err := refresh(dir, check); err == nil || differs || !strings.Contains(err.Error(), "GoImport: expected.tsv is not a regular file") {
				t.Fatalf("check %v: %v, %v", check, differs, err)
			}
		}
		if got := read(t, outside); !bytes.Equal(got, sentinel) {
			t.Fatalf("the file outside the corpus changed to %q", got)
		}
	})
	t.Run("linked corpus", func(t *testing.T) {
		dir := copyCorpus(t, "GoImport")
		link := filepath.Join(t.TempDir(), "GoImport", "Corpus")
		must(t, os.MkdirAll(filepath.Dir(link), 0o755))
		must(t, os.Symlink(dir, link))
		if _, _, err := refresh(link, false); err == nil || !strings.Contains(err.Error(), "the corpus directory is not a directory") {
			t.Fatalf("got %v", err)
		}
		if _, err := os.Lstat(filepath.Join(dir, "expected.tsv")); !os.IsNotExist(err) {
			t.Fatalf("expected.tsv was written through the link")
		}
	})
	t.Run("dotfile in cases", func(t *testing.T) {
		dir := copyCorpus(t, "GoImport")
		must(t, os.WriteFile(filepath.Join(dir, "cases", ".gitattributes"), []byte("* -text\n"), 0o644))
		must(t, os.WriteFile(filepath.Join(dir, "expected.tsv"), read(t, "testdata/GoImport/want.tsv"), 0o644))
		if line, _, err := refresh(dir, false); err != nil || !strings.Contains(line, ", unchanged (") {
			t.Fatalf("%q, %v", line, err)
		}
	})
	t.Run("refused corpus in check mode", func(t *testing.T) {
		dir := copyCorpus(t, "GoImport")
		addCase(t, dir, "refused", read(t, "testdata/refuse/GoImport/syntax"))
		if _, differs, err := refresh(dir, true); err == nil || differs || !strings.Contains(err.Error(), "expected.tsv not written") {
			t.Fatalf("%v, %v", differs, err)
		}
	})
	t.Run("not a corpus directory", func(t *testing.T) {
		if _, _, err := refresh(filepath.Join(t.TempDir(), "GoImport", "cases"), false); err == nil ||
			!strings.Contains(err.Error(), "a corpus directory is .../Models/<M>/Corpus") {
			t.Fatalf("got %v", err)
		}
	})
	t.Run("model with no oracle", func(t *testing.T) {
		if _, _, err := refresh(filepath.Join(t.TempDir(), "Nope", "Corpus"), false); err == nil ||
			!strings.Contains(err.Error(), "no oracle for model Nope") {
			t.Fatalf("got %v", err)
		}
	})
	for model, line := range map[string]string{
		"ToyRequire": "ToyRequire: not refreshed, its expected.tsv is written by hand",
		"GoMod":      "GoMod: not refreshed, eval/diff --refresh writes it",
		"ProtoRpc":   "ProtoRpc: not refreshed, eval/oracle/protorpc writes it, with a parser that this module does not require",
	} {
		t.Run("not refreshed "+model, func(t *testing.T) {
			got, differs, err := refresh(filepath.Join(t.TempDir(), model, "Corpus"), true)
			if err != nil || differs || got != line {
				t.Fatalf("%q, %v, %v", got, differs, err)
			}
		})
	}
}

func TestParseArgs(t *testing.T) {
	for _, c := range []struct {
		args  []string
		check bool
		dirs  []string
		ok    bool
	}{
		{nil, false, nil, false},
		{[]string{"--check"}, false, nil, false},
		{[]string{"a"}, false, []string{"a"}, true},
		{[]string{"a", "b"}, false, []string{"a", "b"}, true},
		{[]string{"--check", "a", "b"}, true, []string{"a", "b"}, true},
		{[]string{"-x"}, false, nil, false},
		{[]string{"a", "--check"}, false, nil, false},
		{[]string{"a", "b", "-"}, false, nil, false},
		{[]string{"--check", "a", "--check"}, false, nil, false},
		{[]string{"--check", "--check", "a"}, false, nil, false},
	} {
		check, dirs, ok := parseArgs(c.args)
		if check != c.check || !slices.Equal(dirs, c.dirs) || ok != c.ok {
			t.Errorf("parseArgs(%q) = %v, %q, %v; want %v, %q, %v", c.args, check, dirs, ok, c.check, c.dirs, c.ok)
		}
	}
}

func dirNames(t *testing.T, dir string) []string {
	t.Helper()
	entries, err := os.ReadDir(dir)
	must(t, err)
	var names []string
	for _, e := range entries {
		names = append(names, e.Name())
	}
	return names
}

func read(t *testing.T, path string) []byte {
	t.Helper()
	b, err := os.ReadFile(path)
	must(t, err)
	return b
}

func must(t *testing.T, err error) {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
}
