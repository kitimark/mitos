package main

import (
	"bytes"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"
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
			line, _, err = refresh(dir, false)
			if err != nil || !strings.Contains(line, ", unchanged (") {
				t.Fatalf("second run: %q, %v", line, err)
			}
			names := dirNames(t, dir)
			if !slices.Equal(names, []string{"cases", "expected.tsv", "pins.tsv"}) {
				t.Fatalf("the corpus holds %v", names)
			}
		})
	}
}

func TestSummaryNamesTheTools(t *testing.T) {
	for model, want := range map[string]*regexp.Regexp{
		"GoImport": regexp.MustCompile(`^GoImport: [0-9]+ cases, \d+ rows, written \(go1\.\d+\.\d+\)$`),
		"GoEnv":    regexp.MustCompile(`^GoEnv: [0-9]+ cases, \d+ rows, written \(go1\.\d+\.\d+\)$`),
		"GhaUses":  regexp.MustCompile(`^GhaUses: [0-9]+ cases, \d+ rows, written \(python 3\.\d+\.\d+, PyYAML 6\.0\.1\)$`),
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
	if err != nil || !differs || !strings.Contains(out, ", differs (") || !strings.Contains(out, "+plain\trequires\tgo-module\tfmt") {
		t.Fatalf("no expected.tsv: %q, %v, %v", out, differs, err)
	}
	if _, err := os.Stat(path); !os.IsNotExist(err) {
		t.Fatal("--check wrote expected.tsv")
	}

	stale := bytes.Replace(want, []byte("plain\trequires\tgo-module\tfmt\n"), []byte("plain\trequires\tgo-module\tfmts\n"), 1)
	must(t, os.WriteFile(path, stale, 0o644))
	out, differs, err = refresh(dir, true)
	if err != nil || !differs || !strings.Contains(out, "-plain\trequires\tgo-module\tfmts") || !strings.Contains(out, "+plain\trequires\tgo-module\tfmt\n") {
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
	{"GoImport", "tab-key", "a key with a control character"},
	{"GoImport", "not-utf8-key", "a key that is not UTF-8"},
	{"GoImport", "empty-key", "an empty key"},
	{"GoEnv", "syntax", "go/parser refuses it"},
	{"GhaUses", "two-docs", "expected a single document"},
	{"GhaUses", "jobs-list", "jobs is not a mapping"},
	{"GhaUses", "no-jobs", "the workflow has no jobs"},
	{"GhaUses", "uses-mapping", "jobs.a.steps[0].uses is not a scalar"},
	{"GhaUses", "surrogate", "UnicodeEncodeError"},
	{"GhaUses", "newline-key", "a key with a control character"},
	{"GhaUses", "bad-yaml", "ghauses.py refuses it"},
	{"GhaUses", "empty-uses", "an empty key"},
	{"GhaUses", "not-utf8", "UnicodeDecodeError"},
	{"GhaUses", "repeated-key", "the key 'uses' is repeated"},
}

func TestRefusedCaseWritesNothing(t *testing.T) {
	for _, r := range refusals {
		t.Run(r.model+"/"+r.file, func(t *testing.T) {
			dir := copyCorpus(t, r.model)
			addCase(t, dir, "refused", read(t, filepath.Join("testdata", "refuse", r.model, r.file)))
			sentinel := []byte("left as it was\n")
			must(t, os.WriteFile(filepath.Join(dir, "expected.tsv"), sentinel, 0o644))
			_, _, err := refresh(dir, false)
			if err == nil {
				t.Fatal("refresh accepted the case")
			}
			for _, needle := range []string{r.model + "/refused: ", r.needle, r.model + ": expected.tsv not written"} {
				if !strings.Contains(err.Error(), needle) {
					t.Fatalf("no %q in %q", needle, err)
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
	} {
		t.Run("not refreshed "+model, func(t *testing.T) {
			got, differs, err := refresh(filepath.Join(t.TempDir(), model, "Corpus"), true)
			if err != nil || differs || got != line {
				t.Fatalf("%q, %v, %v", got, differs, err)
			}
		})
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
