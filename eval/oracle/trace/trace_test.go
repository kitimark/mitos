package trace

import (
	"crypto/sha1"
	"fmt"
	"io/fs"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

var fixtures = []string{"status", "kubernetes"}

// needPins fails, and does not skip, so that a run without the fetched files is never a pass.
func needPins(t *testing.T) {
	t.Helper()
	rows, err := table("testdata/kubernetes", "pins.tsv")
	if err != nil {
		t.Fatal(err)
	}
	for _, r := range rows {
		if _, err := os.Stat(filepath.Join("testdata/kubernetes/repos", r[0], r[3])); err != nil {
			t.Fatalf("%v: run eval/oracle/trace/fetch-pins.sh first, which needs the network", err)
		}
	}
}

func each(t *testing.T, check func(*testing.T, *labels)) {
	for _, name := range fixtures {
		t.Run(name, func(t *testing.T) {
			if name == "kubernetes" {
				needPins(t)
			}
			l, err := load(filepath.Join("testdata", name))
			if err != nil {
				t.Fatal(err)
			}
			check(t, l)
		})
	}
}

func TestEveryObservationIsAnchored(t *testing.T) {
	each(t, func(t *testing.T, l *labels) {
		for _, o := range l.observations {
			if reason, err := l.refusal(o); err != nil || reason != "" {
				t.Errorf("%s: refused as %q, %v", o.id, reason, err)
			}
		}
	})
}

func TestInvalidEvidenceIsRefused(t *testing.T) {
	l, err := load("testdata/status")
	if err != nil {
		t.Fatal(err)
	}
	seen := map[string]bool{}
	for _, o := range l.refused {
		reason, err := l.refusal(o)
		if err != nil || reason != o.reason {
			t.Errorf("%s: refused as %q, want %q, %v", o.id, reason, o.reason, err)
		}
		seen[reason] = true
	}
	for _, reason := range []string{"missing-field", "mixed-source", "unanchored", "out-of-range", "text-mismatch", "role", "no-such-occurrence"} {
		if !seen[reason] {
			t.Errorf("no refused claim shows %q", reason)
		}
	}
}

func canonical(kind string, fields map[string]span) string {
	var parts []string
	for _, name := range slices.Sorted(maps.Keys(fields)) {
		parts = append(parts, fmt.Sprintf("%s@%d+%d", name, fields[name].byte, fields[name].length))
	}
	return kind + " " + strings.Join(parts, " ")
}

func TestNoOccurrenceIsUnlabelled(t *testing.T) {
	each(t, func(t *testing.T, l *labels) {
		methods, layers := map[string]bool{}, map[string]bool{"base": true}
		for _, o := range l.observations {
			if o.kind == "wire" {
				operation := o.text("operation")
				methods[operation[strings.LastIndex(operation, "/")+1:]] = true
			}
			layers[o.layer] = true
		}
		for layer := range layers {
			root := l.root(layer)
			err := filepath.WalkDir(root, func(file string, d fs.DirEntry, err error) error {
				if err != nil || d.IsDir() {
					return err
				}
				data, err := os.ReadFile(file)
				if err != nil {
					return err
				}
				src, rel := string(data), filepath.ToSlash(strings.TrimPrefix(file, root+string(filepath.Separator)))
				var want []string
				var kinds []string
				switch _, path, _ := strings.Cut(rel, "/"); {
				case filepath.Ext(file) == ".go" && roleOf(path, src) != "generated":
					occurrences, err := extractGo(src, methods)
					if err != nil {
						return err
					}
					for _, f := range occurrences {
						want = append(want, canonical(f.kind, f.fields))
					}
					kinds = []string{"import", "connection", "client", "call", "invoke", "registration", "handler", "unrelated"}
				case filepath.Ext(file) == ".yaml":
					f := extractYAML(src)
					want = append(want, canonical(f.kind, f.fields))
					kinds = []string{"workload", "binding", "unsupported-binding"}
				default:
					return nil
				}
				var got []string
				for _, o := range l.observations {
					if o.layer != layer || o.file() != rel || !slices.Contains(kinds, o.kind) {
						continue
					}
					spans := map[string]span{}
					for name, f := range o.fields {
						if o.kind != "unsupported-binding" {
							spans[name] = f.span
						}
					}
					got = append(got, canonical(o.kind, spans))
				}
				slices.Sort(want)
				slices.Sort(got)
				if !slices.Equal(got, want) {
					t.Errorf("%s in %s:\nlabelled %q\nread     %q", rel, layer, got, want)
				}
				return nil
			})
			if err != nil {
				t.Fatal(err)
			}
		}
	})
}

func scopeOf(question, environment string) string {
	if question == "destination" || question == "source" {
		return environment
	}
	return "-"
}

func rowsOf(as []answer) []string {
	var out []string
	for _, a := range as {
		support := slices.Clone(a.support)
		slices.Sort(support)
		out = append(out, a.question+" = "+a.value+" by "+strings.Join(support, ","))
	}
	slices.Sort(out)
	return out
}

func TestAnswersFollowFromTheEvidence(t *testing.T) {
	each(t, func(t *testing.T, l *labels) {
		usedAnswers, usedOutcomes := map[subject]bool{}, map[subject]bool{}
		for _, v := range l.variants {
			for _, site := range v.sites {
				for _, environment := range v.environments {
					got, reasons := l.derive(v, site, environment)
					for _, q := range questions {
						s := subject{v.name, site, scopeOf(q, environment)}
						usedAnswers[s], usedOutcomes[s] = true, true
						var want []answer
						for _, a := range l.answers[s] {
							if a.question == q {
								want = append(want, a)
							}
						}
						if g, w := rowsOf(got[q]), rowsOf(want); !slices.Equal(g, w) {
							t.Errorf("%v %s:\nderived  %q\nlabelled %q", s, q, g, w)
						}
						wanted, ok := l.outcomes[s][q]
						if derived := judge(q, got[q], reasons[q], l.gapsOf(v, q)); !ok || fmt.Sprint(derived) != fmt.Sprint(wanted) {
							t.Errorf("%v %s: derived %v, labelled %v", s, q, derived, wanted)
						}
					}
				}
			}
		}
		for s, as := range l.answers {
			for _, a := range as {
				if !usedAnswers[s] || !slices.Contains(questions, a.question) {
					t.Errorf("%v %s: an answer row that no case asks for", s, a.question)
				}
			}
		}
		for s, qs := range l.outcomes {
			for q := range qs {
				if !usedOutcomes[s] || !slices.Contains(questions, q) {
					t.Errorf("%v %s: an outcome row that no case asks for", s, q)
				}
			}
		}
	})
}

// The names in cases.tsv and gaps.tsv must exist, or a typo would make a case the same as base.
func TestCasesNameRealInputs(t *testing.T) {
	each(t, func(t *testing.T, l *labels) {
		seen := map[string]bool{}
		for _, v := range l.variants {
			if seen[v.name] {
				t.Errorf("case %s twice", v.name)
			}
			seen[v.name] = true
			visible := variant{layers: v.layers}
			has := func(match func(observation) bool) bool { return slices.ContainsFunc(l.view(visible), match) }
			for _, layer := range v.layers {
				if !has(func(o observation) bool { return o.layer == layer }) {
					t.Errorf("%s: unknown layer %s", v.name, layer)
				}
			}
			for _, file := range slices.Concat(v.remove, v.skip) {
				if !has(func(o observation) bool { return o.file() == file }) {
					t.Errorf("%s: unknown file %s", v.name, file)
				}
			}
			for _, id := range slices.Concat(v.withdraw, v.sites) {
				if !has(func(o observation) bool { return o.id == id }) {
					t.Errorf("%s: unknown observation %s", v.name, id)
				}
			}
			// A skipped or unreadable file is a gap, and an answer about source is no better covered
			// than the answers it joins.
			gapOn := func(kind, file string) bool {
				return slices.ContainsFunc(l.gaps, func(g gap) bool { return g.variant == v.name && g.kind == kind && g.subject == file })
			}
			for _, file := range v.skip {
				if !gapOn("skipped", file) {
					t.Errorf("%s: %s is skipped with no gap", v.name, file)
				}
			}
			for _, o := range l.view(v) {
				if o.kind == "unsupported-binding" && !gapOn("unsupported", o.file()) {
					t.Errorf("%s: %s is unsupported with no gap", v.name, o.file())
				}
			}
			for _, q := range questions[:4] {
				for _, id := range l.gapsOf(v, q) {
					if !slices.Contains(l.gapsOf(v, "source"), id) {
						t.Errorf("%s: gap %s on %s does not reach source", v.name, id, q)
					}
				}
			}
		}
		for _, g := range l.gaps {
			if !seen[g.variant] {
				t.Errorf("gap %s: unknown case %s", g.id, g.variant)
			}
		}
	})
}

func TestKubernetesFilesAreThePinnedBlobs(t *testing.T) {
	needPins(t)
	rows, err := table("testdata/kubernetes", "pins.tsv")
	if err != nil {
		t.Fatal(err)
	}
	pinned := map[string]bool{}
	for _, r := range rows {
		file := filepath.Join("testdata/kubernetes/repos", r[0], r[3])
		data, err := os.ReadFile(file)
		if err != nil {
			t.Fatal(err)
		}
		if got := fmt.Sprintf("%x", sha1.Sum(fmt.Appendf(nil, "blob %d\x00%s", len(data), data))); got != r[4] {
			t.Errorf("%s: blob %s, pinned %s", file, got, r[4])
		}
		pinned[file] = true
	}
	err = filepath.WalkDir("testdata/kubernetes/repos", func(file string, d fs.DirEntry, err error) error {
		if err == nil && !d.IsDir() && !pinned[file] {
			t.Errorf("%s: not in pins.tsv", file)
		}
		return err
	})
	if err != nil {
		t.Fatal(err)
	}
}
