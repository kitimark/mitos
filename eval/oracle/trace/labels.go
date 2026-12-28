// Package trace checks the hand labels of the first Go gRPC trace. README.md is the contract.
package trace

import (
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"unicode/utf8"
)

type span struct{ byte, length int }

type field struct {
	path string
	span
	anchored bool
	text     string
}

type observation struct {
	id, reason        string
	layer, repo, path string
	role, kind        string
	fields            map[string]field
}

func (o observation) file() string { return o.repo + "/" + o.path }

func (o observation) text(name string) string { return o.fields[name].text }

type variant struct {
	name                                                string
	sites, environments, layers, remove, skip, withdraw []string
}

type answer struct {
	question, value string
	support         []string
}

type outcome struct {
	outcome, unique string
	reasons, gaps   []string
}

type gap struct {
	id, variant   string
	questions     []string
	kind, subject string
}

type subject struct{ variant, site, environment string }

type labels struct {
	dir          string
	observations []observation
	refused      []observation
	variants     []variant
	gaps         []gap
	answers      map[subject][]answer
	outcomes     map[subject]map[string]outcome
}

var headers = map[string]string{
	"observations.tsv": "# id\tlayer\trepository\tpath\trole\ttype\tfield\tbyte\tlength\ttext",
	"refused.tsv":      "# id\treason\tlayer\trepository\tpath\trole\ttype\tfield\tbyte\tlength\ttext",
	"cases.tsv":        "# case\tsites\tenvironments\tlayers\tremove\tskip\twithdraw",
	"answers.tsv":      "# case\tsite\tenvironment\tquestion\tvalue\tsupport",
	"outcomes.tsv":     "# case\tsite\tenvironment\tquestion\toutcome\tunique\treasons\tgaps",
	"gaps.tsv":         "# id\tcase\tquestions\tkind\tsubject",
	"pins.tsv":         "# repository\turl\tcommit\tpath\tblob\tlicence (SPDX)",
}

func table(dir, name string) ([][]string, error) {
	data, err := os.ReadFile(filepath.Join(dir, name))
	if err != nil {
		return nil, err
	}
	body, ok := strings.CutPrefix(string(data), headers[name]+"\n")
	if !ok || !strings.HasSuffix(string(data), "\n") {
		return nil, fmt.Errorf("%s: wrong header or no final newline", name)
	}
	var rows [][]string
	seen := map[string]bool{}
	for line := range strings.Lines(body) {
		line = strings.TrimSuffix(line, "\n")
		row := strings.Split(line, "\t")
		if len(row) != strings.Count(headers[name], "\t")+1 || slices.Contains(row, "") {
			return nil, fmt.Errorf("%s: malformed row %q", name, line)
		}
		if seen[line] {
			return nil, fmt.Errorf("%s: repeated row %q", name, line)
		}
		seen[line] = true
		rows = append(rows, row)
	}
	return rows, nil
}

func list(s string) []string {
	if s == "-" {
		return nil
	}
	return strings.Split(s, ",")
}

func group(rows [][]string) ([]observation, error) {
	var all []observation
	for _, r := range rows {
		f := field{path: r[4], text: r[10]}
		if r[8] != "-" || r[9] != "-" {
			at, err1 := strconv.Atoi(r[8])
			n, err2 := strconv.Atoi(r[9])
			if err1 != nil || err2 != nil {
				return nil, fmt.Errorf("%s: bad span %s+%s", r[0], r[8], r[9])
			}
			f.span, f.anchored = span{at, n}, true
		}
		i := slices.IndexFunc(all, func(o observation) bool { return o.id == r[0] })
		if i < 0 {
			i = len(all)
			all = append(all, observation{id: r[0], reason: r[1], layer: r[2], repo: r[3], path: r[4],
				role: r[5], kind: r[6], fields: map[string]field{}})
		}
		o := all[i]
		if o.layer != r[2] || o.repo != r[3] || o.role != r[5] || o.kind != r[6] || o.reason != r[1] {
			return nil, fmt.Errorf("%s: its rows disagree", r[0])
		}
		if _, dup := o.fields[r[7]]; dup {
			return nil, fmt.Errorf("%s: field %s twice", r[0], r[7])
		}
		o.fields[r[7]] = f
	}
	return all, nil
}

func load(dir string) (*labels, error) {
	l := &labels{dir: dir, answers: map[subject][]answer{}, outcomes: map[subject]map[string]outcome{}}
	rows, err := table(dir, "observations.tsv")
	if err != nil {
		return nil, err
	}
	for i, r := range rows {
		rows[i] = slices.Insert(r, 1, "-")
	}
	if l.observations, err = group(rows); err != nil {
		return nil, err
	}
	if _, err := os.Stat(filepath.Join(dir, "refused.tsv")); err == nil {
		if rows, err = table(dir, "refused.tsv"); err != nil {
			return nil, err
		}
		if l.refused, err = group(rows); err != nil {
			return nil, err
		}
	}
	if rows, err = table(dir, "cases.tsv"); err != nil {
		return nil, err
	}
	for _, r := range rows {
		environments := strings.Split(r[2], ",")
		l.variants = append(l.variants, variant{r[0], list(r[1]), environments, list(r[3]), list(r[4]), list(r[5]), list(r[6])})
	}
	if rows, err = table(dir, "gaps.tsv"); err != nil {
		return nil, err
	}
	for _, r := range rows {
		l.gaps = append(l.gaps, gap{r[0], r[1], list(r[2]), r[3], r[4]})
	}
	if rows, err = table(dir, "answers.tsv"); err != nil {
		return nil, err
	}
	for _, r := range rows {
		s := subject{r[0], r[1], r[2]}
		l.answers[s] = append(l.answers[s], answer{r[3], r[4], list(r[5])})
	}
	if rows, err = table(dir, "outcomes.tsv"); err != nil {
		return nil, err
	}
	for _, r := range rows {
		s := subject{r[0], r[1], r[2]}
		if l.outcomes[s] == nil {
			l.outcomes[s] = map[string]outcome{}
		}
		if _, dup := l.outcomes[s][r[3]]; dup {
			return nil, fmt.Errorf("outcomes.tsv: %v %s twice", s, r[3])
		}
		l.outcomes[s][r[3]] = outcome{r[4], r[5], list(r[6]), list(r[7])}
	}
	return l, nil
}

func (l *labels) root(layer string) string {
	if layer == "base" {
		return filepath.Join(l.dir, "repos")
	}
	return filepath.Join(l.dir, "layers", layer)
}

func roleOf(path, src string) string {
	switch {
	case strings.HasSuffix(path, "_test.go") || strings.HasPrefix(path, "test/"):
		return "test"
	case strings.HasPrefix(src, "// Code generated ") || strings.Contains(src, "\n// Code generated "):
		return "generated"
	}
	return "production"
}

// Each alternative is one complete set of field names.
var schema = map[string][]string{
	"module":              {"module"},
	"requirement":         {"module version"},
	"import":              {"package", "alias package"},
	"wire":                {"name operation"},
	"rpc":                 {"method package service"},
	"connection":          {"dial function key name", "dial function name target"},
	"client":              {"connection constructor function name"},
	"call":                {"function method receiver"},
	"invoke":              {"function method receiver"},
	"registration":        {"handler register"},
	"handler":             {"method receiver"},
	"workload":            {"environment program workload"},
	"binding":             {"environment key service workload"},
	"unsupported-binding": {"alias environment key workload"},
	"runtime-target":      {"text"},
	"unrelated":           {"text"},
}

// refusal gives the first reason to refuse a claimed observation, or "" for a valid one.
func (l *labels) refusal(o observation) (string, error) {
	names := []string{}
	for name := range o.fields {
		names = append(names, name)
	}
	slices.Sort(names)
	if !slices.Contains(schema[o.kind], strings.Join(names, " ")) {
		return "missing-field", nil
	}
	data, err := os.ReadFile(filepath.Join(l.root(o.layer), o.repo, o.path))
	if err != nil {
		return "", err
	}
	src := string(data)
	for _, name := range names {
		f := o.fields[name]
		switch {
		case f.path != o.path:
			return "mixed-source", nil
		case !f.anchored:
			return "unanchored", nil
		case f.byte < 0 || f.length <= 0 || f.byte > len(src) || f.length > len(src)-f.byte:
			return "out-of-range", nil
		case src[f.byte:f.byte+f.length] != f.text || !utf8.ValidString(f.text):
			return "text-mismatch", nil
		}
	}
	if roleOf(o.path, src) != o.role {
		return "role", nil
	}
	for _, known := range l.observations {
		if known.layer == o.layer && known.file() == o.file() && known.kind == o.kind && sameFields(known.fields, o.fields) {
			return "", nil
		}
	}
	return "no-such-occurrence", nil
}

func sameFields(a, b map[string]field) bool {
	if len(a) != len(b) {
		return false
	}
	for name, f := range a {
		if b[name] != f {
			return false
		}
	}
	return true
}
