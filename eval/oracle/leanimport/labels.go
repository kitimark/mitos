// Package leanimport checks the hand labels of Lean imports and their Lake providers. README.md is
// the contract.
package leanimport

import (
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
)

var headers = map[string]string{
	"files.tsv":    "# repository\tpath\trole\tstate\tmodule\tprelude\timplicit\tend",
	"imports.tsv":  "# id\trepository\tpath\tpublic\tmeta\timport\tall\tname\tmodule",
	"targets.tsv":  "# id\trepository\tconfig\tkind\tname\tsrcDir\troots\tglobs",
	"contexts.tsv": "# context\trepository\tdir\tinventory\tasks",
	"packages.tsv": "# context\tpackage\trepository\tdir\tconfig\tmapping",
	"modules.tsv":  "# context\ttarget\trepository\tpath\tmodule",
	"answers.tsv":  "# context\timport\ttarget\trepository\tpath",
	"outcomes.tsv": "# context\timport\toutcome\tunique\treasons",
	"pins.tsv":     "# repository\turl\tcommit\tpath\tblob\tlicence (SPDX)",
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
		if len(row) != strings.Count(headers[name], "\t")+1 || slices.Contains(row, "") || seen[line] {
			return nil, fmt.Errorf("%s: malformed or repeated row %q", name, line)
		}
		seen[line] = true
		rows = append(rows, row)
	}
	return rows, nil
}

// token is a cell of the form byte:text. An absent token is "-".
type token struct {
	at   int
	text string
}

func (t token) present() bool { return t.text != "" }
func (t token) end() int      { return t.at + len(t.text) }

func parseToken(cell string) (token, error) {
	if cell == "-" {
		return token{}, nil
	}
	at, text, ok := strings.Cut(cell, ":")
	n, err := strconv.Atoi(at)
	if !ok || err != nil || text == "" {
		return token{}, fmt.Errorf("%q is not byte:text", cell)
	}
	return token{n, text}, nil
}

func tokens(cells []string) ([]token, error) {
	var out []token
	for _, c := range cells {
		t, err := parseToken(c)
		if err != nil {
			return nil, err
		}
		out = append(out, t)
	}
	return out, nil
}

type file struct {
	name, role, state string // name is repository/path
	module, prelude   token
	implicit          string
	end               int
	imports           []occurrence
}

type occurrence struct {
	id, file string
	// public, meta, import, all, name: their order in the source
	tokens []token
	module []string
}

type target struct {
	id, config, kind string // config is repository/path
	// name, srcDir, roots, globs, as written, each a TOML value
	tokens []token
}

type context struct {
	name, repo, dir, inventory string
	asks                       []string
	packages                   []pkg
}

type pkg struct{ name, repo, dir, config, mapping string }

type labels struct {
	dir      string
	files    []file
	targets  []target
	contexts []context
	modules  [][]string
	answers  [][]string
	outcomes [][]string
}

func load(dir string) (*labels, error) {
	l := &labels{dir: dir}
	rows, err := table(dir, "files.tsv")
	if err != nil {
		return nil, err
	}
	for _, r := range rows {
		ts, err := tokens(r[4:6])
		if err != nil {
			return nil, err
		}
		end, err := strconv.Atoi(r[7])
		if err != nil {
			return nil, err
		}
		l.files = append(l.files, file{r[0] + "/" + r[1], r[2], r[3], ts[0], ts[1], r[6], end, nil})
	}
	if rows, err = table(dir, "imports.tsv"); err != nil {
		return nil, err
	}
	seen := map[string]bool{}
	for _, r := range rows {
		ts, err := tokens(r[3:8])
		if err != nil {
			return nil, err
		}
		name := r[1] + "/" + r[2]
		i := slices.IndexFunc(l.files, func(f file) bool { return f.name == name })
		if i < 0 || seen[r[0]] {
			return nil, fmt.Errorf("%s: no such file, or a repeated ID", r[0])
		}
		seen[r[0]] = true
		l.files[i].imports = append(l.files[i].imports, occurrence{r[0], name, ts, strings.Split(r[8], "|")})
	}
	if _, err := os.Stat(filepath.Join(dir, "contexts.tsv")); err != nil {
		return l, nil
	}
	if rows, err = table(dir, "targets.tsv"); err != nil {
		return nil, err
	}
	for _, r := range rows {
		ts, err := tokens(r[4:])
		if err != nil {
			return nil, err
		}
		l.targets = append(l.targets, target{r[0], r[1] + "/" + r[2], r[3], ts})
	}
	if rows, err = table(dir, "contexts.tsv"); err != nil {
		return nil, err
	}
	for _, r := range rows {
		l.contexts = append(l.contexts, context{r[0], r[1], r[2], r[3], strings.Split(r[4], ","), nil})
	}
	if rows, err = table(dir, "packages.tsv"); err != nil {
		return nil, err
	}
	for _, r := range rows {
		i := slices.IndexFunc(l.contexts, func(c context) bool { return c.name == r[0] })
		if i < 0 {
			return nil, fmt.Errorf("packages.tsv: no context %s", r[0])
		}
		l.contexts[i].packages = append(l.contexts[i].packages, pkg{r[1], r[2], r[3], r[4], r[5]})
	}
	for name, to := range map[string]*[][]string{"modules.tsv": &l.modules, "answers.tsv": &l.answers, "outcomes.tsv": &l.outcomes} {
		if *to, err = table(dir, name); err != nil {
			return nil, err
		}
	}
	return l, nil
}

// read returns the bytes of repository/path. A Lake file of the workspace has the suffix .fixture on
// disk, so that the Lean bump and the toolchain setup, which find such files by name, pass it by.
func (l *labels) read(name string) (string, error) {
	file := filepath.Join(l.dir, "repos", name)
	data, err := os.ReadFile(file)
	if os.IsNotExist(err) {
		if fixture, err := os.ReadFile(file + ".fixture"); err == nil {
			return string(fixture), nil
		}
	}
	return string(data), err
}

// tree lists the .lean files of the fixture, lakefiles aside.
func (l *labels) tree() ([]string, error) {
	var out []string
	root := filepath.Join(l.dir, "repos")
	err := filepath.WalkDir(root, func(p string, d fs.DirEntry, err error) error {
		if err == nil && strings.HasSuffix(p, ".lean") && d.Name() != "lakefile.lean" {
			rel, _ := filepath.Rel(root, p)
			out = append(out, filepath.ToSlash(rel))
		}
		return err
	})
	return out, err
}
