// Package leandecl checks the hand labels of Lean declaration uses and proof dependencies. README.md
// is the contract.
package leandecl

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
	"files.tsv":         "# repository\tpath\trole\tmodule",
	"names.tsv":         "# name",
	"uses.tsv":          "# id\trepository\tpath\tname\tclass\tconstant\tdeclaration\tpart",
	"declarations.tsv":  "# id\trepository\tpath\tname\tqualified\tkind",
	"dependencies.tsv":  "# declaration\tpart\tconstant\thow\tuses",
	"helpers.tsv":       "# environment\trepository\tpath\thelper\towner\tpart",
	"environments.tsv":  "# environment\ttoolchain\tsees\tinventory",
	"members.tsv":       "# environment\trepository\tpath\tstate",
	"records.tsv":       "# set\tenvironment\trepository\tpath\tbuilt-in\ttree\ttoolchain\tartifact\tlevel\tverdict",
	"unexamined.tsv":    "# set\tenvironment\trepository\tpath\treason",
	"outcomes.tsv":      "# question\tset\tenvironment\tconstant\trelation\tstate\texamined\treasons\tsupports",
	"substitutions.tsv": "# id\trepository\tpath\tattribute\tkind\tfrom\tto\ttheorem",
	"compiled.tsv":      "# environment\tdeclaration\tconstant\truns\tvia",
	"links.tsv":         "# field\tname\tstub\tsolution",
	"pins.tsv":          "# repository\turl\tcommit\tpath\tblob\tlicence (SPDX)",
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

type file struct {
	name, role, module string // name is repository/path
}

type use struct {
	id, file                           string
	name                               token
	class, constant, declaration, part string
}

type declaration struct {
	id, file        string
	name            token
	qualified, kind string
}

type environment struct {
	name, toolchain string
	sees            []string
	complete        bool
	members         []string // files, in the order of members.tsv
	fails           map[string]bool
}

type labels struct {
	dir   string
	names []string // every use of these names is labelled
	files []file
	uses  []use
	decls []declaration
	envs  []environment
	rows  map[string][][]string // the other tables
}

func list(cell string) []string {
	if cell == "-" {
		return nil
	}
	return strings.Split(cell, ",")
}

func load(dir string) (*labels, error) {
	l := &labels{dir: dir, rows: map[string][][]string{}}
	for name := range headers {
		rows, err := table(dir, name)
		if os.IsNotExist(err) && (name == "links.tsv" || name == "pins.tsv") {
			continue
		}
		if err != nil {
			return nil, err
		}
		l.rows[name] = rows
	}
	for _, r := range l.rows["files.tsv"] {
		l.files = append(l.files, file{r[0] + "/" + r[1], r[2], r[3]})
	}
	for _, r := range l.rows["names.tsv"] {
		l.names = append(l.names, r[0])
	}
	for _, r := range l.rows["uses.tsv"] {
		t, err := parseToken(r[3])
		if err != nil {
			return nil, err
		}
		l.uses = append(l.uses, use{r[0], r[1] + "/" + r[2], t, r[4], r[5], r[6], r[7]})
	}
	for _, r := range l.rows["declarations.tsv"] {
		t, err := parseToken(r[3])
		if err != nil {
			return nil, err
		}
		if _, ok := l.decl(r[0]); ok {
			return nil, fmt.Errorf("declarations.tsv: %s is there twice", r[0])
		}
		l.decls = append(l.decls, declaration{r[0], r[1] + "/" + r[2], t, r[4], r[5]})
	}
	for _, r := range l.rows["environments.tsv"] {
		l.envs = append(l.envs, environment{r[0], r[1], list(r[2]), r[3] == "complete", nil, map[string]bool{}})
	}
	for _, r := range l.rows["members.tsv"] {
		i := slices.IndexFunc(l.envs, func(e environment) bool { return e.name == r[0] })
		if i < 0 {
			return nil, fmt.Errorf("members.tsv: no environment %s", r[0])
		}
		name := r[1] + "/" + r[2]
		l.envs[i].members = append(l.envs[i].members, name)
		l.envs[i].fails[name] = r[3] == "fails"
	}
	return l, nil
}

func (l *labels) decl(id string) (declaration, bool) {
	for _, d := range l.decls {
		if d.id == id {
			return d, true
		}
	}
	return declaration{}, false
}

func (l *labels) env(name string) (environment, bool) {
	for _, e := range l.envs {
		if e.name == name {
			return e, true
		}
	}
	return environment{}, false
}

func (l *labels) file(name string) (file, bool) {
	for _, f := range l.files {
		if f.name == name {
			return f, true
		}
	}
	return file{}, false
}

func (l *labels) read(name string) (string, error) {
	data, err := os.ReadFile(filepath.Join(l.dir, "repos", name))
	return string(data), err
}

// tree lists the files under a folder, as slash paths.
func tree(root string) ([]string, error) {
	var out []string
	err := filepath.WalkDir(root, func(p string, d fs.DirEntry, err error) error {
		if err == nil && !d.IsDir() {
			rel, _ := filepath.Rel(root, p)
			out = append(out, filepath.ToSlash(rel))
		}
		return err
	})
	return out, err
}
