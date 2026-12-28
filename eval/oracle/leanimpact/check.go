// Package leanimpact checks the hand labels of Lean import paths and module impact. README.md is the
// contract.
package leanimpact

import (
	"encoding/json"
	"fmt"
	"io/fs"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
)

var headers = map[string]string{
	"contexts":     "# context\trepository\tdir\tsteps",
	"packages":     "# context\tpackage\trepository\tdir\tinventory",
	"targets":      "# target\trepository\tconfig\tkind\tsource\tholds",
	"views":        "# context\tview\twithdraw\tunpinned",
	"coverage":     "# context\tview\tcoverage\tgaps",
	"imports":      "# id\trepository\tpath\tflags\tname",
	"steps":        "# context\timport\trepository\tpath\tunique",
	"outcomes":     "# context\tview\tquestion\tof\tfrom\tfound",
	"impact":       "# context\tview\tof\trepository\tpath\tmodule\tsteps\tsupports\tsure",
	"paths":        "# context\tview\tof\tfrom\timports",
	"bounds":       "# context\tview\tof\tfrom\tbound\tlisted\tmore",
	"repositories": "# context\tview\trepository\taffected",
	"pins":         "# repository\turl\tcommit\tpath\tblob\tlicence (SPDX)",
}

func table(dir, name string) ([][]string, error) {
	data, err := os.ReadFile(filepath.Join(dir, name+".tsv"))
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

func list(cell string) []string {
	if cell == "-" {
		return nil
	}
	return strings.Split(cell, ",")
}

func row(cells ...string) string { return strings.Join(cells, "\t") }

// An occurrence is one import of a file, which is written repository/path.
type occurrence struct{ id, file, flags, name string } // name is byte:text

func (o occurrence) module() string { _, m, _ := strings.Cut(o.name, ":"); return m }

type fixture struct {
	dir        string
	rows       map[string][][]string
	files      []string // every Lean file, as repository/path
	occ        map[string][]occurrence
	unreadable []string
	outside    []string // files that no target of any context maps
}

func load(dir string) (*fixture, error) {
	f := &fixture{dir: dir, rows: map[string][][]string{}, occ: map[string][]occurrence{}}
	for name := range headers {
		rows, err := table(dir, name)
		if err != nil && !(name == "pins" && os.IsNotExist(err)) {
			return nil, err
		}
		f.rows[name] = rows
	}
	if err := f.list(); err != nil {
		return nil, err
	}
	ids := map[string]string{}
	seen := map[string]bool{}
	for _, r := range f.rows["imports"] {
		key := row(r[1]+"/"+r[2], r[3], r[4])
		if seen[r[0]] || ids[key] != "" {
			return nil, fmt.Errorf("imports: %s has a repeated ID or place", r[0])
		}
		seen[r[0]], ids[key] = true, r[0]
	}
	for _, name := range f.files {
		src, err := f.read(name)
		if err != nil {
			return nil, fmt.Errorf("%w: run eval/oracle/trace/fetch-pins.sh on this fixture", err)
		}
		found, err := scan(src)
		if err != nil {
			f.unreadable = append(f.unreadable, name)
			continue
		}
		for _, o := range found {
			o.file, o.id = name, ids[row(name, o.flags, o.name)]
			if o.id == "" {
				o.id = "unlabelled " + name + " " + o.name
			}
			f.occ[name] = append(f.occ[name], o)
		}
	}
	for _, file := range f.files {
		if !slices.ContainsFunc(f.rows["packages"], func(p []string) bool { m, _ := f.owned(p, file); return m != "" }) {
			f.outside = append(f.outside, file)
		}
	}
	return f, nil
}

// list takes the Lean files from pins.tsv, or from the tree when the fixture has no pins.
func (f *fixture) list() error {
	for _, r := range f.rows["pins"] {
		if strings.HasSuffix(r[3], ".lean") && r[3] != "lakefile.lean" {
			f.files = append(f.files, r[0]+"/"+r[3])
		}
	}
	if f.rows["pins"] != nil {
		return nil
	}
	root := filepath.Join(f.dir, "repos")
	return filepath.WalkDir(root, func(p string, d fs.DirEntry, err error) error {
		if err == nil && strings.HasSuffix(p, ".lean") {
			rel, _ := filepath.Rel(root, p)
			f.files = append(f.files, filepath.ToSlash(rel))
		}
		return err
	})
}

// read returns the bytes of repository/path. A Lake file of the workspace ends in .fixture on disk.
func (f *fixture) read(name string) (string, error) {
	file := filepath.Join(f.dir, "repos", name)
	data, err := os.ReadFile(file)
	if os.IsNotExist(err) {
		if lake, err := os.ReadFile(file + ".fixture"); err == nil {
			return string(lake), nil
		}
	}
	return string(data), err
}

// skip moves past whitespace, line comments and nested block comments.
func skip(src string, i int) int {
	for i < len(src) {
		switch rest := src[i:]; {
		case strings.ContainsRune(" \r\n", rune(src[i])):
			i++
		case strings.HasPrefix(rest, "--"):
			n := strings.IndexByte(rest, '\n')
			if n < 0 {
				return len(src)
			}
			i += n
		case strings.HasPrefix(rest, "/-") && !strings.HasPrefix(rest, "/--") && !strings.HasPrefix(rest, "/-!"):
			depth := 1
			for i += 2; depth > 0 && i < len(src); {
				switch {
				case strings.HasPrefix(src[i:], "/-"):
					depth, i = depth+1, i+2
				case strings.HasPrefix(src[i:], "-/"):
					depth, i = depth-1, i+2
				default:
					i++
				}
			}
		default:
			return i
		}
	}
	return i
}

var (
	word       = regexp.MustCompile(`^[a-z]+`)
	moduleName = regexp.MustCompile(`^[\pL_][\pL\pN_]*(\.[\pL_][\pL\pN_]*)*`)
)

// scan reads the imports of a header. It refuses an import with no plain name after it.
func scan(src string) ([]occurrence, error) {
	i := skip(src, 0)
	eat := func(w string) bool {
		if word.FindString(src[i:]) != w {
			return false
		}
		i = skip(src, i+len(w))
		return true
	}
	eat("module")
	eat("prelude")
	var out []occurrence
	for {
		start := i
		var flags []string
		for _, w := range []string{"public", "meta"} {
			if eat(w) {
				flags = append(flags, w)
			}
		}
		if !eat("import") {
			i = start
			return out, nil
		}
		if eat("all") {
			flags = append(flags, "all")
		}
		name := moduleName.FindString(src[i:])
		if end := i + len(name); name == "" || end < len(src) && skip(src, end) == end {
			return nil, fmt.Errorf("no module name at byte %d", i)
		}
		if flags == nil {
			flags = []string{"-"}
		}
		out = append(out, occurrence{flags: strings.Join(flags, ","), name: fmt.Sprintf("%d:%s", i, name)})
		i = skip(src, i+len(name))
	}
}

func holds(globs, module string) bool {
	return slices.ContainsFunc(strings.Split(globs, ","), func(g string) bool {
		if base, ok := strings.CutSuffix(g, ".+"); ok {
			return strings.HasPrefix(module, base+".")
		}
		if base, ok := strings.CutSuffix(g, ".*"); ok {
			return module == base || strings.HasPrefix(module, base+".")
		}
		return g == module
	})
}

// A step goes from the importing file to one file that can provide the import.
type step struct {
	id, from, to string
	unique       bool
}

// A graph is one context after one view.
type graph struct {
	modules map[string]string // file to module name
	steps   []step
	gaps    []string
}

// owned gives the module name of a file in one package, and whether an import can reach it there.
func (f *fixture) owned(pkg []string, file string) (module string, importable bool) {
	for _, t := range f.rows["targets"] {
		if t[1] != pkg[2] || path.Dir(t[2]) != pkg[3] {
			continue
		}
		rel, ok := strings.CutPrefix(file, path.Join(t[1], t[4])+"/")
		name := strings.ReplaceAll(strings.TrimSuffix(rel, ".lean"), "/", ".")
		if ok && holds(t[5], name) {
			module, importable = name, importable || t[3] == "lib"
		}
	}
	return
}

func (f *fixture) graph(context string, withdraw, unpinned []string) graph {
	g := graph{modules: map[string]string{}}
	providers := map[string][]string{} // with the files that the view unpins
	gone := func(file string) bool {
		repo, _, _ := strings.Cut(file, "/")
		return slices.Contains(unpinned, file) || slices.Contains(unpinned, repo)
	}
	whole := true
	repos := map[string]bool{}
	for _, p := range f.rows["packages"] {
		if p[0] != context {
			continue
		}
		inventory := p[4]
		if slices.Contains(unpinned, p[2]) {
			inventory = "none"
		}
		repos[p[2]] = inventory != "none" || repos[p[2]]
		if inventory != "whole" {
			whole = false
			g.gaps = append(g.gaps, map[string]string{"none": "unexamined:", "part": "part:"}[inventory]+p[1])
		}
		for _, file := range f.files {
			if m, importable := f.owned(p, file); m != "" {
				if importable {
					providers[m] = append(providers[m], file)
				}
				if !gone(file) {
					g.modules[file] = m
				}
			}
		}
	}
	for _, u := range unpinned {
		if strings.Contains(u, "/") {
			g.gaps = append(g.gaps, "unpinned:"+u)
		}
	}
	for _, file := range f.files {
		if g.modules[file] != "" && slices.Contains(f.unreadable, file) {
			g.gaps = append(g.gaps, "unreadable:"+file)
		}
	}
	for _, file := range f.files {
		if g.modules[file] == "" {
			continue
		}
		for _, o := range f.occ[file] {
			if slices.Contains(withdraw, o.id) {
				continue
			}
			to := providers[o.module()]
			for _, p := range to {
				if !gone(p) {
					g.steps = append(g.steps, step{o.id, file, p, whole && len(to) == 1})
				}
			}
			root, _, _ := strings.Cut(o.module(), ".")
			if whole && len(to) == 0 && !slices.Contains([]string{"Init", "Lake", "Lean", "Std"}, root) {
				g.gaps = append(g.gaps, "no-provider:"+o.id)
			}
		}
	}
	for _, file := range f.outside {
		if repo, _, _ := strings.Cut(file, "/"); repos[repo] {
			g.gaps = append(g.gaps, "outside:"+file)
		}
	}
	return g
}

// routes lists the import IDs of each way from one file to another. No file repeats, except that a
// way may end where it began.
func routes(steps []step, from, to string) []string {
	var out, ids []string
	visited := map[string]bool{from: true}
	var walk func(string)
	walk = func(at string) {
		for _, s := range steps {
			if s.from != at || s.to != to && visited[s.to] {
				continue
			}
			ids = append(ids, s.id)
			if s.to == to {
				out = append(out, strings.Join(ids, ","))
			} else {
				visited[s.to] = true
				walk(s.to)
				delete(visited, s.to)
			}
			ids = ids[:len(ids)-1]
		}
	}
	walk(from)
	return out
}

// grow adds the start of each pair whose end is in the set, until nothing changes.
func grow(pairs [][2]string, of string) map[string]bool {
	in := map[string]bool{}
	for changed := true; changed; {
		changed = false
		for _, p := range pairs {
			if !in[p[0]] && (p[1] == of || in[p[1]]) {
				in[p[0]], changed = true, true
			}
		}
	}
	return in
}

// lakeTargets reads the libraries and executables of a lakefile.toml whose values stand on one line.
func lakeTargets(src string) ([]string, error) {
	var out []string
	kind := ""
	values := map[string][]string{}
	flush := func() {
		if kind == "" {
			return
		}
		one := func(key, other string) string {
			if v := values[key]; len(v) == 1 {
				return v[0]
			}
			return other
		}
		name, source := one("name", ""), one("srcDir", ".")
		holds := one("root", name)
		if kind == "lib" {
			roots := values["roots"]
			if roots == nil {
				roots = []string{name}
			}
			for i := range roots {
				roots[i] += ".*"
			}
			if values["globs"] != nil {
				roots = values["globs"]
			}
			holds = strings.Join(roots, ",")
		}
		out = append(out, row(name, kind, source, holds))
	}
	for line := range strings.Lines(src) {
		line = strings.TrimSpace(line)
		if strings.HasPrefix(line, "[") {
			flush()
			kind, values = "", map[string][]string{}
			if rest, ok := strings.CutPrefix(line, "[[lean_"); ok {
				kind = strings.TrimSuffix(rest, "]]")
			}
		} else if key, value, ok := strings.Cut(line, " = "); ok && kind != "" && slices.Contains([]string{"name", "srcDir", "root", "roots", "globs"}, key) {
			if !strings.HasPrefix(value, "[") {
				value = "[" + value + "]"
			}
			var v []string
			if err := json.Unmarshal([]byte(value), &v); err != nil {
				return nil, fmt.Errorf("%s: %w", line, err)
			}
			values[key] = v
		}
	}
	flush()
	return out, nil
}
