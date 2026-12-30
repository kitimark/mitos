package main

import (
	"os"
	"path/filepath"
	"slices"
	"strings"

	"golang.org/x/mod/modfile"
	"golang.org/x/mod/module"
)

// What this reader asked the disk, as questions that `mitos` asks again before it uses what was found. See `../README.md`.
//
// Go reads most of it and does not say what. So this follows the rules by which it looks for packages: every folder below a module, each
// module that a go.mod or a go.work puts in a folder, and the folder of each package that was loaded. What Go keeps in its cache and in GOROOT never
// changes for one version, so only a module that is missing there is a question.

// question is a line of the output. Unit is there if what the unit says rests on this file.
type question struct {
	Unit  string   `json:"unit,omitempty"`
	Asked string   `json:"asked"`
	Path  string   `json:"path,omitempty"`
	Ends  []string `json:"ends,omitempty"`
	Name  string   `json:"name,omitempty"`
	Run   []string `json:"run,omitempty"`
}

// built has the ends of the files that Go makes a package of.
var built = []string{".go", ".c", ".cc", ".cpp", ".cxx", ".m", ".h", ".hh", ".hpp", ".hxx", ".f", ".F", ".for", ".f90", ".s", ".S", ".sx", ".swig", ".swigcxx", ".syso"}

type asked struct {
	repo  *repository
	deps  []string
	done  map[string]bool // folders
	mains map[string]bool // modules
	list  []question
	files map[string]int // where each file is in list
}

func newAsked(repo *repository, deps []string) *asked {
	a := &asked{repo: repo, deps: deps, done: map[string]bool{}, mains: map[string]bool{}, files: map[string]int{}}
	a.list = append(a.list, question{Asked: "command", Run: append([]string{"go", "env"}, settings...)}, question{Asked: "variable", Name: "GOPACKAGESDRIVER"})
	// A variable can name one too, wherever it is.
	if lines, err := goEnv(repo.root, "GOWORK"); err == nil && lines[0] != "off" && lines[0] != "" {
		a.work(lines[0])
	}
	return a
}

// settings are those of Go that can change what it finds. Another one, GOGCCFLAGS, has a new folder each time.
var settings = []string{"GOVERSION", "GOROOT", "GOMODCACHE", "GOFLAGS", "GOWORK", "GOOS", "GOARCH", "GOEXPERIMENT", "GOTOOLCHAIN", "GO111MODULE", "GOPROXY", "GOPRIVATE",
	"GONOPROXY", "GONOSUMDB", "GOSUMDB", "GOVCS", "GO386", "GOAMD64", "GOARM", "GOARM64", "GOMIPS", "GOMIPS64", "GOPPC64", "GORISCV64", "GOWASM",
	"CGO_ENABLED", "CC", "CXX", "CGO_CFLAGS", "CGO_CPPFLAGS", "CGO_CXXFLAGS", "CGO_LDFLAGS", "PKG_CONFIG"}

// short gives a path from the root, if it is below it.
func (a *asked) short(p string) string {
	if rel, ok := a.repo.inside(p); ok {
		return rel
	}
	return p
}

func (a *asked) file(p, unit string) {
	p = a.short(p)
	if i, ok := a.files[p]; !ok {
		a.files[p] = len(a.list)
		a.list = append(a.list, question{Unit: unit, Asked: "file", Path: p})
	} else if unit != "" && a.list[i].Unit == "" {
		a.list[i].Unit = unit
	} else if unit != "" && a.list[i].Unit != unit {
		a.list = append(a.list, question{Unit: unit, Asked: "file", Path: p})
	}
}

// git is a command that lists files, and each file of the list was read.
func (a *asked) git(args []string, files []string) {
	a.list = append(a.list, question{Asked: "command", Run: append([]string{"git"}, args...)})
	for _, f := range files {
		a.file(filepath.Join(a.repo.root, f), "")
	}
}

// folder is one that Go looks through for the files of a package. It gives the folders in it.
func (a *asked) folder(dir string) (below []string) {
	if a.done[dir] || slices.ContainsFunc(a.deps, func(d string) bool { return strings.HasPrefix(dir+string(filepath.Separator), d) }) && !a.mine(dir) {
		return nil
	}
	a.done[dir] = true
	a.list = append(a.list, question{Asked: "folder", Path: a.short(dir), Ends: append([]string{"go.mod"}, built...)})
	es, _ := os.ReadDir(dir)
	for _, e := range es {
		if e.IsDir() {
			below = append(below, e.Name())
		} else if slices.ContainsFunc(built, func(end string) bool { return strings.HasSuffix(e.Name(), end) }) {
			a.file(filepath.Join(dir, e.Name()), "")
		}
	}
	return below
}

// mine says that a folder is in the repository, which can be GOROOT itself.
func (a *asked) mine(dir string) bool {
	_, ok := a.repo.inside(dir)
	return ok
}

// walk is what `./...` looks through.
func (a *asked) walk(dir string) {
	for _, name := range a.folder(dir) {
		if name[0] == '.' || name[0] == '_' || name == "testdata" || name == "vendor" {
			continue
		}
		next := filepath.Join(dir, name)
		if _, err := os.Stat(filepath.Join(next, "go.mod")); err == nil {
			a.file(filepath.Join(next, "go.mod"), "")
			continue
		}
		a.walk(next)
	}
}

// module is a folder with a go.mod, and all that this file and the go.work around it lead to.
func (a *asked) module(dir string, main bool) {
	mod := filepath.Join(dir, "go.mod")
	a.file(mod, "")
	if !a.done[dir] {
		a.walk(dir)
	}
	if !main || a.mains[dir] {
		return
	}
	a.mains[dir] = true
	a.file(filepath.Join(dir, "go.sum"), "")
	a.file(filepath.Join(dir, "vendor", "modules.txt"), "")
	if f, _ := readMod(mod); f != nil {
		a.replaced(dir, f.Replace)
	}
	// Go looks for a go.work in each folder up to the top.
	for d := dir; ; d = filepath.Dir(d) {
		if work := filepath.Join(d, "go.work"); a.work(work) || d == filepath.Dir(d) {
			break
		}
	}
}

func (a *asked) work(file string) bool {
	if _, ok := a.files[a.short(file)]; !ok {
		a.file(file, "")
		a.file(file+".sum", "")
		a.file(filepath.Join(filepath.Dir(file), "vendor", "modules.txt"), "")
	}
	src, err := os.ReadFile(file)
	if err != nil {
		return false
	}
	if f, err := modfile.ParseWork(file, src, anyVersion); err == nil {
		for _, u := range f.Use {
			a.module(placeOf(filepath.Dir(file), u.Path), false)
		}
		a.replaced(filepath.Dir(file), f.Replace)
	}
	return true
}

func (a *asked) replaced(dir string, all []*modfile.Replace) {
	for _, r := range all {
		if r.New.Version == "" {
			a.module(placeOf(dir, r.New.Path), false)
		}
	}
}

func placeOf(dir, p string) string {
	if p = filepath.FromSlash(p); filepath.IsAbs(p) {
		return p
	}
	return filepath.Join(dir, p)
}

// loaded is what a module turned out to be. If it is not whole, it matters which modules are not in the cache of Go.
func (a *asked) loaded(r *reader, dir string, whole bool) {
	inside, code := false, false
	for _, p := range r.all {
		code = code || len(p.GoFiles) > 0
		if p.Dir != "" {
			a.folder(p.Dir) // such as one behind a link, or in vendor
		}
		if _, ok := r.dirs[p.Types]; ok {
			inside = true
			for _, f := range p.GoFiles {
				a.file(f, r.unit)
			}
		}
	}
	if inside || !code { // a module can have only tests
		a.file(filepath.Join(r.root, dir, "go.mod"), r.unit)
	}
	if whole {
		return
	}
	if f := a.repo.mods[dir]; f != nil {
		absent := func(m module.Version) {
			for _, p := range pathsOf(a.repo.cachedAt(m)) {
				if _, err := os.Stat(p); err != nil {
					a.list = append(a.list, question{Asked: "there", Path: a.short(p)})
				}
			}
		}
		for _, q := range f.Require {
			absent(q.Mod)
		}
		for _, q := range f.Replace {
			if q.New.Version != "" {
				absent(q.New)
			}
		}
	}
}

func pathsOf(file, dir string) []string {
	if file == "" {
		return nil
	}
	return []string{file, dir}
}
