package main

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/version"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"

	"golang.org/x/mod/modfile"
	"golang.org/x/tools/go/packages"
)

// unit is a package, or the tests of one.
type unit struct {
	mod     *module
	files   []string
	imports []string // units
	module  []string // files that say what the module is
	failed  string   // why the module could not be loaded. Then this is no package
}

// module is a folder where Go is asked. A module that Go refuses is asked once more with a copy of its go.mod, which Go may change.
type module struct {
	dir   string
	flags []string
}

func (m *module) config(mode packages.LoadMode) *packages.Config {
	c := &packages.Config{Dir: m.dir, Mode: mode | packages.NeedName | packages.NeedModule, BuildFlags: m.flags}
	if m.flags != nil {
		c.Env = append(os.Environ(), "GOWORK=off")
	}
	return c
}

// repaired is this module with a go.mod of its own, which can lack what the real one lacks. No file of the project changes.
func (m *module) repaired() (*module, error) {
	src, err := os.ReadFile(filepath.Join(m.dir, "go.mod"))
	if err != nil {
		return nil, err
	}
	f, err := modfile.ParseLax("go.mod", src, nil)
	if err != nil {
		return nil, err
	}
	if v := strings.TrimPrefix(runtime.Version(), "go"); f.Go != nil && version.Compare("go"+f.Go.Version, "go"+v) > 0 {
		f.AddGoStmt(v)
		f.DropToolchainStmt()
	}
	dir, err := os.MkdirTemp("", "mitos-go")
	if err != nil {
		return nil, err
	}
	if src, err = f.Format(); err != nil {
		return nil, err
	}
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), src, 0o600); err != nil {
		return nil, err
	}
	if sum, err := os.ReadFile(filepath.Join(m.dir, "go.sum")); err == nil {
		os.WriteFile(filepath.Join(dir, "go.sum"), sum, 0o600)
	}
	return &module{m.dir, []string{"-mod=mod", "-modfile=" + filepath.Join(dir, "go.mod")}}, nil
}

// modules gives the folders of the modules of the repository. Those of a go.work are read together.
func (r *reader) modules() (dirs []string, work bool) {
	out, err := exec.Command("git", "-C", r.root, "ls-files", "-z", "-co", "--exclude-standard", "--", "go.mod", "**/go.mod").Output()
	if err != nil {
		out = nil
	}
	_, err = os.Stat(filepath.Join(r.root, "go.work"))
	work = err == nil
	for m := range strings.SplitSeq(string(out), "\x00") {
		if _, err := os.Stat(filepath.Join(r.root, m)); m != "" && err == nil && !strings.Contains("/"+m, "/testdata/") && !strings.Contains("/"+m, "/vendor/") {
			dirs = append(dirs, filepath.Join(r.root, filepath.Dir(m)))
		}
	}
	if len(dirs) == 0 {
		dirs = []string{r.root}
	}
	return
}

// index names the packages of the project, and those of others that import one of these. No type is checked.
func (r *reader) index(through []string) ([]string, error) {
	r.units, r.folders, r.words = map[string]*unit{}, map[string]string{}, map[string]map[string]bool{}
	dirs, work := r.modules()
	done := map[string]bool{}
	load := func(m *module, what string) error {
		c := m.config(packages.NeedFiles | packages.NeedCompiledGoFiles | packages.NeedImports | packages.NeedDeps | packages.NeedForTest)
		c.Tests = true
		ps, err := packages.Load(c, what)
		if err == nil {
			r.packages(m, ps, through, done)
		}
		return err
	}
	if work && load(&module{dir: r.root}, "work") != nil { // each module of the workspace
		done = map[string]bool{}
	}
	for _, d := range dirs {
		if done[d] {
			continue
		}
		m := &module{dir: d}
		err := load(m, "./...")
		if err != nil {
			if again, e := m.repaired(); e == nil && load(again, "./...") == nil {
				r.temporary = append(r.temporary, again)
				continue
			}
			mod := r.rel(filepath.Join(d, "go.mod"))
			why, _, _ := strings.Cut(err.Error(), "; to add:\n") // what Go says next is a command, and often not the right one
			r.units[mod] = &unit{mod: m, module: []string{filepath.Join(d, "go.mod")}, failed: mod + " could not be loaded: " + strings.TrimSpace(why)}
		}
	}
	if len(r.units) == 0 {
		return nil, fmt.Errorf("no package is in %s", r.root) // to read nothing is no answer
	}
	for _, u := range r.units {
		u.imports = slices.DeleteFunc(u.imports, func(p string) bool { return r.units[p] == nil })
		slices.Sort(u.imports)
		u.imports = slices.Compact(u.imports)
	}
	return sorted(r.units), nil
}

func (r *reader) packages(m *module, ps []*packages.Package, through []string, done map[string]bool) {
	packages.Visit(ps, nil, func(p *packages.Package) {
		if slices.Contains(through, p.PkgPath) {
			return // the library itself is what the rules speak of
		}
		own := p.Module != nil && p.Module.Main
		if own {
			done[p.Module.Dir] = true
		}
		for _, t := range through {
			own = own || p.Imports[t] != nil
		}
		files := p.CompiledGoFiles
		if len(files) == 0 {
			files = p.GoFiles
		}
		if !own || len(files) == 0 || strings.HasSuffix(p.ID, ".test") {
			return
		}
		name := p.PkgPath
		if p.ForTest != "" {
			name = p.ForTest + testUnit
			files = slices.DeleteFunc(slices.Clone(files), func(f string) bool { return !strings.HasSuffix(f, "_test.go") })
			if len(files) == 0 {
				return
			}
		}
		u := r.units[name]
		if u == nil {
			u = &unit{mod: m}
			r.units[name] = u
		} else if u.mod != m {
			return // two modules read it
		}
		u.files = append(u.files, files...)
		for _, i := range p.Imports {
			u.imports = append(u.imports, i.PkgPath)
		}
		if p.ForTest != "" {
			u.imports = append(u.imports, p.ForTest)
		} else {
			r.folders[p.PkgPath] = r.folderOf(p)
		}
		if p.Module != nil {
			u.module = []string{p.Module.GoMod}
		}
	})
}

// settings are those of Go that can change what it finds. Another one, GOGCCFLAGS, has a new folder each time.
var settings = []string{"GOVERSION", "GOROOT", "GOMODCACHE", "GOFLAGS", "GOWORK", "GOOS", "GOARCH", "GOEXPERIMENT", "GOTOOLCHAIN", "GO111MODULE",
	"GO386", "GOAMD64", "GOARM", "GOARM64", "GOMIPS", "GOMIPS64", "GOPPC64", "GORISCV64", "GOWASM",
	"CGO_ENABLED", "CC", "CXX", "CGO_CFLAGS", "CGO_CPPFLAGS", "CGO_CXXFLAGS", "CGO_LDFLAGS", "PKG_CONFIG"}

// built has the ends of the files that Go makes a package of.
var built = []string{".go", ".c", ".cc", ".cpp", ".cxx", ".m", ".h", ".hh", ".hpp", ".hxx", ".f", ".F", ".for", ".f90", ".s", ".S", ".sx", ".swig", ".swigcxx", ".syso"}

// asked is what this unit rests on: the files of its packages, and of those that it imports, since their types are in its steps. What Go keeps in its cache
// and in GOROOT never changes for one version.
func (r *reader) asked(name string) []Question {
	out := []Question{{IsQuestion: QuestionCommand, Command: Command{Run: append([]string{"go", "env"}, settings...)}}, {IsQuestion: QuestionVariable, Variable: "GOPACKAGESDRIVER"}}
	files, seen := map[string]bool{}, map[string]bool{}
	folders := map[string]bool{}
	var add func(u string)
	add = func(name string) {
		u := r.units[name]
		if u == nil || seen[name] {
			return
		}
		seen[name] = true
		for _, f := range u.files {
			if s := r.rel(f); !filepath.IsAbs(s) {
				files[s] = true
				folders[filepath.Dir(s)] = true
			}
		}
		for _, m := range u.module {
			files[r.rel(m)] = true
			files[r.rel(filepath.Join(filepath.Dir(m), "go.sum"))] = true
			files[r.rel(filepath.Join(filepath.Dir(m), "vendor/modules.txt"))] = true
		}
		for _, i := range u.imports {
			add(i)
		}
	}
	add(name)
	for _, f := range []string{"go.work", "go.work.sum"} {
		files[f] = true
	}
	for _, d := range sorted(folders) {
		out = append(out, Question{IsQuestion: QuestionFolder, Folder: Folder{d, append([]string{"go.mod"}, built...)}})
	}
	for _, f := range sorted(files) {
		out = append(out, Question{IsQuestion: QuestionFile, File: f})
	}
	return out
}

func (r *reader) wordsOf(u string) map[string]bool {
	if w := r.words[u]; w != nil {
		return w
	}
	w := map[string]bool{}
	for _, name := range r.units[u].files {
		f, _ := parser.ParseFile(token.NewFileSet(), name, nil, parser.SkipObjectResolution|parser.ParseComments)
		if f == nil {
			continue
		}
		for _, l := range linknames([]*ast.File{f}) {
			for _, s := range l {
				w[s[strings.LastIndexByte(s, '.')+1:]] = true
			}
		}
		ast.Inspect(f, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.Ident:
				w[n.Name] = true
				w[aStore] = w[aStore] || n.Name == "append" || n.Name == "copy"
			case *ast.AssignStmt:
				for _, l := range n.Lhs {
					part(w, l)
				}
			case *ast.RangeStmt:
				part(w, n.Key)
				part(w, n.Value)
			case *ast.SendStmt, *ast.CompositeLit:
				w[aStore] = true
			}
			return true
		})
	}
	r.words[u] = w
	return w
}

// aStore is the word of each unit with a step `store` (`storeWord` in Ir/Mean.lean).
const aStore = "a store"

// part: a write to an element, or through an address.
func part(w map[string]bool, l ast.Expr) {
	switch ast.Unparen(l).(type) {
	case *ast.IndexExpr, *ast.StarExpr:
		w[aStore] = true
	}
}
