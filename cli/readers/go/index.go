package main

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/version"
	"hash/fnv"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strings"

	"golang.org/x/mod/modfile"
	"golang.org/x/tools/go/packages"
)

// unit is a package, or the tests of one.
type unit struct {
	mod     *module
	files   []string  // what is compiled: for cgo also what it makes
	source  []string  // what a person writes
	imports []string  // units
	libs    []string  // what it imports that is no unit
	speaks  *speaking // what is known of the libraries that its module can import
	module  []string  // files that say what the module is
	absent  []string  // the folders where a package can come from that an import names and that is not there
	unread  bool      // code that imports this cannot be read
	twice   []string  // a file of each other folder that has a package with this name, for another module. That one is not read
	failed  string    // why the module could not be loaded. Then this is no package
}

// module is a folder where Go is asked. A module that Go refuses is asked once more with a copy of its go.mod, which Go may change.
type module struct {
	dir       string
	flags     []string
	env       []string
	around    []string // what says where each package comes from, and which version
	temporary string   // a folder with its copy of a go.mod or a go.work
	local     []local  // the modules that are in a folder of this computer, by a `replace`
}

type local struct{ path, dir string }

func (r *reader) module(dir string, work bool, dirs []string) *module {
	m := &module{dir: dir}
	m.around, m.local = origins(dir, work, dirs)
	for _, f := range m.around {
		r.list = append(r.list, Question{IsQuestion: QuestionFile, File: r.rel(f)})
	}
	return m
}

// origins gives the files that say from which folder the packages of a module come: a go.mod with each folder of a `replace`, also one that is not there yet, and
// what `vendor` has. In a workspace each module counts, since Go takes one version for all.
func origins(dir string, work bool, dirs []string) (out []string, in []local) {
	add := func(dir string, rs []*modfile.Replace) {
		for _, r := range rs {
			if r.New.Version == "" {
				p := r.New.Path
				if !filepath.IsAbs(p) {
					p = filepath.Join(dir, p)
				}
				out, in = append(out, filepath.Join(p, "go.mod")), append(in, local{r.Old.Path, p})
			}
		}
	}
	all := []string{dir}
	if work {
		all = append(all, dirs...)
		file := filepath.Join(dir, "go.work")
		if src, err := os.ReadFile(file); err == nil {
			if f, err := modfile.ParseWork(file, src, func(_, v string) (string, error) { return v, nil }); err == nil {
				add(dir, f.Replace)
				for _, u := range f.Use {
					if p := u.Path; filepath.IsAbs(p) {
						all = append(all, p)
					} else {
						all = append(all, filepath.Join(dir, p))
					}
				}
			}
		}
	}
	for _, d := range all {
		mod := filepath.Join(d, "go.mod")
		out = append(out, mod, filepath.Join(d, "go.sum"), filepath.Join(d, "vendor/modules.txt"))
		if src, err := os.ReadFile(mod); err == nil {
			if f, err := modfile.Parse(mod, src, func(_, v string) (string, error) { return v, nil }); err == nil {
				add(d, f.Replace)
			}
		}
	}
	slices.Sort(out)
	return slices.Compact(out), in
}

// places gives the folders where a package can come from that is not there now.
func (m *module) places(path string) []string {
	out := []string{filepath.Join(m.dir, "vendor", path)}
	for _, l := range m.local {
		if s, ok := strings.CutPrefix(path, l.path); ok && (s == "" || s[0] == '/') {
			out = append(out, filepath.Join(l.dir, s))
		}
	}
	return out
}

func (m *module) config(mode packages.LoadMode) *packages.Config {
	c := &packages.Config{Dir: m.dir, Mode: mode | packages.NeedName | packages.NeedModule, BuildFlags: m.flags}
	if m.env != nil {
		c.Env = append(os.Environ(), m.env...)
	}
	return c
}

// offline takes what is in the cache of Go, and asks nobody for a sum. With GOSUMDB=off a Go that starts another version of itself refuses to.
var offline = []string{"GOPROXY=off", "GONOSUMDB=*"}

// copied gives a new folder with a copy of a file that Go may change, and the one with the sums.
func copied(file string, src []byte, sums string) (string, error) {
	dir, err := os.MkdirTemp("", "mitos-go")
	if err != nil {
		return "", err
	}
	if sum, err := os.ReadFile(filepath.Join(filepath.Dir(file), sums)); err == nil {
		os.WriteFile(filepath.Join(dir, sums), sum, 0o600)
	}
	return dir, os.WriteFile(filepath.Join(dir, filepath.Base(file)), src, 0o600)
}

// newer gives the version of Go that runs here if this one is a newer one.
func newer(v string) (string, bool) {
	own := strings.TrimPrefix(runtime.Version(), "go")
	return own, version.Compare("go"+v, "go"+own) > 0
}

// repaired is this module with a go.mod of its own, which can lack what the real one lacks. No file of the project changes. `without` are requirements that nobody can get:
// then only who imports one does not compile.
func (m *module) repaired(env, without []string) (*module, error) {
	file := filepath.Join(m.dir, "go.mod")
	src, err := os.ReadFile(file)
	if err != nil {
		return nil, err
	}
	f, err := modfile.Parse("go.mod", src, func(_, v string) (string, error) { return v, nil })
	if err != nil {
		return nil, err
	}
	if f.Go != nil {
		if v, ok := newer(f.Go.Version); ok {
			f.AddGoStmt(v)
			f.DropToolchainStmt()
		}
	}
	for _, r := range f.Replace { // a folder that is not there
		p := r.New.Path
		if !filepath.IsAbs(p) {
			p = filepath.Join(m.dir, p)
		}
		if _, err := os.Stat(filepath.Join(p, "go.mod")); r.New.Version == "" && err != nil {
			old := r.Old
			f.DropReplace(old.Path, old.Version)
			f.DropRequire(old.Path)
		}
	}
	for _, p := range without {
		f.DropRequire(p)
	}
	f.Cleanup()
	if src, err = f.Format(); err != nil {
		return nil, err
	}
	dir, err := copied(file, src, "go.sum")
	return &module{dir: m.dir, flags: []string{"-mod=mod", "-modfile=" + filepath.Join(dir, "go.mod")}, env: append([]string{"GOWORK=off"}, env...),
		temporary: dir, around: m.around, local: m.local}, err
}

// together is a workspace with a go.work of its own, for the case that one of its modules asks for a newer Go than the real one does.
func (m *module) together() (*module, error) {
	file := filepath.Join(m.dir, "go.work")
	src, err := os.ReadFile(file)
	if err != nil {
		return nil, err
	}
	any := func(_, v string) (string, error) { return v, nil }
	f, err := modfile.ParseWork(file, src, any)
	if err != nil {
		return nil, err
	}
	abs := func(p string) string {
		if filepath.IsAbs(p) {
			return p
		}
		return filepath.Join(m.dir, p)
	}
	most := "1.18"
	if f.Go != nil {
		most = f.Go.Version
	}
	for _, u := range slices.Clone(f.Use) {
		p := abs(u.Path)
		f.DropUse(u.Path)
		if src, err := os.ReadFile(filepath.Join(p, "go.mod")); err == nil {
			f.AddUse(p, "")
			if g, err := modfile.Parse("go.mod", src, any); err == nil && g.Go != nil && version.Compare("go"+g.Go.Version, "go"+most) > 0 {
				most = g.Go.Version
			}
		}
	}
	if v, ok := newer(most); ok {
		most = v
	}
	f.AddGoStmt(most)
	f.DropToolchainStmt()
	for _, r := range slices.Clone(f.Replace) {
		if r.New.Version == "" {
			old, to := r.Old, abs(r.New.Path)
			f.DropReplace(old.Path, old.Version)
			f.AddReplace(old.Path, old.Version, to, "")
		}
	}
	f.Cleanup()
	dir, err := copied(file, modfile.Format(f.Syntax), "go.work.sum")
	return &module{dir: m.dir, env: []string{"GOWORK=" + filepath.Join(dir, "go.work")}, temporary: dir, around: m.around, local: m.local}, err
}

// modules gives the folders of the modules of the repository. Those of a go.work are read together.
func (r *reader) modules() (dirs []string, work bool) {
	out, err := exec.Command("git", append([]string{"-C", r.root}, gitModules[1:]...)...).Output()
	if err != nil {
		out = nil
	}
	_, err = os.Stat(filepath.Join(r.root, "go.work"))
	work = err == nil
	var gone []Question
	for m := range strings.SplitSeq(string(out), "\x00") {
		if m == "" || strings.Contains("/"+m, "/testdata/") || strings.Contains("/"+m, "/vendor/") {
			continue
		}
		if _, err := os.Stat(filepath.Join(r.root, m)); err == nil {
			dirs = append(dirs, filepath.Join(r.root, filepath.Dir(m)))
		} else {
			gone = append(gone, Question{IsQuestion: QuestionFile, File: m}) // Git knows it, and it can come back
		}
	}
	if len(dirs) == 0 {
		dirs = []string{r.root}
	}
	r.list = append([]Question{goEnv, driver, {IsQuestion: QuestionCommand, Command: Command{Run: gitModules}}}, gone...)
	for _, f := range []string{"go.work", "go.work.sum"} {
		r.list = append(r.list, Question{IsQuestion: QuestionFile, File: f})
	}
	for _, d := range dirs {
		r.list = append(r.list, Question{IsQuestion: QuestionFile, File: r.rel(filepath.Join(d, "go.mod"))})
	}
	return
}

var gitModules = []string{"git", "ls-files", "-z", "-co", "--exclude-standard", "--", "go.mod", "**/go.mod"}

// walked adds what the list of units rests on: each folder that Go looks through, and each file of Go there that no unit has, since it can become one.
func (r *reader) walked(dirs []string) {
	has := map[string]bool{}
	for _, u := range r.units {
		for _, f := range u.files {
			has[f] = true
		}
	}
	var walk func(dir string)
	walk = func(dir string) {
		es, err := os.ReadDir(dir)
		if err != nil {
			return
		}
		r.list = append(r.list, Question{IsQuestion: QuestionFolder, Folder: folder(r.rel(dir))})
		for _, e := range es {
			name, file := e.Name(), filepath.Join(dir, e.Name())
			if !e.IsDir() {
				if strings.HasSuffix(name, ".go") && !has[file] {
					r.list = append(r.list, Question{IsQuestion: QuestionFile, File: r.rel(file)})
				}
				continue
			}
			if _, err := os.Stat(filepath.Join(file, "go.mod")); err == nil || name[0] == '.' || name[0] == '_' || name == "testdata" || name == "vendor" {
				continue
			}
			walk(file)
		}
	}
	for _, d := range dirs {
		walk(d)
	}
}

func folder(dir string) Folder { return Folder{dir, append([]string{"go.mod"}, built...)} }

// noSum: a package has no go.sum entry, so Go reads nothing of it, also if it is in the cache. Or it is for this reason that Go has no package.
func noSum(ps []*packages.Package, why string) (found error) {
	packages.Visit(ps, nil, func(p *packages.Package) {
		for _, e := range p.Errors {
			if found == nil && (strings.Contains(e.Msg, nothing) || strings.Contains(e.Msg, why)) {
				found = e
			}
		}
	})
	return
}

// again tries a module with a copy of its go.mod: with what is in the cache, then as Go does it by itself, and then without each requirement that Go cannot get.
func (r *reader) again(m *module, list func(*module, string) ([]*packages.Package, error), take func(*module, []*packages.Package) error) bool {
	var why error
	one := func(env, without, more []string) bool {
		c, err := m.repaired(append(slices.Clone(env), more...), without)
		if err != nil {
			why = nil
			return false
		}
		ps, err := list(c, "./...")
		unless := nothing
		if env != nil && without == nil {
			unless = "disabled by GOPROXY=off" // it can be that somebody has it
		}
		if err == nil {
			err = noSum(ps, unless)
		}
		if err == nil {
			err = take(c, ps)
		}
		if err == nil {
			return true
		}
		why = err
		return false
	}
	try := func(env, without []string) bool {
		if one(env, without, nil) {
			return true
		}
		// A go.mod with an old version starts no newer Go, also if a module behind it asks for one.
		if own := own(why); own != nil {
			old := why
			if one(env, without, own) {
				return true
			}
			if why == nil || strings.Contains(why.Error(), toolchain) { // this Go is not here
				why = old
			}
		}
		return false
	}
	if try(offline, nil) || try(nil, nil) {
		return true
	}
	var without []string
	for range 20 {
		if why == nil {
			return false
		}
		n := len(without)
		for _, x := range versioned.FindAllStringSubmatch(why.Error(), -1) {
			if !slices.Contains(without, x[1]) {
				without = append(without, x[1])
			}
		}
		if len(without) == n {
			return false
		}
		if try(offline, without) {
			return true
		}
	}
	return false
}

const nothing = "missing go.sum entry"

// toolchain is in what Go says when it cannot get another version of itself.
const toolchain = "toolchain"

var tooOld = regexp.MustCompile(`requires go >= (\d[\w.]*) \(running go `)

// own are the settings with which Go starts the version that built this reader, if Go says that it is too old and that one is not. Who forbids another version gets none.
func own(why error) []string {
	if why == nil {
		return nil
	}
	asks := tooOld.FindStringSubmatch(why.Error())
	if asks == nil {
		return nil
	}
	if _, beyond := newer(asks[1]); beyond || !version.IsValid(runtime.Version()) {
		return nil
	}
	if set, err := exec.Command("go", "env", "GOTOOLCHAIN").Output(); err != nil || strings.TrimSpace(string(set)) != "auto" {
		return nil
	}
	return []string{"GOTOOLCHAIN=" + runtime.Version() + "+auto"}
}

var versioned = regexp.MustCompile(`([\w.~/-]+)@v\d[\w.+-]*`)

// index names the packages of the project, and those of others that import one of these. No type is checked.
func (r *reader) index(through []string) ([]string, error) {
	r.units, r.folders, r.words, r.libraries = map[string]*unit{}, map[string]string{}, map[string]map[string]bool{}, map[string]*library{}
	dirs, work := r.modules()
	done := map[string]bool{}
	list := func(m *module, what string) ([]*packages.Package, error) {
		if m.temporary != "" {
			r.temporary = append(r.temporary, m)
		}
		c := m.config(packages.NeedFiles | packages.NeedCompiledGoFiles | packages.NeedImports | packages.NeedDeps | packages.NeedForTest)
		c.Tests = true
		return packages.Load(c, what)
	}
	take := func(m *module, ps []*packages.Package) error {
		if !r.packages(m, ps, through, dirs, done) { // Go has only errors for it, or the module has no package
			for _, p := range ps {
				for _, e := range p.Errors {
					return e
				}
			}
		}
		return nil
	}
	if work {
		m := r.module(r.root, true, dirs)
		ps, err := list(m, "work")
		if err == nil {
			err = take(m, ps)
		}
		if err != nil {
			if again, e := m.together(); e == nil {
				if ps, err = list(again, "work"); err == nil {
					err = take(again, ps)
				}
			}
		}
		if err != nil { // each module of the workspace
			done = map[string]bool{}
		}
	}
	for _, d := range dirs {
		if done[d] {
			continue
		}
		m := r.module(d, false, nil)
		ps, err := list(m, "./...")
		if err == nil && noSum(ps, nothing) == nil {
			if err = take(m, ps); err == nil {
				continue
			}
		}
		if again := r.again(m, list, take); again {
			continue
		}
		if err == nil { // better than nothing
			err = take(m, ps)
		}
		if err != nil {
			mod := r.rel(filepath.Join(d, "go.mod"))
			why, _, _ := strings.Cut(err.Error(), "; to add:\n") // what Go says next is a command, and often not the right one
			r.units[mod] = &unit{mod: m, module: []string{filepath.Join(d, "go.mod")}, failed: mod + " could not be loaded: " + strings.TrimSpace(why)}
		}
	}
	if len(r.units) == 0 {
		return nil, fmt.Errorf("no package is in %s", r.root) // to read nothing is no answer
	}
	for _, u := range r.units {
		slices.Sort(u.imports)
		for _, p := range slices.Compact(u.imports) {
			if r.units[p] == nil {
				u.libs = append(u.libs, p)
			}
		}
		u.imports = slices.DeleteFunc(u.imports, func(p string) bool { return r.units[p] == nil })
		slices.Sort(u.imports)
		u.imports = slices.Compact(u.imports)
	}
	for _, u := range sorted(r.units) {
		if r.units[u].failed != "" {
			files, paths := importsOf(r.units[u].mod.dir)
			for _, p := range paths {
				if q := r.units[p]; q != nil {
					q.unread, q.module = true, append(q.module, files...)
				}
			}
		}
	}
	r.units[libsUnit] = &unit{}
	r.walked(dirs)
	return sorted(r.units), nil
}

var byTool = regexp.MustCompile(`(?m)^// Code generated .* DO NOT EDIT\.$`)

// generated: a tool wrote this file, and it says so before its package, as Go asks for.
func generated(file string) bool {
	b, err := os.ReadFile(file)
	if err != nil {
		return true // it is read, and then it is known why not
	}
	head, _, _ := bytes.Cut(b, []byte("\npackage "))
	return byTool.Match(head)
}

func moduleDir(p *packages.Package) string {
	if p.Module == nil {
		return ""
	}
	return p.Module.Dir
}

func (r *reader) packages(m *module, ps []*packages.Package, through, dirs []string, done map[string]bool) (found bool) {
	speaks := &speaking{through: through, libs: map[string]*speaker{}}
	packages.Visit(ps, nil, func(p *packages.Package) {
		if slices.Contains(through, p.PkgPath) {
			r.library(m, p)
			return // the library itself is what the rules speak of
		}
		own := p.Module != nil && p.Module.Main
		if p.Module != nil && p.Module.Replace != nil && p.Module.Replace.Version == "" { // a folder of this computer: its code is here, and can change
			own = !slices.Contains(dirs, p.Module.Dir) // and if it is a module of the project, it is read as that
		} else if own {
			done[p.Module.Dir] = true
		} else if p.Module == nil && len(p.GoFiles) > 0 { // Go names no module for its own source, which can be the project
			s, err := filepath.Rel(r.root, p.GoFiles[0])
			own = err == nil && filepath.IsLocal(s)
		}
		if own {
			found = true
		}
		files := p.CompiledGoFiles
		if len(files) == 0 {
			files = p.GoFiles
		}
		for _, t := range through { // what a person wrote is a library like any other one
			own = own || p.Imports[t] != nil && slices.ContainsFunc(p.GoFiles, generated)
		}
		if !own && !slices.Contains(dirs, moduleDir(p)) {
			r.library(m, p)
		}
		if !own || len(files) == 0 || strings.HasSuffix(p.ID, ".test") {
			return
		}
		name := p.PkgPath
		if t := testsOf(p); t != "" {
			name = t + testUnit
			files = slices.DeleteFunc(slices.Clone(files), func(f string) bool { return !strings.HasSuffix(f, "_test.go") })
			if len(files) == 0 {
				return
			}
		}
		u := r.units[name]
		if u == nil {
			u = &unit{mod: m, speaks: speaks}
			r.units[name] = u
		}
		u.source = append(append(u.source, p.GoFiles...), p.OtherFiles...)
		u.source = append(u.source, p.IgnoredFiles...) // `leftOut` reads them
		if len(p.Errors) > 0 {                         // it can be a file that Go does not name, such as a test with the name of another package
			es, _ := os.ReadDir(filepath.Dir(files[0]))
			for _, e := range es {
				if strings.HasSuffix(e.Name(), ".go") {
					u.source = append(u.source, filepath.Join(filepath.Dir(files[0]), e.Name()))
				}
			}
		}
		if u.mod != m {
			// Two modules read it, and it can be in another folder for each. Two versions of a library count as one.
			if f := files[0]; filepath.Dir(f) != filepath.Dir(u.files[0]) && !slices.Contains(u.twice, f) && !strings.Contains(f+u.files[0], "/pkg/mod/") {
				u.twice = append(u.twice, f)
			}
			return
		}
		u.files = append(u.files, files...)
		for path, i := range p.Imports {
			u.imports = append(u.imports, i.PkgPath)
			speaks.speaks(i)
			if len(i.Errors) > 0 && len(i.GoFiles) == 0 {
				u.absent = append(u.absent, m.places(path)...)
				if p.Module != nil && strings.HasPrefix(path, p.Module.Path+"/") {
					u.absent = append(u.absent, filepath.Join(p.Module.Dir, strings.TrimPrefix(path, p.Module.Path)))
				}
			}
		}
		if t := testsOf(p); t != "" {
			u.imports = append(u.imports, t)
			if r.folders[t] == "" { // it can have only tests
				r.folders[t] = r.folderOf(p)
			}
		} else {
			r.folders[p.PkgPath] = r.folderOf(p)
		}
		if p.Module != nil {
			u.module = []string{p.Module.GoMod}
			if p.Module.Main && m.flags != nil { // its go.mod is the copy, which goes with this reader
				u.module = []string{filepath.Join(m.dir, "go.mod")}
			}
		}
	})
	return
}

// testsOf gives the package whose tests are in this version of a package, if it has any.
func testsOf(p *packages.Package) string {
	files := append(slices.Clone(p.GoFiles), p.CompiledGoFiles...)
	if p.ForTest == "" && len(files) > 0 && !slices.ContainsFunc(files, func(f string) bool { return !strings.HasSuffix(f, "_test.go") }) {
		return strings.TrimSuffix(p.PkgPath, "_test") // Go does not say it if something is wrong there
	}
	return p.ForTest
}

// settings are those of Go that can change what it finds. Another one, GOGCCFLAGS, has a new folder each time.
var settings = []string{"GOVERSION", "GOROOT", "GOMODCACHE", "GOFLAGS", "GOWORK", "GOOS", "GOARCH", "GOEXPERIMENT", "GOTOOLCHAIN", "GO111MODULE",
	"GO386", "GOAMD64", "GOARM", "GOARM64", "GOMIPS", "GOMIPS64", "GOPPC64", "GORISCV64", "GOWASM",
	"CGO_ENABLED", "CC", "CXX", "CGO_CFLAGS", "CGO_CPPFLAGS", "CGO_CXXFLAGS", "CGO_LDFLAGS", "PKG_CONFIG"}

var (
	goEnv  = Question{IsQuestion: QuestionCommand, Command: Command{Run: append([]string{"go", "env"}, settings...)}}
	driver = Question{IsQuestion: QuestionVariable, Variable: "GOPACKAGESDRIVER"}
)

// built has the ends of the files that Go makes a package of.
var built = []string{".go", ".c", ".cc", ".cpp", ".cxx", ".m", ".h", ".hh", ".hpp", ".hxx", ".f", ".F", ".for", ".f90", ".s", ".S", ".sx", ".swig", ".swigcxx", ".syso"}

// asked is what this unit rests on: the files of its packages, and of those that it imports, since their types are in its steps. What Go keeps in its cache
// and in GOROOT never changes for one version.
func (r *reader) asked(name string) []Question {
	out := []Question{goEnv, driver}
	files, seen := map[string]bool{}, map[string]bool{}
	folders := map[string]bool{}
	var add func(u string)
	add = func(name string) {
		u := r.units[name]
		if u == nil || seen[name] {
			return
		}
		seen[name] = true
		for _, f := range u.source {
			if strings.Contains(f, "/pkg/mod/") {
				continue // a version of a module never changes
			}
			s := r.rel(f) // whole, if it is outside of the repository
			files[s] = true
			folders[filepath.Dir(s)] = true
		}
		for _, m := range u.module {
			files[r.rel(m)] = true
			files[r.rel(filepath.Join(filepath.Dir(m), "go.sum"))] = true
			files[r.rel(filepath.Join(filepath.Dir(m), "vendor/modules.txt"))] = true
		}
		if u.mod != nil {
			for _, f := range u.mod.around {
				files[r.rel(f)] = true
			}
		}
		for _, i := range u.imports {
			add(i)
		}
		for _, d := range u.absent { // a package that is not there can come
			out = append(out, Question{IsQuestion: QuestionFolder, Folder: folder(r.rel(d))})
		}
	}
	add(name)
	for _, f := range []string{"go.work", "go.work.sum"} {
		files[f] = true
	}
	for _, d := range sorted(folders) {
		out = append(out, Question{IsQuestion: QuestionFolder, Folder: folder(d)})
	}
	for _, f := range sorted(files) {
		out = append(out, Question{IsQuestion: QuestionFile, File: f})
	}
	return out
}

// fromWord stands for the folders that this unit and all that it imports are in now, and for what the libraries there have that somebody can edit: their types are in its
// steps. No file of it has to change if one of them comes from another folder.
func (r *reader) fromWord(name string) string {
	h, seen := fnv.New64a(), map[string]bool{}
	var add func(name string)
	add = func(name string) {
		if seen[name] {
			return
		}
		seen[name] = true
		u := r.units[name]
		if l := r.libraries[name]; u == nil && l != nil {
			if len(l.edits) > 0 {
				fmt.Fprintln(h, name, l.edits, l.hash())
			}
			for _, p := range sorted(l.imports) {
				add(l.imports[p].PkgPath)
			}
		}
		if u == nil {
			return
		}
		folders := map[string]bool{}
		for _, f := range u.source {
			folders[filepath.Dir(f)] = true
		}
		if len(u.files) > 0 { // the one that is read, if two have this name
			fmt.Fprintln(h, filepath.Dir(u.files[0]))
		}
		fmt.Fprintln(h, name, sorted(folders))
		for _, i := range slices.Concat(u.imports, u.libs) {
			add(i)
		}
	}
	add(name)
	return fmt.Sprintf("from %x", h.Sum64())
}

func (r *reader) wordsOf(u string) map[string]bool {
	if w := r.words[u]; w != nil {
		return w
	}
	w := map[string]bool{}
	if u == libsUnit {
		w[r.libWord()] = true
	} else {
		w[r.fromWord(u)] = true
	}
	for _, name := range r.units[u].files {
		f, _ := parser.ParseFile(token.NewFileSet(), name, nil, parser.SkipObjectResolution|parser.ParseComments)
		if f == nil {
			continue
		}
		for _, l := range linknames([]*ast.File{f}) {
			for _, s := range []string{l.local, l.other} {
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
