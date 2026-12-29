package main

import (
	"cmp"
	"go/parser"
	"go/token"
	"maps"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/mod/modfile"
	"golang.org/x/mod/module"
	"golang.org/x/mod/semver"
)

// A module that Go does not load whole, such as one without its go.sum or with a requirement that nobody can fetch.
//
// Its code is there, and most of what it imports is too. So it is loaded once more, with a go.mod that is made here and
// needs no network: each module that the real one leads to is replaced with the folder that has it, in this repository or
// in the cache of Go. A module is only taken if the real go.mod says exactly which version it is. What Go then reads is
// what it would read if the go.mod was repaired, and a package that does not compile has the holes from above.
//
// If an import is still not found, the code behind it can bring any two names together that the module can reach. Such
// a hole has only this end: see reachable.

// repository is what the go.mod files say, also of modules that Go does not load.
type repository struct {
	root, goroot, cache, version string
	mods                         map[string]*modfile.File // by the folder from the root, and nil if it cannot be read
	modules                      map[string][]string      // see reader
	hosts                        set                      // where the paths of modules start, such as `github.com`
}

// anyVersion keeps a go.mod readable whose version is a branch or belongs to another path. Nobody has such a version, and
// each other module that asks for one asks for a newer one.
func anyVersion(name, v string) (string, error) {
	_, major, _ := module.SplitPathVersion(name)
	if semver.IsValid(v) && module.CheckPathMajor(v, major) == nil {
		return v, nil
	}
	return cmp.Or(module.PathMajorPrefix(major), "v0") + ".0.0-0", nil
}

// goEnv asks Go for its settings. It does not take another version of Go for it, since the go.mod can ask for one that
// is not there.
func goEnv(dir string, names ...string) ([]string, error) {
	cmd := exec.Command("go", append([]string{"-C", dir, "env"}, names...)...)
	cmd.Env = append(os.Environ(), "GOTOOLCHAIN=local")
	out, err := cmd.Output()
	return strings.Split(string(out), "\n"), err
}

func readMod(file string) (*modfile.File, string) {
	src, err := os.ReadFile(file)
	if err != nil {
		return nil, ""
	}
	f, err := modfile.Parse(file, src, anyVersion)
	if err != nil || f.Module == nil {
		return nil, modfile.ModulePath(src)
	}
	return f, f.Module.Mod.Path
}

func newRepository(root string, mods []string) (*repository, error) {
	dirs, err := goEnv(root, "GOROOT", "GOMODCACHE", "GOVERSION")
	if err != nil {
		return nil, err
	}
	o := &repository{root: root, goroot: dirs[0], cache: dirs[1], version: dirs[2], mods: map[string]*modfile.File{}, modules: map[string][]string{}, hosts: set{}}
	for _, m := range mods {
		f, name := readMod(filepath.Join(root, m))
		o.mods[path.Dir(m)] = f
		if name != "" {
			o.modules[name] = append(o.modules[name], path.Dir(m))
			o.host(name)
		}
		if f != nil {
			for _, q := range f.Require {
				o.host(q.Mod.Path)
			}
			for _, q := range f.Replace {
				o.host(q.Old.Path)
			}
		}
		// It has the modules too that a go.mod of an old version does not list.
		sums, _ := os.ReadFile(filepath.Join(root, path.Dir(m), "go.sum"))
		for l := range strings.Lines(string(sums)) {
			o.host(l)
		}
	}
	return o, nil
}

func (o *repository) host(name string) {
	if fs := strings.FieldsFunc(name, func(c rune) bool { return c == '/' || c == ' ' || c == '\n' }); len(fs) > 0 {
		o.hosts[fs[0]] = true
	}
}

// inside gives a folder from the root, if it is in this repository.
func (o *repository) inside(dir string) (string, bool) {
	rel, err := filepath.Rel(o.root, dir)
	return filepath.ToSlash(rel), err == nil && rel != ".." && !strings.HasPrefix(rel, ".."+string(filepath.Separator))
}

// cachedAt gives the go.mod and the folder of a module in the cache of Go.
func (o *repository) cachedAt(m module.Version) (file, dir string) {
	name, err1 := module.EscapePath(m.Path)
	v, err2 := module.EscapeVersion(m.Version)
	if err1 != nil || err2 != nil {
		return "", ""
	}
	return filepath.Join(o.cache, "cache", "download", name, "@v", v+".mod"), filepath.Join(o.cache, name+"@"+v)
}

// imports gives what the files of a module write as imports, also those that a build tag leaves out. It is false if one
// of them cannot be parsed.
func (o *repository) imports(dir string) ([]string, bool) {
	all, known := set{}, true
	at := filepath.Join(o.root, dir)
	err := filepath.WalkDir(at, func(file string, e os.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if e.IsDir() {
			rel, _ := o.inside(file)
			if _, other := o.mods[rel]; file != at && (other || e.Name() == "testdata" || e.Name()[0] == '.' || e.Name()[0] == '_') {
				return filepath.SkipDir
			}
			return nil
		}
		if !strings.HasSuffix(file, ".go") || strings.HasSuffix(file, "_test.go") {
			return nil
		}
		f, err := parser.ParseFile(token.NewFileSet(), file, nil, parser.ImportsOnly)
		if err != nil {
			known = false
		}
		if f != nil {
			for _, i := range f.Imports {
				if name, err := strconv.Unquote(i.Path.Value); err == nil {
					all[name] = true
				}
			}
		}
		return nil
	})
	return slices.Sorted(maps.Keys(all)), known && err == nil
}
