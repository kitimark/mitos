package main

import (
	"go/types"
	"os"
	"path/filepath"

	"golang.org/x/mod/modfile"
	"golang.org/x/tools/go/packages"
)

// workspace has the packages of the modules that the go.work at the root uses. They have the same libraries, so these are loaded once and not
// once for each module.
type workspace struct {
	tried    bool
	broken   bool                           // some package of them does not compile
	pkgs     map[string][]*packages.Package // by the folder of the module, from the root
	asks     map[*types.Package][]ask       // of each library, once for all modules: see readAsks
	mentions mentions                       // by all files that were read, for the same reason
}

// fromWorkspace gives the packages of a module, if the go.work at the root uses it and Go can load all that it uses.
func (r *reader) fromWorkspace(dir string, with packages.Config) ([]*packages.Package, bool) {
	if with.Overlay != nil || r.withTests {
		return nil, false // It has a go.mod of its own then. And with tests there are more versions of a package, which each module reads by itself.
	}
	if !r.work.tried {
		r.work.tried = true
		r.work.load(r, with)
	}
	pkgs, ok := r.work.pkgs[dir]
	return pkgs, ok
}

func (w *workspace) load(r *reader, with packages.Config) {
	file := filepath.Join(r.root, "go.work")
	if at, err := goEnv(r.root, "GOWORK"); err != nil || at[0] != file {
		return
	}
	src, _ := os.ReadFile(file)
	f, err := modfile.ParseWork(file, src, nil)
	if err != nil || len(f.Use) < 2 {
		return
	}
	var all []string
	for _, u := range f.Use {
		all = append(all, filepath.Join(placeOf(r.root, u.Path), "..."))
	}
	with.Dir = r.root
	roots, err := packages.Load(&with, all...)
	if err != nil {
		return // Each module is loaded alone then, and says itself what is wrong.
	}
	pkgs := map[string][]*packages.Package{}
	for _, p := range roots {
		if p.Module == nil {
			return
		}
		rel, err := filepath.Rel(r.root, p.Module.Dir)
		if err != nil {
			return
		}
		pkgs[filepath.ToSlash(rel)] = append(pkgs[filepath.ToSlash(rel)], p)
	}
	packages.Visit(roots, nil, func(p *packages.Package) { w.broken = w.broken || len(p.Errors) > 0 })
	w.pkgs, w.asks = pkgs, map[*types.Package][]ask{}
}
