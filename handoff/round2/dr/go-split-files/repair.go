package main

import (
	"go/version"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"golang.org/x/mod/modfile"
	"golang.org/x/mod/module"
	"golang.org/x/mod/semver"
)

// repair is what is known about a module that Go does not load whole.
type repair struct {
	name    string            // empty if its go.mod cannot be read
	version string            // of Go
	folders map[string]string // where each module is that is surely the one that Go would take
	near    set               // the folders of modules of this repository that it can lead to
	known   bool              // near has all of them
}

// repair reads the go.mod of a module and the go.work that it is in.
func (o *repository) repair(dir string) repair {
	at := filepath.Join(o.root, dir)
	p := repair{folders: map[string]string{}, near: set{dir: true}, known: true}
	mod, name := readMod(filepath.Join(at, "go.mod"))
	if mod == nil {
		p.known = false
		return p
	}
	p.name = name
	lines, err := goEnv(at, "GOWORK", "GOFLAGS")
	if err != nil || strings.Contains(lines[1], "-modfile") {
		p.known = false
		return p
	}
	if mod.Go != nil {
		p.version = mod.Go.Version
	}
	type replace struct {
		*modfile.Replace
		from string // the folder of its file
	}
	mains, replaces := map[string]*modfile.File{at: mod}, []replace{}
	vendored := []string{at}
	if file := lines[0]; file != "" && file != "off" {
		src, err := os.ReadFile(file)
		if err != nil {
			p.known = false
			return p
		}
		work, err := modfile.ParseWork(file, src, anyVersion)
		if err != nil {
			p.known = false
			return p
		}
		in, uses := false, map[string]*modfile.File{}
		for _, u := range work.Use {
			d := filepath.FromSlash(u.Path)
			if !filepath.IsAbs(d) {
				d = filepath.Join(filepath.Dir(file), d)
			}
			in = in || d == at
			uses[d], _ = readMod(filepath.Join(d, "go.mod"))
			if rel, ok := o.inside(d); ok {
				p.near[rel] = true
			}
		}
		for _, q := range work.Replace {
			replaces = append(replaces, replace{q, filepath.Dir(file)})
		}
		if in {
			mains = uses
			vendored = append(vendored, filepath.Dir(file))
		} else {
			replaces = nil // Go only takes this module without the go.work
		}
	}

	// The version of each module. Go 1.17 is the first that writes down each one that is needed.
	exact, needs, skip := true, map[string]string{}, map[module.Version]bool{}
	double := set{} // paths with more than one folder
	put := func(name, dir string) {
		if d, ok := p.folders[name]; ok && d != dir {
			double[name] = true
		}
		p.folders[name] = dir
	}
	for d, m := range mains {
		if m == nil || m.Go == nil || version.Compare("go"+m.Go.Version, "go1.17") < 0 {
			exact = false
		}
		if m == nil {
			continue
		}
		if d != at {
			put(m.Module.Mod.Path, d)
		}
		for _, q := range m.Require {
			if v, ok := needs[q.Mod.Path]; !ok || semver.Compare(q.Mod.Version, v) > 0 {
				needs[q.Mod.Path] = q.Mod.Version
			}
		}
		for _, q := range m.Exclude {
			skip[q.Mod] = true
		}
		for _, q := range m.Replace {
			// A line of the go.work comes before this one.
			if !slices.ContainsFunc(replaces, func(w replace) bool { return w.Old.Path == q.Old.Path && !slices.Contains(m.Replace, w.Replace) }) {
				replaces = append(replaces, replace{q, d})
			}
		}
	}
	other := map[string]module.Version{} // what is replaced with a module that is not in a folder
	for _, q := range replaces {
		if q.New.Version == "" {
			d := filepath.FromSlash(q.New.Path)
			if !filepath.IsAbs(d) {
				d = filepath.Join(q.from, d)
			}
			if rel, ok := o.inside(d); ok {
				p.near[rel] = true
				if !slices.Contains(o.modules[q.Old.Path], rel) {
					o.modules[q.Old.Path] = append(o.modules[q.Old.Path], rel) // also if nothing is there
				}
			}
			if q.Old.Version == "" || q.Old.Version == needs[q.Old.Path] {
				put(q.Old.Path, d)
			}
		} else if q.Old.Version == "" || q.Old.Version == needs[q.Old.Path] {
			other[q.Old.Path] = q.New
		}
	}
	for name := range double {
		delete(p.folders, name)
	}

	// A module whose go.mod asks for more than is written down shows that the versions are not the last word.
	cached := map[string]string{}
	for name, v := range needs {
		if _, ok := p.folders[name]; ok || double[name] {
			continue
		}
		m := module.Version{Path: name, Version: v}
		if r, ok := other[name]; ok {
			m = r
		}
		file, folder := o.cachedAt(m)
		dep, _ := readMod(file)
		if dep == nil {
			continue // Nobody has fetched it. What is written down stays the best word.
		}
		for _, q := range dep.Require {
			if have, ok := needs[q.Mod.Path]; ok && !skip[q.Mod] && semver.Compare(q.Mod.Version, have) > 0 {
				exact = false
			}
		}
		cached[name] = folder
	}
	for name, d := range p.folders {
		if dep, _ := readMod(filepath.Join(d, "go.mod")); dep != nil {
			for _, q := range dep.Require {
				if have, ok := needs[q.Mod.Path]; ok && !skip[q.Mod] && p.folders[q.Mod.Path] == "" && semver.Compare(q.Mod.Version, have) > 0 {
					exact = false
				}
			}
		}
		if s, err := os.Stat(d); err != nil || !s.IsDir() {
			delete(p.folders, name)
		}
	}
	if exact {
		for name, d := range cached {
			if s, err := os.Stat(d); err == nil && s.IsDir() {
				p.folders[name] = d
			}
		}
	}
	for _, d := range vendored {
		if _, err := os.Stat(filepath.Join(d, "vendor", "modules.txt")); err == nil {
			// Go reads copies then, which have names of their own.
			p.folders = map[string]string{}
			if rel, ok := o.inside(filepath.Join(d, "vendor")); ok {
				p.near[rel] = true
			}
		}
	}
	return p
}

// looks says whether Go looks for a package in a folder of this repository.
func (p repair) looks(o *repository, name string) bool {
	in := func(m string) bool { return m != "" && strings.HasPrefix(name+"/", m+"/") }
	for m, d := range p.folders {
		if _, ok := o.inside(d); ok && in(m) {
			return true
		}
	}
	return in(p.name)
}
