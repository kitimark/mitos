package main

import (
	"maps"
	"os"
	"path"
	"path/filepath"
	"slices"
	"strings"
)

// reachable gives the start of each name that code of a module can lead to, or nil if that is not known.
//
// A name of this repository starts with a folder, and only a line `replace` or a go.work leads Go to a folder. That holds
// for code from outside too: if it imports a module of this repository in another way, Go reads a copy from the cache,
// and its names start with the path. A module that is only required counts as well, since the line can be what is missing.
func (o *repository) reachable(p repair, imports []string) []string {
	if !p.known {
		return nil
	}
	near, todo := maps.Clone(p.near), slices.Sorted(maps.Keys(p.near))
	add := func(name string) {
		for _, d := range o.modules[name] {
			if !near[d] {
				near[d] = true
				todo = append(todo, d)
			}
		}
	}
	for _, i := range imports {
		for m := range o.modules {
			if i == m || strings.HasPrefix(i, m+"/") {
				add(m)
			}
		}
	}
	all := []string{"error", "any", "given"}
	for len(todo) > 0 {
		d := todo[0]
		todo = todo[1:]
		m, isModule := o.mods[d]
		if isModule && m == nil {
			return nil
		}
		if m != nil {
			for _, q := range m.Require {
				add(q.Mod.Path)
			}
		}
		all = append(all, o.tops(d)...)
	}
	hosts := maps.Clone(o.hosts)
	for _, i := range imports {
		hosts[strings.Split(i, "/")[0]] = true
	}
	all = slices.AppendSeq(all, maps.Keys(hosts))
	for _, d := range []string{"", "internal"} { // the standard library
		es, err := os.ReadDir(filepath.Join(o.goroot, "src", d))
		if err != nil {
			return nil
		}
		for _, e := range es {
			if e.IsDir() && !slices.Contains([]string{"internal", "cmd", "vendor", "testdata"}, e.Name()) {
				all = append(all, path.Join(d, e.Name()))
			}
		}
	}
	return all
}

// tops gives the start of each name of a module, by its folder. A module inside of it is another one.
func (o *repository) tops(dir string) []string {
	at := filepath.Join(o.root, dir)
	es, err := os.ReadDir(at)
	if err != nil {
		return []string{dir}
	}
	var all []string
	for _, e := range es {
		if _, other := o.mods[path.Join(dir, e.Name())]; e.IsDir() && !other {
			all = append(all, path.Join(dir, e.Name()))
		} else if dir != "." && strings.HasSuffix(e.Name(), ".go") {
			return []string{dir}
		}
	}
	if dir == "." {
		for name, ds := range o.modules {
			if slices.Contains(ds, dir) {
				all = append(all, path.Base(name))
			}
		}
	}
	return all
}
