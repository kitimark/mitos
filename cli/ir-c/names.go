package main

import (
	"path/filepath"
	"strconv"
	"strings"
)

// decl says what a person types for this function: the folder, and then the namespaces, the class and the name, with a dot between them.
func (w *writer) decl(f *fun) {
	n := w.m.info[f.dbg]
	if n.kind == "" || n.name == "" {
		return
	}
	file, last := w.r.path(w.m, n.file), n.line
	for _, x := range f.code {
		if l, _ := strconv.Atoi(w.m.lines[x.dbg]); l > last {
			last = l
		}
	}
	kind := "func"
	if k := w.m.info[n.scope].kind; k == "structure_type" || k == "union_type" {
		kind = "method"
	}
	w.unit.Decls = append(w.unit.Decls, Decl{Name: w.name, Shown: w.r.shown(w.m, f.dbg), File: file, First: n.line, Last: last, Kind: kind})
}

// path gives a file from the root of the project.
func (r *reader) path(m *module, id string) string {
	p := m.lines[id]
	if !filepath.IsAbs(p) {
		p = filepath.Join(m.dir, p)
	}
	if s, err := filepath.Rel(r.root, p); err == nil && !strings.HasPrefix(s, "..") {
		return s
	}
	return p
}

// shown gives the whole name. Two things with one name are told apart by their place.
func (r *reader) shown(m *module, id string) string {
	n := m.info[id]
	file := r.path(m, n.file)
	s := m.shown(id)
	if d := filepath.Dir(file); d != "." {
		s = d + "." + s
	}
	if r.places == nil {
		r.places = map[string]map[string]bool{}
		for _, m := range r.mods {
			for id, n := range m.info {
				if n.kind == "subprogram" && n.def {
					k := r.path(m, n.file)
					s := filepath.Dir(k) + "." + m.shown(id)
					if r.places[s] == nil {
						r.places[s] = map[string]bool{}
					}
					r.places[s][k+":"+strconv.Itoa(n.line)] = true
				}
			}
		}
	}
	if len(r.places[filepath.Dir(file)+"."+m.shown(id)]) > 1 {
		s += "@" + file + ":" + strconv.Itoa(n.line)
	}
	return s
}
