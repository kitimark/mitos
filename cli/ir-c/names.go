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

// gaps says what this file does that nobody here can say.
func (w *writer) gaps() {
	m, all := w.m, Name{Unit: w.m.name}
	if m.failed != "" {
		w.unit.Gaps = append(w.unit.Gaps, Gap{Src: all, Why: "it does not compile: " + m.failed, At: m.name})
	}
	if m.asm {
		w.unit.Gaps = append(w.unit.Gaps, Gap{Src: all, Why: "assembly outside of a function", At: m.name})
	}
	for _, op := range sorted(m.odd) {
		w.unit.Gaps = append(w.unit.Gaps, Gap{Src: all, Why: "no rule for " + op, At: m.odd[op]})
	}
	// A function that nobody has can be in a file that does not compile.
	for _, n := range sorted(m.funcs) {
		if f := m.funcs[n]; !f.body && !strings.HasPrefix(n, "llvm.") && len(w.r.defs[n]) == 0 {
			for _, o := range w.r.failed {
				if o.words[lastName(n)] {
					w.unit.Needs = append(w.unit.Needs, n)
					break
				}
			}
		}
	}
}

// lastName gives the name itself from the one for the linker: `3foo3bar` has the length before each part.
func lastName(s string) string {
	if !strings.HasPrefix(s, "_Z") {
		return s
	}
	last := ""
	for i := 2; i < len(s); {
		n, j := 0, i
		for ; j < len(s) && s[j] >= '0' && s[j] <= '9' && n < len(s); j++ {
			n = n*10 + int(s[j]-'0')
		}
		if n > 0 && j+n <= len(s) {
			last, i = s[j:j+n], j+n
			if i < len(s) && (s[i] == 'E' || s[i] == 'I') || s[2] != 'N' {
				return last
			}
			continue
		}
		i++
	}
	return last
}
