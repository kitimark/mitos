package main

import (
	"fmt"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
)

// What the source declares, and which declaration names which other one. The compiler says it in the debug information. It says nothing of a macro and of the
// use of a constant of an enum, so words.go looks for these.

// path gives a file from the root of the project.
func (r *reader) path(m *module, id string) string { return r.rel(m.at_(m.lines[id])) }

func (m *module) at_(p string) string {
	if p != "" && !filepath.IsAbs(p) {
		p = filepath.Join(m.dir, p)
	}
	return p
}

func (r *reader) rel(p string) string {
	if s, err := filepath.Rel(r.root, p); err == nil && !strings.HasPrefix(s, "..") {
		return s
	}
	return filepath.Clean(p)
}

// own says that this file is one of the project.
func own(file string) bool { return file != "" && file != "." && !filepath.IsAbs(file) }

func inFolder(file, s string) string {
	if d := filepath.Dir(file); d != "." && own(file) {
		return d + "." + s
	}
	return s
}

// place is where something is declared.
func place(file string, line int) string { return file + ":" + strconv.Itoa(line) }

// shown gives the whole name: the folder, and then the namespaces, the class and the name, with a dot between them. Two things with one name are told apart by
// their place.
func (r *reader) shown(m *module, id string) string {
	n := m.info[id]
	file := r.path(m, n.file)
	s := inFolder(file, m.shown(id))
	r.place_()
	if len(r.places[n.sort()+s]) > 1 {
		s += "@" + place(file, n.line)
	}
	return s
}

// place_ says where each name is declared.
func (r *reader) place_() {
	if r.places == nil {
		r.places = map[string]map[string]bool{}
		for _, m := range r.mods {
			m.index()
			for id, n := range m.info {
				if n.kind == "subprogram" && n.def || n.type_() && n.line > 0 && m.shown(id) != "" {
					f := r.path(m, n.file)
					s := n.sort() + inFolder(f, m.shown(id))
					if r.places[s] == nil {
						r.places[s] = map[string]bool{}
					}
					r.places[s][place(f, n.line)] = true
				}
			}
		}
	}
}

func (n note) type_() bool {
	return n.kind == "structure_type" || n.kind == "union_type" || n.kind == "enumeration_type" || n.kind == "typedef"
}
func (n note) sort() string {
	if n.type_() {
		return "type "
	}
	return ""
}

type namer struct {
	w    *writer
	done map[Ref]bool
	out  map[string]bool
}

func (x *namer) ref(from, to Name, how, at string) {
	if x.w.r.first {
		x.w.r.tell(from, to, at)
		return
	}
	if r := (Ref{from, to, how, at}); from.Text != "" && to.Text != "" && from != to && !x.done[r] {
		x.done[r] = true
		x.w.unit.Refs = append(x.w.unit.Refs, r)
	}
}

// tell keeps that the compiler explains a word at a line of a function.
func (r *reader) tell(from, to Name, at string) {
	w := to.Text
	if t, ok := strings.CutPrefix(w, "type "); ok {
		t, field, _ := strings.Cut(t, "@")
		_, field, _ = strings.Cut(field[strings.LastIndexByte(field, ':')+1:], ".")
		if w = lastPart(t); field != "" {
			w = lastPart(field)
		}
	} else {
		w = lastName(w[strings.LastIndexByte(w, '/')+1:])
	}
	i := strings.LastIndexByte(at, ':')
	line, _ := strconv.Atoi(at[i+1:])
	if r.told == nil {
		r.told = map[string][]int{}
	}
	k := from.Text + " " + w
	if !slices.Contains(r.told[k], line) {
		r.told[k] = append(r.told[k], line)
	}
}

// type_ gives the name of a type, and nothing for one without a name or of a library.
func (r *reader) type_(m *module, id string) (Name, note) {
	for range 20 {
		n := m.info[id]
		switch n.kind {
		case "typedef":
			if b := m.info[n.base]; b.type_() && b.name == "" { // it gives the name
				return r.typeAt(m, n.base)
			}
			return r.typeAt(m, id)
		case "structure_type", "union_type", "enumeration_type":
			return r.typeAt(m, id)
		case "":
			return Name{}, n
		}
		id = n.base
	}
	return Name{}, note{}
}

func (r *reader) typeAt(m *module, id string) (Name, note) {
	n := m.info[id]
	f := r.path(m, n.file)
	s := m.shown(id)
	if !own(f) || s == "" {
		return Name{}, n
	}
	return Name{"", "type " + s, "type " + inFolder(f, s) + "@" + place(f, n.line)}, n
}

func (r *reader) field(t Name, path string) Name { return Name{"", t.Word, t.Text + "." + path} }

// declare says what is declared in this file, and in the headers that no file before it has.
func (w *writer) declare() {
	r, m := w.r, w.m
	m.index()
	w.unit.Asked, w.unit.Rests = r.asked(m.name), []string{r.around(), w.objects()}
	for _, id := range sorted(m.info) {
		n := m.info[id]
		switch {
		case n.kind == "variable" && n.def && n.name != "":
			f := r.path(m, n.file)
			if g := m.vars[id]; own(f) && g != "" {
				if s := w.symbol(g)[0]; s.Unit == m.name {
					w.unit.Decls = append(w.unit.Decls, Decl{Name: s, Shown: inFolder(f, m.shown(id)), File: f, First: n.line, Last: n.line, Kind: "var"})
					if t, _ := r.type_(m, n.base); t.Text != "" {
						w.names.ref(s, t, "type", place(f, n.line))
					}
				}
			}
		case n.type_() && n.line > 0:
			t, _ := r.typeAt(m, id)
			if n.kind == "typedef" {
				if b := m.info[n.base]; b.type_() && b.name == "" {
					continue
				}
			} else if m.info[n.base].list == nil && !n.full {
				continue // only its name is said here
			}
			if t.Text == "" || r.owner["type "+t.Text] != m.name || !w.once("declare "+t.Text) {
				continue
			}
			f := r.path(m, n.file)
			shown, last := r.shown(m, id), n.line
			if n.kind == "typedef" {
				if u, _ := r.type_(m, n.base); u.Text != "" {
					w.names.ref(t, u, "type", place(f, n.line))
				}
			} else {
				last = w.fields(t, shown, "", m.info[n.base].list, last)
				w.stands(id)
			}
			w.unit.Decls = append(w.unit.Decls, Decl{Name: t, Shown: shown, File: f, First: n.line, Last: last, Kind: "type"})
		}
	}
}

// fields declares the fields of a struct. One without a name gives its fields to the struct around it.
func (w *writer) fields(t Name, shown, path string, list []string, last int) int {
	m, r := w.m, w.r
	for _, id := range list {
		n := m.info[id]
		f := r.path(m, n.file)
		if n.kind == "inheritance" {
			if u, _ := r.type_(m, n.base); u.Text != "" {
				w.names.ref(t, u, "type", strings.TrimPrefix(t.Text[strings.LastIndexByte(t.Text, '@')+1:], "@"))
			}
			continue
		}
		if n.kind == "enumerator" && n.name != "" && path == "" {
			w.unit.Decls = append(w.unit.Decls, Decl{Name: r.field(t, n.name), Shown: shown + "." + n.name, File: "", Kind: "const"})
			continue
		}
		if n.kind != "member" && n.kind != "variable" {
			continue
		}
		last = max(last, n.line)
		b := m.info[n.base]
		inner := (b.kind == "structure_type" || b.kind == "union_type") && b.name == ""
		p := strings.TrimPrefix(path+"."+n.name, ".")
		if n.name != "" && !strings.HasPrefix(n.name, "_vptr$") {
			w.unit.Decls = append(w.unit.Decls, Decl{Name: r.field(t, p), Shown: shown + "." + p, File: f, First: n.line, Last: n.line, Kind: "field"})
			if u, _ := r.type_(m, n.base); u.Text != "" {
				w.names.ref(t, u, "type", place(f, n.line))
			}
		} else {
			p = path
		}
		if inner {
			last = w.fields(t, shown, p, m.info[b.base].list, last)
		}
	}
	return last
}

// way gives the fields that lead to a place in a struct, as far as they have no type of their own.
func (w *writer) way(id string, off int) []Name {
	m := w.m
	id, n := m.strip(id)
	for n.kind == "array_type" {
		id, n = m.strip(n.base)
	}
	t, _ := w.r.typeAt(m, id)
	if b := m.bare[id]; n.name == "" && b != "" { // a typedef gives the name
		t, _ = w.r.typeAt(m, id)
	}
	if t.Text == "" {
		return nil
	}
	var out []Name
	var in func(list []string, off int, path string, deep int)
	in = func(list []string, off int, path string, deep int) {
		for _, f := range list {
			b := m.info[f]
			if b.kind != "member" || off < b.off || off >= b.off+max(b.size, 1) || deep > 8 {
				continue
			}
			p := path
			if b.name != "" {
				p = strings.TrimPrefix(path+"."+b.name, ".")
				out = append(out, w.r.field(t, p))
			}
			e := m.info[b.base]
			o := off - b.off
			for e.kind == "array_type" {
				x, y := m.strip(e.base)
				if y.size > 0 {
					o %= y.size
				}
				e = m.info[x]
			}
			if (e.kind == "structure_type" || e.kind == "union_type") && e.name == "" {
				in(m.info[e.base].list, o, p, deep+1)
			}
		}
	}
	in(m.info[n.base].list, off, "", 0)
	return out
}

// stands says which virtual method of a class can stand for which one of a class above it. One without code is declared here.
func (w *writer) stands(id string) {
	r, m := w.r, w.m
	for _, e := range m.info[m.info[id].base].list {
		f := m.info[e]
		if f.kind != "subprogram" || f.virtual < 0 || f.link == "" {
			continue
		}
		s, file := w.symbol(f.link)[0], r.path(m, f.file)
		if r.codeless(f) && own(file) && !w.names.out[s.Text] {
			w.names.out[s.Text] = true
			if c := m.info[id].id; c != "" && len(m.above(id, f, 0)) == 0 { // who calls it gets to what an object has there
				slot := fmt.Sprintf("%s+%d", c, 8*f.virtual)
				w.unit.Fns = append(w.unit.Fns, Fn{Name: s, Line: place(file, f.line)})
				w.call(Call{Site: Name{m.name, s.Text, place(file, f.line)}, Callee: Callee{IsCallee: CalleeMethod, Method: Method{vptr(c), Name{"", slot, slot}}}})
			}
			w.unit.Decls = append(w.unit.Decls, Decl{Name: s, Shown: r.spoken(f.link), File: file, First: f.line, Last: f.line, Kind: "method"})
		}
		for _, b := range m.above(id, f, 0) {
			w.names.ref(w.symbol(b)[0], s, "can-be", place(file, f.line))
		}
	}
}

// above gives the methods that this one of a class takes the place of, in the nearest class of each line above.
func (m *module) above(id string, f note, deep int) (out []string) {
	for _, e := range m.info[m.info[id].base].list {
		b := m.info[e]
		if b.kind != "inheritance" || deep > 20 {
			continue
		}
		up, _ := m.strip(b.base)
		found := false
		for _, e := range m.info[m.info[up].base].list {
			g := m.info[e]
			if g.kind == "subprogram" && g.virtual >= 0 && g.link != "" && (g.name == f.name && m.takes(g) == m.takes(f) || g.name[0] == '~' && f.name[0] == '~') {
				out, found = append(out, g.link), true
			}
		}
		if !found {
			out = append(out, m.above(up, f, deep+1)...)
		}
	}
	return out
}

// takes says the types of the arguments of a method, without the object.
func (m *module) takes(f note) string {
	s := ""
	if l := m.info[m.info[f.base].base].list; len(l) > 2 {
		for _, t := range l[2:] {
			s += m.canon(t, 0) + " "
		}
	}
	return s
}

// spoken gives the name for a person of a function that has no code here. A virtual method of the project has its folder too.
func (r *reader) spoken(link string) string {
	if r.bodiless == nil {
		r.bodiless = map[string]string{}
		for _, u := range sorted(r.mods) {
			m := r.mods[u]
			for _, id := range m.notes() {
				f := m.info[id]
				if f.kind == "subprogram" && f.virtual >= 0 && f.link != "" && r.bodiless[f.link] == "" {
					if p := r.path(m, f.file); own(p) {
						r.bodiless[f.link] = inFolder(p, m.shown(id))
					}
				}
			}
		}
	}
	if s := r.bodiless[link]; s != "" {
		return s
	}
	return readable(link)
}

// decl declares a function and says what its code names.
func (w *writer) decl(f *fun) {
	r, m := w.r, w.m
	n := m.info[f.dbg]
	if n.kind == "" || n.name == "" {
		return
	}
	file, last := r.path(m, n.file), max(n.line, m.last(f))
	kind := "func"
	if k := m.info[n.scope].kind; k == "structure_type" || k == "union_type" {
		kind = "method"
	}
	if m.around(f) != "" {
		kind = "inner"
	}
	d := Decl{Name: w.name, Shown: r.shown(m, f.dbg), File: file, First: n.line, Last: last, Kind: kind, Outside: w.anyone(f) && f.name != "main"}
	if !own(file) { // of a header of a library: its file and no lines. A name without a file could be in any group
		d.First, d.Last = 0, 0
		w.unit.Decls = append(w.unit.Decls, d)
		return
	}
	w.unit.Decls = append(w.unit.Decls, d)
	x, here, from := w.names, place(file, n.line), w.name
	if o := m.around(f); o != "" { // what a lambda names is named by the function that it is in
		from = w.symbol(o)[0]
	}
	for _, t := range m.info[m.info[n.base].base].list {
		if t, _ := r.type_(m, t); t.Text != "" {
			x.ref(from, t, "type", here)
		}
	}
	for _, v := range f.slots {
		if l := m.info[v]; l.line > 0 {
			if t, _ := r.type_(m, l.base); t.Text != "" {
				x.ref(from, t, "type", place(file, l.line))
			}
		}
	}
	for i := range f.code {
		c := &f.code[i]
		at := here
		if l := m.spots[c.dbg].line; l != "" {
			at = r.fileAt(m, c.dbg, file) + ":" + l
		}
		var see func(v value)
		see = func(v value) {
			if v.kind == 'g' && !strings.HasPrefix(v.name, "llvm.") {
				s := w.symbol(v.name)[0]
				if w.isFun(v.name) {
					x.ref(from, s, "uses", at)
					if s.Unit == "" && x.out[s.Text] == false {
						x.out[s.Text] = true
						w.unit.Decls = append(w.unit.Decls, Decl{Name: s, Shown: r.spoken(s.Text), Kind: "func"})
					}
				} else if g := m.globals[v.name]; g != nil && g.dbg != "" || s.Unit != "" && s.Unit != m.name {
					x.ref(from, s, "uses", at)
				}
			}
			for _, s := range v.sub {
				see(s)
			}
		}
		for _, a := range c.args {
			see(a)
		}
		if c.op == "call" {
			see(c.fn)
			if v := m.virtuals(f)[c.fn.name]; c.fn.kind == 'r' && v.slot != "" {
				if s := m.declared(v.slot); s != "" {
					if !x.out[v.slot] { // what is called there, for a person
						x.out[v.slot] = true
						w.unit.Decls = append(w.unit.Decls, Decl{Name: Name{"", v.slot, v.slot}, Shown: r.spoken(s), Kind: "method"})
					}
					x.ref(from, w.symbol(s)[0], "uses", at)
				}
			}
		}
		if c.op == "getelementptr" && c.src.kind == 's' && len(c.args) > 2 {
			a := w.addr(value{kind: 'r', name: c.out})
			if a.key != "" {
				i := strings.LastIndexByte(a.key, '@')
				o, _ := strconv.Atoi(a.key[i+1:])
				if ids := m.structs[strings.ReplaceAll(a.key[:i], "> >", ">>")]; len(ids) > 0 {
					for _, t := range w.way(ids[0], o) {
						x.ref(from, t, "uses", at)
					}
				}
			} else if a.root != nil && a.root.note != "" && !a.whole {
				for _, t := range w.way(a.root.note, a.off) {
					x.ref(from, t, "uses", at)
				}
			}
		}
	}
}

// around gives the function that a lambda is written in, and nothing for another function.
func (m *module) around(f *fun) string {
	n := m.info[f.dbg]
	if n.name != "operator()" || m.info[n.scope].name != "" || m.info[n.scope].kind != "structure_type" {
		return ""
	}
	if m.coded == nil {
		m.coded = map[string]string{}
		for s, g := range m.funcs {
			m.coded[g.dbg] = s
		}
	}
	for k, deep := m.info[n.scope].scope, 0; k != "" && deep < 20; k, deep = m.info[k].scope, deep+1 {
		if s := m.coded[k]; s != "" {
			if o := m.around(m.funcs[s]); o != "" {
				return o
			}
			return s
		}
	}
	return ""
}

// declared gives the method that a class declares at a place of its table.
func (m *module) declared(slot string) string {
	c, n, ok := strings.Cut(slot, "+")
	if m.methods == nil {
		m.methods = map[string]string{}
		for _, id := range m.notes() {
			t := m.info[id]
			if t.kind == "structure_type" && t.id != "" {
				for _, f := range m.info[t.base].list {
					if f := m.info[f]; f.kind == "subprogram" && f.virtual >= 0 && f.link != "" {
						m.methods[fmt.Sprintf("%s+%d", t.id, 8*f.virtual)] = f.link
					}
				}
			}
		}
	}
	if s := m.methods[slot]; s != "" || !ok {
		return s
	}
	for _, id := range m.notes() { // a base declares it
		t := m.info[id]
		if t.id == c && t.kind == "structure_type" {
			for _, f := range m.info[t.base].list {
				if f := m.info[f]; f.kind == "inheritance" {
					if _, b := m.strip(f.base); b.id != "" && f.off == 0 {
						if s := m.declared(b.id + "+" + n); s != "" {
							return s
						}
					}
				}
			}
		}
	}
	return ""
}

// gaps says what this file does that nobody here can say.
func (w *writer) gaps() {
	m, all := w.m, Name{Unit: w.m.name}
	gap := func(why, at string) { w.unit.Gaps = append(w.unit.Gaps, Gap{Src: all, Why: why, At: at}) }
	if m.failed != "" {
		why := "it does not compile: " + m.failed
		if m.failed == noHeaders {
			why = noHeaders
		} else if strings.Contains(m.failed, "file not found") {
			why += ". If the build of the project makes this file, build it once"
		} else if w.r.guess != "" {
			why += ". " + w.r.guess
		}
		gap(why, m.name+":1")
		// Assembly and dlsym get to a symbol that C has no word for, such as `main.run` of Go, and its words stand in the text (Cli/Found.lean, `forC`).
		for _, s := range []string{"asm", "__asm", "__asm__", "dlsym"} {
			if m.words[s] {
				var to []Name
				for _, w := range sorted(m.words) {
					if to = append(to, Name{Word: w}); len(to) > 3000 {
						to = nil // anything
						break
					}
				}
				w.unit.Gaps = append(w.unit.Gaps, Gap{Src: all, Dst: to, Why: "it has " + s + " and does not compile, so it can come to each symbol that it has the word of", At: m.name + ":1"})
				break
			}
		}
	}
	if m.asm {
		gap("assembly outside of a function", m.name+":1")
	}
	for _, op := range sorted(m.odd) {
		gap("the reader has no rule for "+op+" in "+m.odd[op], m.name+":1")
	}
	// A function that nobody has can be in a file that does not compile.
	for _, n := range sorted(m.funcs) {
		if f := m.funcs[n]; !f.body && !strings.HasPrefix(n, "llvm.") && len(w.r.defs[n]) == 0 {
			if slices.ContainsFunc(w.r.failed, func(o *module) bool { return o.words[lastName(n)] }) {
				w.unit.Needs = append(w.unit.Needs, n)
			}
		}
	}
}

func lastName(s string) string {
	s = readable(s)
	return s[strings.LastIndexByte(s, '.')+1:]
}

var short = map[string]string{"St": "std", "So": "std.ostream", "Si": "std.istream", "Sd": "std.iostream", "Ss": "std.string", "Sa": "std.allocator", "Sb": "std.basic_string"}
var operators = map[string]string{"nw": "new", "na": "new[]", "dl": "delete", "da": "delete[]", "ls": "<<", "rs": ">>", "pl": "+", "mi": "-", "ml": "*", "dv": "/", "eq": "==", "ne": "!=",
	"lt": "<", "gt": ">", "le": "<=", "ge": ">=", "aS": "=", "pL": "+=", "mI": "-=", "pp": "++", "mm": "--", "cl": "()", "ix": "[]", "pt": "->", "nt": "!", "aa": "&&", "oo": "||"}

// readable gives the name that a person knows for the name that C++ gives the linker, without what it says of types: `std.ostream.operator<<`. The functions
// of a library have no note, so only this name says what they are.
func readable(s string) string {
	t, ok := strings.CutPrefix(s, "_Z")
	if !ok {
		return s
	}
	var out []string
	nested := strings.HasPrefix(t, "N")
	if nested {
		t = strings.TrimLeft(t[1:], "rVKRO")
	}
	for t != "" {
		n, j := 0, 0
		for ; j < len(t) && t[j] >= '0' && t[j] <= '9' && n < len(t); j++ {
			n = n*10 + int(t[j]-'0')
		}
		switch {
		case n > 0 && j+n <= len(t):
			out, t = append(out, strings.Replace(t[j:j+n], "_GLOBAL__N_1", "", 1)), t[j+n:]
		case len(t) > 1 && short[t[:2]] != "":
			out, t = append(out, short[t[:2]]), t[2:]
			if !nested && out[0] == "std" {
				continue
			}
		case t[0] == 'I': // the arguments of a template
			d, i := 0, 0
			for ; i < len(t); i++ {
				if t[i] == 'I' || t[i] == 'N' || t[i] == 'X' || t[i] == 'J' {
					d++
				} else if t[i] == 'E' {
					if d--; d == 0 {
						break
					}
				} else if t[i] >= '0' && t[i] <= '9' {
					k, e := 0, i
					for ; e < len(t) && t[e] >= '0' && t[e] <= '9' && k < len(t); e++ {
						k = k*10 + int(t[e]-'0')
					}
					i = min(e+k, len(t)) - 1
				}
			}
			t = t[min(i+1, len(t)):]
			continue
		case len(out) > 0 && len(t) > 1 && (t[0] == 'C' || t[0] == 'D') && t[1] >= '0' && t[1] <= '9':
			last := out[len(out)-1]
			if last = last[strings.LastIndexByte(last, '.')+1:]; t[0] == 'D' {
				last = "~" + last
			}
			out, t = append(out, last), t[2:]
		case len(t) > 1 && operators[t[:2]] != "":
			o := operators[t[:2]]
			if o[0] >= 'a' {
				o = " " + o
			}
			out, t = append(out, "operator"+o), t[2:]
		default:
			t = ""
		}
		if !nested {
			break
		}
	}
	out = slices.DeleteFunc(out, func(s string) bool { return s == "" || s == "__cxx11" || s == "__1" })
	if len(out) == 0 {
		return s
	}
	return strings.Join(out, ".")
}

// last gives the last line of a function. Only code in its own file counts: a macro and a part that is included can come from another one.
func (m *module) last(f *fun) int {
	last, file := 0, m.info[f.dbg].file
	for _, x := range f.code {
		if l, _ := strconv.Atoi(m.spots[x.dbg].line); l > last && (m.fileOf(x.dbg) == "" || m.fileOf(x.dbg) == file) {
			last = l
		}
	}
	return last
}

// fileAt gives the file of an instruction. The value that a field has in its class stands in the header, and the code for it is in the constructor.
func (r *reader) fileAt(m *module, dbg, file string) string {
	if f := m.fileOf(dbg); f != "" {
		p, ok := m.paths[f]
		if !ok {
			if p = r.path(m, f); m.paths == nil {
				m.paths = map[string]string{}
			}
			m.paths[f] = p
		}
		if p != "." {
			return p
		}
	}
	return file
}

func (m *module) fileOf(dbg string) string {
	for k := m.spots[dbg].scope; k != ""; k = m.info[k].scope {
		if n := m.info[k]; n.file != "" {
			return n.file
		}
	}
	return ""
}
