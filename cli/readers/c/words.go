package main

import (
	"os"
	"slices"
	"strings"
)

// What the compiled code does not have: a macro, a constant, `sizeof(struct a)`, a template or an inline function that nobody uses. So the text of the project
// is read too. It says where each function and type begins and ends, and which words are in it. A word that the compiler explains at this place is left to
// it. Any other one can be each thing with this name: that is at worst one user too many, and never one too few.

// span is a function, a type or a variable with its lines.
type span struct {
	first, last int
	name        Name
	kind        string
	word        string
	member      bool
	locals      map[string]bool
}

// texts reads each file of the project once, and puts what the compiler knows and what the text has together.
func (r *reader) texts() {
	if r.text != nil {
		return
	}
	r.text, r.spans, r.known = map[string][]token{}, map[string][]span{}, map[string][]thing{}
	at := map[string]bool{} // what the compiler has, by its place and name
	know := func(n Name, file string, line int, kind string, path string) {
		w := path[strings.LastIndexByte(path, '.')+1:]
		t := thing{n, file, line, kind}
		if at[place(file, line)+" "+w] = true; kind == "const" {
			at[file+" const "+w] = true
		}
		if !slices.Contains(r.known[w], t) {
			r.known[w] = append(r.known[w], t)
		}
	}
	files := []string{}
	for _, u := range sorted(r.mods) {
		for _, f := range r.mods[u].deps {
			if _, ok := r.text[f]; !ok && own(f) {
				b, _ := os.ReadFile(r.root + "/" + f)
				r.text[f] = tokens(string(b))
				files = append(files, f)
				for _, t := range r.text[f] {
					if t.name {
						know(macro(f, t.text), f, 0, "macro", t.text)
					}
				}
			}
		}
	}
	for _, u := range sorted(r.mods) {
		m := r.mods[u]
		m.index()
		x := &writer{r: r, m: m}
		for _, id := range sorted(m.info) {
			n := m.info[id]
			f := r.path(m, n.file)
			switch {
			case !own(f):
			case n.type_() && n.line > 0:
				t, _ := r.typeAt(m, id)
				if t.Text == "" || r.owner["type "+t.Text] != u {
					continue
				}
				s := m.shown(id)
				last := n.line
				know(t, f, n.line, "type", s)
				var in func(list []string, path string, deep int)
				in = func(list []string, path string, deep int) {
					for _, e := range list {
						e := m.info[e]
						last = max(last, e.line)
						p := strings.TrimPrefix(path+"."+e.name, ".")
						if e.name == "" {
							p = path
						}
						switch {
						case e.kind == "enumerator":
							know(r.field(t, e.name), f, 0, "const", e.name)
							continue
						case e.kind != "member" && e.kind != "variable":
							continue
						case e.name != "":
							know(r.field(t, p), f, e.line, "field", p)
						}
						if b := m.info[e.base]; (b.kind == "structure_type" || b.kind == "union_type") && b.name == "" && deep < 8 {
							in(m.info[b.base].list, p, deep+1)
						}
					}
				}
				in(m.info[n.base].list, "", 0)
				r.spans[f] = append(r.spans[f], span{first: n.line, last: last, name: t, kind: "type", word: lastPart(s)})
			case n.kind == "variable" && n.def && m.vars[id] != "":
				v := x.symbol(m.vars[id])[0]
				know(v, f, n.line, "var", m.shown(id))
				if d := m.info[n.decl]; d.line > 0 {
					at[place(r.path(m, d.file), d.line)+" "+n.name] = true
				}
				r.spans[f] = append(r.spans[f], span{first: n.line, last: n.line, name: v, kind: "var", word: n.name})
			}
		}
		for _, n := range sorted(m.funcs) {
			f := m.funcs[n]
			d := m.info[f.dbg]
			p := r.path(m, d.file)
			if !f.body || d.name == "" || m.around(f) != "" || !own(p) || f.odr && r.defs[n] != nil && r.defs[n][0].unit != u {
				continue
			}
			k := m.info[d.scope].kind
			s := span{first: d.line, last: max(d.line, m.last(f)), name: x.symbol(n)[0], kind: "func", word: plainName(d.name), member: k == "structure_type" || k == "union_type", locals: map[string]bool{}}
			for _, v := range f.slots {
				s.locals[m.info[v].name] = true
			}
			know(s.name, p, d.line, map[bool]string{true: "method", false: "func"}[s.member], plainName(d.name))
			r.spans[p] = append(r.spans[p], s)
		}
	}
	for _, f := range files {
		decls, _ := shape(r.text[f])
		for _, x := range decls {
			if x.kind == "proto" {
				continue
			}
			w := x.path[len(x.path)-1]
			if at[place(f, x.first)+" "+w] || x.kind == "const" && at[f+" const "+w] {
				for i := range r.spans[f] { // the text knows where it ends
					if s := &r.spans[f][i]; s.first == x.first && s.word == w {
						s.last = max(s.last, x.last)
					}
				}
				continue
			}
			n := Name{"", "text " + w, "text " + strings.Join(x.path, ".") + "@" + place(f, x.first)}
			s := span{first: x.first, last: x.last, name: n, kind: x.kind, word: w, member: x.kind == "func" && len(x.path) > 1}
			kind := x.kind
			if s.member {
				kind = "method"
			}
			know(n, f, x.first, kind, w)
			if x.kind != "const" && x.kind != "field" {
				r.spans[f] = append(r.spans[f], s)
			}
			r.extra = append(r.extra, Decl{Name: n, Shown: inFolder(f, strings.Join(x.path, ".")), File: f, First: x.first, Last: x.last, Kind: kind})
		}
		slices.SortStableFunc(r.spans[f], func(a, b span) int { return a.first - b.first })
	}
}

func lastPart(s string) string { return s[strings.LastIndexByte(s, '.')+1:] }

// thing is what a word can stand for.
type thing struct {
	name Name
	file string
	line int
	kind string
}

func macro(file, n string) Name { return Name{"", "macro " + n, "macro " + n + "@" + file} }

// around gives the smallest span at each line, by its place in the list from one on.
func around(list []span, ts []token) []int {
	if len(ts) == 0 {
		return nil
	}
	lines := make([]int, ts[len(ts)-1].line+1)
	order := make([]int, len(list))
	for i := range order {
		order[i] = i
	}
	slices.SortStableFunc(order, func(a, b int) int { return list[b].last - list[b].first - list[a].last + list[a].first })
	for _, i := range order {
		for l := list[i].first; l <= list[i].last && l < len(lines); l++ {
			lines[l] = i + 1
		}
	}
	return lines
}

// words says who names what, for the files that no unit before this one has, where the compiled code does not say it.
func (w *writer) words() {
	r := w.r
	r.texts()
	for _, d := range r.extra {
		if r.owner["file "+d.File] == w.m.name {
			w.unit.Decls = append(w.unit.Decls, d)
		}
	}
	for _, f := range w.m.deps {
		if !own(f) || r.owner["file "+f] != w.m.name || !w.once("words of "+f) {
			continue
		}
		top := Name{"", "file " + f, "file " + f}
		w.unit.Decls = append(w.unit.Decls, Decl{Name: top, Shown: f, File: f, Kind: "module"})
		ts := r.text[f]
		lines := around(r.spans[f], ts)
		for i, t := range ts {
			if t.name {
				if n := macro(f, t.text); w.once("declare " + n.Text) {
					w.unit.Decls = append(w.unit.Decls, Decl{Name: n, Shown: inFolder(f, t.text), File: f, First: t.line, Last: t.line, Kind: "macro"})
				}
				continue
			}
			to := r.known[t.text]
			if len(to) == 0 || !t.word() {
				continue
			}
			from, in := top, span{}
			switch {
			case t.def == "#":
			case t.def != "":
				from = macro(f, t.def)
			default: // the smallest one that has this line
				if i := lines[t.line]; i > 0 {
					in = r.spans[f][i-1]
					from = in.name
				}
			}
			before := ""
			if i > 0 {
				before = ts[i-1].text
			}
			part := before == "." || before == "->"
			if in.locals[t.text] && !part && before != "::" {
				continue
			}
			for _, x := range to {
				member := x.kind == "field" || x.kind == "method"
				switch {
				case x.file == f && x.line == t.line && (t.text == in.word || x.line == in.first || member || x.kind == "var"): // its own declaration
				case part && !member && x.kind != "macro":
				case member && !part && before != "::" && !in.member && in.kind != "type" && before != "(" && before != ",": // offsetof has it after a comma
				case t.def == "#" && x.kind != "macro":
				case x.kind != "macro" && slices.ContainsFunc(r.told[from.Text+" "+t.text], func(l int) bool { return l-t.line <= 3 && t.line-l <= 3 }): // the compiler says what it is
				default:
					w.names.ref(from, x.name, "uses", place(f, t.line))
				}
			}
		}
	}
}
