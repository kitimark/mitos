package main

import (
	"fmt"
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
	text        bool // Clang made no code of it
	begin, end  int
	shown       string
	symbol      bool // the linker knows it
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
	r.macros, r.library = map[string][]use{}, map[string]bool{}
	paths, named := map[string]bool{}, map[string]bool{}
	files := []string{}
	for _, u := range sorted(r.mods) {
		for _, f := range r.mods[u].deps {
			if _, ok := r.text[f]; !ok && own(f) {
				r.text[f] = tokens(textOf(r.root + "/" + f))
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
						case e.kind == "subprogram" && (e.virtual >= 0 || len(r.defs[e.link]) > 0):
							at[place(r.path(m, e.file), e.line)+" "+plainName(e.name)] = true // names.go says it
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
			case n.kind == "variable" && n.def && n.name != "" && m.vars[id] != "": // a text in the code has a note and no name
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
			if !f.body || !own(p) {
				r.library[lastName(n)] = true
			} else {
				paths[m.shown(f.dbg)], named[r.shown(m, f.dbg)] = true, true
			}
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
	for _, t := range r.text {
		for i, t2 := range t {
			if t2.def != "" && t2.def != "#" && !t2.name && t2.word() && i+1 < len(t) {
				r.macros[t2.def] = append(r.macros[t2.def], use{t2.text, t[i+1].text == "("})
			}
		}
	}
	type promise struct {
		file string
		found
	}
	var protos []promise
	taken := map[string]bool{}
	for _, f := range files {
		decls, _ := shape(r.text[f])
		for _, x := range decls {
			if x.kind == "proto" {
				if w := x.path[len(x.path)-1]; x.inType && !at[place(f, x.first)+" "+w] {
					protos = append(protos, promise{f, x})
				}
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
			n := Name{r.owner["file "+f], "text " + w, "text " + strings.Join(x.path, ".") + "@" + place(f, x.first)}
			s := span{first: x.first, last: x.last, name: n, kind: x.kind, word: w, member: x.kind == "func" && len(x.path) > 1, text: x.kind == "func", begin: x.begin, end: x.end}
			if s.text {
				static := slices.ContainsFunc(r.text[f][x.begin:min(x.end, len(r.text[f]))], func(t token) bool { return t.line <= x.first && t.text == "static" })
				if m := r.mods[n.Unit]; m != nil && m.failed != "" && !m.cpp && (!static || m.inGo) { // for the linker it is there
					s.symbol = true
					if t := (Name{n.Unit, w, w}); len(r.defs[w]) == 0 && !taken[w] {
						taken[w], n, s.name = true, t, t
					}
				}
				paths[strings.Join(x.path, ".")] = true
			}
			kind := x.kind
			if s.member {
				kind = "method"
			}
			shown := inFolder(f, strings.Join(x.path, "."))
			if s.text && named[shown] { // another function has the name, such as an overload or the one of another system
				shown += "@" + place(f, x.first)
			}
			named[shown] = true
			s.shown = shown
			know(n, f, x.first, kind, w)
			if x.kind != "const" && x.kind != "field" {
				r.spans[f] = append(r.spans[f], s)
			}
			r.extra = append(r.extra, Decl{Name: n, Shown: shown, File: f, First: x.first, Last: x.last, Kind: kind})
		}
		slices.SortStableFunc(r.spans[f], func(a, b span) int { return a.first - b.first })
	}
	for _, x := range protos {
		if !paths[strings.Join(x.path, ".")] {
			r.promised(x.file, x.found)
		}
	}
}

// A method that a class only declares, and that has no code: a name for a question, with what can stand for it.
func (r *reader) promised(f string, x found) {
	w := x.path[len(x.path)-1]
	n := Name{r.owner["file "+f], "text " + w, "text " + strings.Join(x.path, ".") + "@" + place(f, x.first)}
	r.extra = append(r.extra, Decl{Name: n, Shown: inFolder(f, strings.Join(x.path, ".")), File: f, First: x.first, Last: x.last, Kind: "method"})
	g := Gap{Src: n, Why: "declares it, and its code is not here", At: place(f, x.first), Dst: []Name{{"", w, ""}}}
	for _, k := range r.known[w] {
		if k.kind == "method" {
			g.Dst = append(g.Dst, k.name)
		}
	}
	r.holes = append(r.holes, g)
}

// use is a word in the text of a macro.
type use struct {
	word string
	call bool
}

// read is what the text of a function says, for one that Clang made no code of.
type read struct {
	name  Name
	calls map[Name]string // what it calls for sure, with the place
	maybe map[Name]bool
}

// says puts one word of such a function there.
func (r *reader) says(d *read, in span, word, before, at string, call bool, deep int) {
	if noName[word] || notCalls[word] || deep > 5 {
		return
	}
	for _, u := range r.macros[word] {
		r.says(d, in, u.word, "", at, u.call, deep+1)
	}
	var code, text []thing
	known := len(r.macros[word]) > 0
	for _, k := range r.known[word] {
		switch {
		case k.kind != "func" && k.kind != "method":
			known = known || k.kind != "field" && k.kind != "var"
		case strings.HasPrefix(k.name.Text, "text "):
			text = append(text, k)
		default:
			code = append(code, k)
		}
	}
	if code == nil {
		code = text
	}
	part := before == "." || before == "->"
	if len(code) == 1 && call && !part && (code[0].kind == "func" || in.member) {
		if _, ok := d.calls[code[0].name]; !ok && code[0].name != d.name {
			d.calls[code[0].name] = at
		}
		return
	}
	for _, k := range code {
		d.maybe[k.name] = true
	}
	if code == nil && call && !known && !r.library[word] {
		d.maybe[Name{"", word, ""}] = true
	}
}

// Words before a bracket that call nothing.
var notCalls = map[string]bool{"else": true, "do": true, "defined": true, "alignof": true, "_Alignof": true, "typeid": true, "static_cast": true, "const_cast": true, "reinterpret_cast": true, "dynamic_cast": true,
	"_Static_assert": true, "new": true, "delete": true, "and": true, "or": true, "not": true, "void": true, "int": true, "char": true, "long": true, "unsigned": true, "bool": true, "double": true, "float": true, "auto": true, "operator": true,
	"case": true, "typename": true, "template": true, "const": true, "constexpr": true, "override": true, "final": true}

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
		for _, c := range cIn(r.root + "/" + f) { // what the Go around it names
			for _, x := range r.known[c.word] {
				if x.kind != "field" && x.kind != "method" {
					w.names.ref(top, x.name, "uses", place(f, c.line))
				}
			}
		}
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
				case t.line == in.first && t.text == in.word && in.kind == "func": // it is what this one is called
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
		for _, s := range r.spans[f] {
			if !s.text {
				continue
			}
			broken := w.m.failed != ""
			if s.symbol {
				w.unit.Symbols = append(w.unit.Symbols, Symbol{s.word, s.name})
			}
			w.unit.Fns = append(w.unit.Fns, Fn{Name: s.name, Line: place(f, s.first)})
			d := &read{s.name, map[Name]string{}, map[Name]bool{}}
			for i := s.begin; i <= s.end && i < len(ts); i++ {
				if t := ts[i]; t.def == "" && !t.name && t.word() && !(t.line == s.first && t.text == s.word) {
					before := ""
					if i > 0 {
						before = ts[i-1].text
					}
					r.says(d, s, t.text, before, place(f, t.line), i+1 < len(ts) && ts[i+1].text == "(", 0)
				}
			}
			for _, n := range sortedNames(d.calls) {
				w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepCall, Call: Call{Site: Name{w.m.name, s.name.Text, d.calls[n]}, Callee: Callee{Known: n}}})
			}
			why := "has code that Clang leaves out, since nobody uses it or an #if says so. Only its words were read"
			if broken {
				why = "is in a file that does not compile. Only its words were read"
			}
			g := Gap{Src: s.name, Why: why, At: place(f, s.first), Dst: sortedNames(d.maybe)}
			if w.m.cpp {
				g.Dst = append(g.Dst, Name{"", "operator", ""})
			}
			if len(g.Dst) > 0 || broken {
				// The gap is in the code and not in the name: what can stand for the function is known. So the code is a function in it.
				in := Name{s.name.Unit, "", s.name.Text + " code"}
				w.unit.Fns = append(w.unit.Fns, Fn{Name: in, Line: place(f, s.first)})
				w.unit.Decls = append(w.unit.Decls, Decl{Name: in, Shown: fmt.Sprintf("%s.func@%d", s.shown, s.first), File: f, First: s.first, Last: s.last, Kind: "inner"})
				w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepCall, Call: Call{Site: Name{w.m.name, s.name.Text, place(f, s.first)}, Callee: Callee{Known: in}}})
				g.Src = in
				if broken { // what it calls through a value is not known either
					v := Name{s.name.Unit, "", in.Text + " value"}
					w.step(Step{IsStep: StepDark, Dark: Dark{v, "it is in a file that does not compile"}})
					w.call(Call{Site: Name{w.m.name, in.Text, place(f, s.first)}, Callee: Callee{IsCallee: CalleeValue, Value: v}})
				}
				if len(g.Dst) > 0 {
					w.unit.Gaps = append(w.unit.Gaps, g)
				}
			}
		}
	}
	for _, g := range r.holes {
		if r.owner["file "+g.At[:strings.LastIndexByte(g.At, ':')]] == w.m.name {
			w.unit.Gaps = append(w.unit.Gaps, g)
		}
	}
}

func sortedNames[T any](m map[Name]T) []Name {
	var out []Name
	for n := range m {
		out = append(out, n)
	}
	slices.SortFunc(out, func(a, b Name) int {
		return strings.Compare(a.Unit+" "+a.Text+" "+a.Word, b.Unit+" "+b.Text+" "+b.Word)
	})
	return out
}
