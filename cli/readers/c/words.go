package main

import (
	"os"
	"slices"
	"strings"
	"unicode"
)

// What the compiled code does not have: a macro, a constant, `sizeof(struct a)`, a template or an inline function that nobody uses. So the text of the project
// is read too. It says where each function and type begins and ends, and which words are in it. A word that the compiler explains at this place is left to
// it. Any other one can be each thing with this name: that is at worst one user too many, and never one too few.

type token struct {
	text string
	line int
	def  string // the macro whose text this is in, or `#` in another line for the preprocessor
	name bool   // it is the name that `#define` gives
}

func (t token) word() bool { return wordRune(rune(t.text[0])) && (t.text[0] < '0' || t.text[0] > '9') }

func wordRune(r rune) bool { return r == '_' || r < 128 && (unicode.IsLetter(r) || unicode.IsDigit(r)) }

// first gives the word that a text begins with.
func first(s string) string {
	i := 0
	for i < len(s) && wordRune(rune(s[i])) {
		i++
	}
	return s[:i]
}

// tokens gives the words and signs of a file, without comments and texts.
func tokens(s string) []token {
	var out []token
	line, def, fresh := 1, "", true
	add := func(t string) { out = append(out, token{t, line, def, false}) }
	for i := 0; i < len(s); {
		c := s[i]
		switch {
		case c == '\n':
			if i == 0 || s[i-1] != '\\' && !(s[i-1] == '\r' && i > 1 && s[i-2] == '\\') {
				def, fresh = "", true
			}
			line++
			i++
		case c == ' ' || c == '\t' || c == '\r' || c == '\\':
			i++
		case strings.HasPrefix(s[i:], "//"):
			for i < len(s) && s[i] != '\n' {
				i++
			}
		case strings.HasPrefix(s[i:], "/*"):
			e := strings.Index(s[i+2:], "*/")
			if e < 0 {
				return out
			}
			line += strings.Count(s[i:i+e+4], "\n")
			i += e + 4
		case c == '"' || c == '\'':
			if c == '\'' && i > 0 && s[i-1] >= '0' && s[i-1] <= '9' { // 1'000
				i++
				continue
			}
			for i++; i < len(s) && s[i] != c && s[i] != '\n'; i++ {
				if s[i] == '\\' {
					if i+1 < len(s) && s[i+1] == '\n' {
						line++
					}
					i++
				}
			}
			i++
			add(`"`)
			fresh = false
		case c == '#' && fresh:
			r := strings.TrimLeft(s[i+1:], " \t")
			word := first(r)
			r = r[len(word):]
			def = "#"
			if word == "define" {
				r = strings.TrimLeft(r, " \t")
				def = first(r)
				out = append(out, token{def, line, "", true})
				r = r[len(def):]
			} else if word != "" {
				add("#" + word)
			}
			i = len(s) - len(r)
			fresh = false
		case wordRune(rune(c)):
			b := i
			for i < len(s) && wordRune(rune(s[i])) {
				i++
			}
			if i < len(s) && s[i] == '"' && strings.HasSuffix(s[b:i], "R") { // R"x(...)x"
				if e := strings.IndexByte(s[i:], '('); e > 0 {
					if k := strings.Index(s[i:], ")"+s[i+1:i+e]+"\""); k > 0 {
						line += strings.Count(s[i:i+k], "\n")
						i += k + e + 1
						add(`"`)
						continue
					}
				}
			}
			add(s[b:i])
			fresh = false
		default:
			n := 1
			if strings.HasPrefix(s[i:], "::") || strings.HasPrefix(s[i:], "->") {
				n = 2
			}
			add(s[i : i+n])
			i += n
			fresh = false
		}
	}
	return out
}

// span is a function, a type or a variable with its lines.
type span struct {
	first, last int
	name        Name
	kind        string
	word        string
	member      bool
	locals      map[string]bool
}

// found is a function or a type that the text has.
type found struct {
	path        []string
	first, last int
	kind        string
}

// begins are words that say that what follows is no variable.
var begins = map[string]bool{"using": true, "friend": true, "extern": true, "static_assert": true, "_Static_assert": true, "template": true, "return": true, "goto": true, "public": true,
	"private": true, "protected": true, "namespace": true, "typename": true, "delete": true, "export": true, "asm": true, "__asm__": true}

// held gives the variables, fields and types that a declaration without a body names. `after` says that the type stood in braces before it.
func held(ts []token, kind string, after bool) (out []found) {
	if len(ts) > 1 && ts[0].text == "using" && ts[1].word() && len(ts) > 2 && ts[2].text == "=" {
		return []found{{path: []string{ts[1].text}, first: ts[1].line, last: ts[len(ts)-1].line, kind: "type"}}
	}
	if len(ts) > 0 && ts[0].text == "typedef" {
		ts, kind = ts[1:], "type"
	}
	if len(ts) == 0 || begins[ts[0].text] {
		return nil
	}
	for len(ts) > 0 { // one between commas
		end, deep, name := len(ts), 0, -1
		cut := false
		for i, t := range ts {
			if deep == 0 && t.text == "," {
				end = i
				break
			}
			switch t.text {
			case "(", "{", "[", "<":
				if t.text == "(" && deep == 0 && !cut {
					if i+2 < len(ts) && ts[i+1].text == "*" && ts[i+2].word() { // (*f)(int)
						name = i + 2
					} else if i > 0 && ts[i-1].text != "__attribute__" && ts[i-1].text != "alignas" && ts[i-1].text != "_Alignas" && name <= i {
						if kind == "type" && name > 0 {
							// typedef int f(int)
						} else {
							name = -1
						}
					}
					cut = cut || i == 0 || ts[i-1].text != "alignas" && ts[i-1].text != "_Alignas"
				}
				if t.text == "{" || t.text == "[" {
					cut = true
				}
				deep++
			case ")", "}", "]", ">":
				deep = max(deep-1, 0)
			case "=", ":":
				cut = cut || deep == 0
			default:
				if deep == 0 && !cut && t.word() && t.text != "__attribute__" && (i > 0 || after) {
					name = i
				}
			}
		}
		if name >= 0 && !(name == 1 && (ts[0].text == "struct" || ts[0].text == "class" || ts[0].text == "union" || ts[0].text == "enum")) {
			out = append(out, found{path: []string{ts[name].text}, first: ts[name].line, last: ts[max(end-1, name)].line, kind: kind})
		}
		after = true // the next ones have only a name
		ts = ts[min(end+1, len(ts)):]
	}
	return out
}

var noName = map[string]bool{"if": true, "for": true, "while": true, "switch": true, "catch": true, "return": true, "sizeof": true, "alignas": true, "decltype": true, "noexcept": true, "requires": true,
	"__attribute__": true, "__declspec": true, "explicit": true, "throw": true, "static_assert": true, "extern": true}

// shape finds the functions and types of a file by their braces.
func shape(ts []token) []found {
	type level struct {
		kind string // namespace, type, func, or nothing for a block
		path []string
		at   int // in `out`
	}
	var out []found
	stack := []level{{kind: "namespace"}}
	var kept [][]level // what was open at each #if
	begin := 0         // where this declaration began
	after := false     // a type with its braces stood before it
	hold := func(top level, e int) {
		kind := map[string]string{"namespace": "var", "type": "field"}[top.kind]
		if kind != "" {
			for _, f := range held(ts[begin:e], kind, after) {
				f.path = slices.Concat(top.path, f.path)
				out = append(out, f)
			}
		}
	}
	for i, t := range ts {
		switch {
		case t.def == "#" && strings.HasPrefix(t.text, "#if"):
			kept = append(kept, slices.Clone(stack))
		case t.def == "#" && strings.HasPrefix(t.text, "#el") && len(kept) > 0:
			stack = slices.Clone(kept[len(kept)-1])
		case t.def == "#" && t.text == "#endif" && len(kept) > 0:
			kept = kept[:len(kept)-1]
		}
		if t.def != "" || t.name {
			if t.def == "#" && len(stack) > 0 && stack[len(stack)-1].kind != "func" && stack[len(stack)-1].kind != "" {
				begin = i + 1
			}
			continue
		}
		top := stack[len(stack)-1]
		if top.kind == "enum" && i == begin && t.word() {
			out = append(out, found{path: slices.Concat(top.path, []string{t.text}), first: t.line, last: t.line, kind: "const"})
		}
		switch t.text {
		case ";":
			hold(top, i)
			begin, after = i+1, false
		case ",":
			if top.kind == "enum" {
				begin = i + 1
			}
		case ":":
			if i > 0 && (ts[i-1].text == "public" || ts[i-1].text == "private" || ts[i-1].text == "protected") {
				begin = i + 1
			}
		case "}":
			if top.at >= 0 && len(stack) > 1 && top.kind != "namespace" && top.kind != "" {
				out[top.at].last = t.line
			}
			if len(stack) > 1 {
				stack = stack[:len(stack)-1]
			}
			if top.kind != "" {
				begin, after = i+1, top.kind == "type" || top.kind == "enum"
			}
		case "{":
			l := level{at: -1, path: top.path}
			if top.kind == "namespace" || top.kind == "type" {
				head := ts[begin:i]
				if f, kind := headed(head); kind == "namespace" {
					l.kind, l.path = kind, slices.Concat(top.path, f.path)
				} else if kind == "type_" {
					l.kind = "type"
				} else if kind != "" {
					f.path = slices.Concat(top.path, f.path)
					f.last = t.line
					l.kind, l.path, l.at = kind, f.path, len(out)
					out = append(out, f)
				}
				if l.kind == "type" && slices.ContainsFunc(head, func(t token) bool { return t.text == "enum" }) {
					l.kind = "enum"
				}
				if l.kind != "" {
					begin, after = i+1, false
				}
			} else if top.kind == "func" || top.kind == "" {
				l.kind = ""
			}
			stack = append(stack, l)
		}
	}
	return out
}

// headed says what stands before a brace.
func headed(ts []token) (f found, kind string) {
	deep, angle := 0, 0
	for i, t := range ts {
		switch t.text {
		case "namespace":
			for _, u := range ts[i+1:] {
				if u.word() && u.text != "inline" {
					f.path = append(f.path, u.text)
				}
			}
			return f, "namespace"
		case "extern":
			if i+1 < len(ts) && ts[i+1].text == `"` && len(ts) == i+2 {
				return f, "namespace"
			}
		case "(":
			if deep == 0 && angle <= 0 && i > 0 {
				j := i - 1
				name := ts[j].text
				if !ts[j].word() { // operator+
					for k := j; k >= 0 && k > j-4; k-- {
						if ts[k].text == "operator" {
							name, j = "operator"+name, k
							break
						}
					}
				}
				if wordRune(rune(name[0])) && !noName[name] {
					f.path, f.first = []string{name}, ts[j].line
					if j > 0 && ts[j-1].text == "~" {
						f.path[0] = "~" + name
						j--
					}
					for j > 1 && ts[j-1].text == "::" { // A<T>::f
						j -= 2
						if ts[j].text == ">" {
							for d := 0; j >= 0; j-- {
								if ts[j].text == ">" {
									d++
								} else if ts[j].text == "<" {
									if d--; d == 0 {
										j--
										break
									}
								}
							}
						}
						if j < 0 || !ts[j].word() {
							break
						}
						f.path = append([]string{ts[j].text}, f.path...)
					}
					f.kind = "func"
					return f, "func"
				}
			}
			deep++
		case ")":
			deep--
		case "<":
			angle++
		case ">":
			angle--
		case "=":
			if deep == 0 && angle <= 0 {
				return f, "" // a value in braces
			}
		case "class", "struct", "union", "enum":
			if deep == 0 && angle <= 0 && !slices.ContainsFunc(ts[i:], func(t token) bool { return t.text == "(" && t.line == ts[i].line }) {
				for _, u := range ts[i+1:] {
					if u.text == ":" {
						break
					}
					if u.word() && !noName[u.text] && u.text != "class" && u.text != "struct" && u.text != "final" {
						f.path, f.first = []string{u.text}, u.line
					} else if u.text == "<" {
						break
					}
				}
				f.kind = "type"
				if f.path == nil {
					return f, "type_"
				}
				return f, "type"
			}
		}
	}
	return f, ""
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
		for _, x := range shape(r.text[f]) {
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
