package main

import (
	"os"
	"slices"
	"strings"
	"unicode"
)

// Macros and the constants of an enum are gone when the code is compiled. So their names are looked for in the text: a macro has no scope, and a constant of
// an enum seldom shares its name. What another name hides is listed too, which is one place too many and never one too few.

type token struct {
	text string
	line int
	def  string // the macro whose text this is in
	name bool   // it is the name that `#define` gives
}

// tokens gives the words of a file, without comments and texts.
func tokens(s string) []token {
	var out []token
	line, def, fresh := 1, "", true
	for i := 0; i < len(s); {
		c := s[i]
		switch {
		case c == '\n':
			if i == 0 || s[i-1] != '\\' && !(s[i-1] == '\r' && i > 1 && s[i-2] == '\\') {
				def, fresh = "", true
			}
			line++
			i++
		case c == '/' && strings.HasPrefix(s[i:], "//"):
			for i < len(s) && s[i] != '\n' {
				i++
			}
		case c == '/' && strings.HasPrefix(s[i:], "/*"):
			e := strings.Index(s[i+2:], "*/")
			if e < 0 {
				return out
			}
			line += strings.Count(s[i:i+e+4], "\n")
			i += e + 4
		case c == '"' || c == '\'':
			if c == '\'' && i > 0 && (s[i-1] >= '0' && s[i-1] <= '9') { // 1'000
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
		case c == '#' && fresh:
			rest := strings.TrimLeft(s[i+1:], " \t")
			if r, ok := strings.CutPrefix(rest, "define"); ok && r != "" && (r[0] == ' ' || r[0] == '\t') {
				r = strings.TrimLeft(r, " \t")
				e := strings.IndexFunc(r, func(r rune) bool { return !wordRune(r) })
				if e < 0 {
					e = len(r)
				}
				def = r[:e]
				out = append(out, token{def, line, "", true})
				i = len(s) - len(r) + e
				continue
			}
			i++
		case wordRune(rune(c)):
			b := i
			for i < len(s) && wordRune(rune(s[i])) {
				i++
			}
			if c < '0' || c > '9' {
				out = append(out, token{s[b:i], line, def, false})
			}
			if i < len(s) && s[i] == '"' && strings.HasSuffix(s[b:i], "R") { // R"x(...)x"
				if e := strings.IndexByte(s[i:], '('); e > 0 {
					if k := strings.Index(s[i:], ")"+s[i+1:i+e]+"\""); k > 0 {
						line += strings.Count(s[i:i+k], "\n")
						i += k + e + 1
					}
				}
			}
			fresh = false
		default:
			if c != ' ' && c != '\t' {
				fresh = false
			}
			i++
		}
	}
	return out
}

func wordRune(r rune) bool { return r == '_' || r < 128 && (unicode.IsLetter(r) || unicode.IsDigit(r)) }

type span struct {
	first, last int
	name        Name
}

// texts reads each file of the project once: which macros it has, and what stands at which line.
func (r *reader) texts() {
	if r.text != nil {
		return
	}
	r.text, r.macros, r.enums, r.spans = map[string][]token{}, map[string][]Name{}, map[string][]Name{}, map[string][]span{}
	for _, u := range sorted(r.mods) {
		m := r.mods[u]
		for _, f := range m.deps {
			if _, ok := r.text[f]; ok || !own(f) {
				continue
			}
			b, _ := os.ReadFile(r.root + "/" + f)
			r.text[f] = tokens(string(b))
			for _, t := range r.text[f] {
				if n := macro(f, t.text); t.name && !slices.Contains(r.macros[t.text], n) {
					r.macros[t.text] = append(r.macros[t.text], n)
				}
			}
		}
		m.index()
		x := &writer{r: r, m: m}
		for _, id := range sorted(m.info) {
			n := m.info[id]
			if n.type_() && n.line > 0 {
				t, _ := r.typeAt(m, id)
				if f := r.path(m, n.file); t.Text != "" && r.owner["type "+t.Text] == u {
					last := n.line
					for _, e := range m.info[n.base].list {
						last = max(last, m.info[e].line)
						if e := m.info[e]; e.kind == "enumerator" {
							r.enums[e.name] = append(r.enums[e.name], r.field(t, e.name))
						}
					}
					r.spans[f] = append(r.spans[f], span{n.line, last, t})
				}
			} else if g := m.vars[id]; n.kind == "variable" && n.def && g != "" {
				f := r.path(m, n.file)
				r.spans[f] = append(r.spans[f], span{n.line, n.line, x.symbol(g)[0]})
			}
		}
		for _, n := range sorted(m.funcs) {
			if f := m.funcs[n]; f.body && m.info[f.dbg].name != "" {
				d := m.info[f.dbg]
				p := r.path(m, d.file)
				if own(p) {
					r.spans[p] = append(r.spans[p], span{d.line, max(d.line, m.last(f)), x.symbol(n)[0]})
				}
			}
		}
	}
	for _, s := range r.spans {
		slices.SortStableFunc(s, func(a, b span) int { return a.first - b.first })
	}
}

func macro(file, n string) Name { return Name{"", "macro " + n, "macro " + n + "@" + file} }

// words says who names which macro and which constant, for the files that no unit before this one has.
func (w *writer) words() {
	r := w.r
	r.texts()
	for _, f := range w.m.deps {
		if !own(f) || r.owner["file "+f] != w.m.name {
			continue
		}
		for _, t := range r.text[f] {
			if t.name {
				if n := macro(f, t.text); w.once("declare " + n.Text) {
					w.unit.Decls = append(w.unit.Decls, Decl{Name: n, Shown: inFolder(f, t.text), File: f, First: t.line, Last: t.line, Kind: "macro"})
				}
				continue
			}
			to := append(slices.Clip(r.macros[t.text]), r.enums[t.text]...)
			if len(to) == 0 {
				continue
			}
			var from Name
			if t.def != "" {
				from = macro(f, t.def)
			} else {
				for _, s := range r.spans[f] { // the smallest one that has this line, or the one before
					if s.first > t.line {
						break
					}
					if from.Text == "" || s.last >= t.line || s.first > 0 {
						from = s.name
					}
				}
			}
			for _, n := range to {
				w.names.ref(from, n, "uses", place(f, t.line))
			}
		}
	}
}
