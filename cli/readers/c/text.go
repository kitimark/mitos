package main

import (
	"slices"
	"strings"
	"unicode"
)

// The words of a file, and where each function and type in it begins and ends. It needs no compiler, and `mitos show` has it too (`../show/c`).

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

// found is a function or a type that the text has.
type found struct {
	path        []string
	first, last int
	kind        string
	from        int // the line where all of it begins, with its type
	inType      bool
	begin, end  int // the signs of it, with its head
}

// begins are words that say that what follows is no variable.
var begins = map[string]bool{"using": true, "friend": true, "extern": true, "static_assert": true, "_Static_assert": true, "template": true, "return": true, "goto": true, "public": true,
	"private": true, "protected": true, "namespace": true, "typename": true, "delete": true, "export": true, "asm": true, "__asm__": true}

// proto gives a function that is only declared.
func proto(ts []token) (found, bool) {
	e := slices.IndexFunc(ts, func(t token) bool { return t.text == "(" })
	if e < 1 || slices.ContainsFunc(ts[:e], func(t token) bool {
		return t.text == "=" || t.text == "typedef" || t.text == "using" || t.text == "friend" || t.text == "return" || strings.HasPrefix(t.text, "__attr")
	}) && !slices.ContainsFunc(ts[:e], func(t token) bool { return t.text == "operator" }) {
		return found{}, false
	}
	f, kind := headed(ts)
	if kind != "func" || len(f.path) > 1 || e == 1 && strings.ToUpper(ts[0].text) == ts[0].text || ts[e-1].text == "*" {
		return found{}, false
	}
	f.kind, f.last = "proto", ts[len(ts)-1].line
	return f, true
}

// held gives the variables, fields and types that a declaration without a body names. `after` says that the type stood in braces before it.
func held(ts []token, kind string, after bool) (out []found) {
	if len(ts) > 1 && ts[0].text == "using" && ts[1].word() && len(ts) > 2 && ts[2].text == "=" {
		return []found{{path: []string{ts[1].text}, first: ts[1].line, last: ts[len(ts)-1].line, kind: "type"}}
	}
	if len(ts) > 0 && ts[0].text == "typedef" {
		ts, kind = ts[1:], "type"
	}
	if f, ok := proto(ts); ok {
		return []found{f}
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
	"__attribute__": true, "__declspec": true, "explicit": true, "throw": true, "static_assert": true, "extern": true,
	"void": true, "int": true, "char": true, "long": true, "short": true, "unsigned": true, "signed": true, "float": true, "double": true, "bool": true, "_Bool": true, "const": true}

// shape finds the functions and types of a file by their braces.
func shape(ts []token) (out []found, open int) {
	type level struct {
		kind string // namespace, type, func, or nothing for a block
		path []string
		at   int // in `out`
		from int
	}
	stack := []level{{kind: "namespace"}}
	var kept [][]level // what was open at each #if
	begin := 0         // where this declaration began
	after := false     // a type with its braces stood before it
	from := 0          // the line of that type
	start := func(e int) int {
		if after || begin >= e {
			return from
		}
		return ts[begin].line
	}
	hold := func(top level, e int) {
		kind := map[string]string{"namespace": "var", "type": "field"}[top.kind]
		if kind != "" {
			for _, f := range held(ts[begin:e], kind, after) {
				f.path, f.from = slices.Concat(top.path, f.path), start(e)
				f.inType = top.kind == "type"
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
			if len(stack) > 0 && stack[len(stack)-1].kind != "func" && stack[len(stack)-1].kind != "" {
				begin = i + 1
			}
			continue
		}
		top := stack[len(stack)-1]
		if top.kind == "enum" && i == begin && t.word() {
			out = append(out, found{path: slices.Concat(top.path, []string{t.text}), first: t.line, last: t.line, kind: "const", from: t.line})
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
				out[top.at].last, out[top.at].end = t.line, i
			}
			if len(stack) > 1 {
				stack = stack[:len(stack)-1]
			}
			if top.kind != "" {
				from = top.from
				begin, after = i+1, top.kind == "type" || top.kind == "enum"
			}
		case "{":
			l := level{at: -1, path: top.path, from: start(i)}
			if top.kind == "namespace" || top.kind == "type" {
				head := ts[begin:i]
				if f, kind := headed(head); kind == "namespace" {
					l.kind, l.path = kind, slices.Concat(top.path, f.path)
				} else if kind == "type_" {
					l.kind = "type"
				} else if kind != "" {
					f.path = slices.Concat(top.path, f.path)
					f.last, f.from, f.begin, f.end = t.line, l.from, begin, i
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
	if len(stack) > 1 {
		return out, max(stack[1].from, 1)
	}
	return out, 0
}

// headed says what stands before a brace.
func headed(ts []token) (f found, kind string) {
	deep, angle, op := 0, 0, -1
	for i, t := range ts {
		if op >= 0 && t.text != "(" { // a part of the name, such as ==
			continue
		}
		switch t.text {
		case "operator":
			if deep == 0 {
				op = i
			}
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
			if op >= 0 && i == op+1 && i+2 < len(ts) && ts[i+2].text == "(" { // operator()
				continue
			}
			if deep == 0 && angle <= 0 && i > 0 {
				j := i - 1
				name := ts[j].text
				if op >= 0 {
					j, name = op, ""
					for _, t := range ts[op:i] {
						if name == "operator" && t.word() {
							name += " "
						}
						name += t.text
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
