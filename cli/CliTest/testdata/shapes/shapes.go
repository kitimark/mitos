// This program tests how mitos reads routes. `shapes write <seed> <count>` prints a program, and `shapes check <folder> <mitos-rows>` runs one, and compares what it answers
// with what `mitos-rows facts` says of it.
//
//	go run shapes.go write 7 50 > /tmp/shop/main.go # with the go.mod and the go.sum of ../routers beside it, in a repository
//	go run shapes.go check /tmp/shop <cli>/.lake/build/bin/mitos-rows
//
// A program is made out of the ways in which programs register routes. The same seed gives the same one.
//
// Each shape takes one way from each list: how the router is made, where the rows come from, how a path is put together, how a row is registered, what stands around a handler and
// how the router gets below another one. What the program does is not worked out here: it answers the requests in its arguments, and each handler writes its own name.
package main

import (
	"encoding/json"
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// kind is a kind of router.
type kind struct{ name, new, typ, handler, args, call, get string }

var kinds = []kind{
	{"std", "http.NewServeMux()", "*http.ServeMux", "http.HandlerFunc", "w http.ResponseWriter, r *http.Request", "w, r", "HandleFunc"},
	{"chi", "chi.NewRouter()", "chi.Router", "http.HandlerFunc", "w http.ResponseWriter, r *http.Request", "w, r", "HandleFunc"},
	{"mux", "mux.NewRouter()", "*mux.Router", "http.HandlerFunc", "w http.ResponseWriter, r *http.Request", "w, r", "HandleFunc"},
	{"gin", "gin.New()", "gin.IRouter", "gin.HandlerFunc", "c *gin.Context", "c", "GET"},
}

type shape struct {
	*rand.Rand
	kind
	n    int
	tops strings.Builder
	used []string
	reg  func(path, handler string) string
}

// top writes a declaration. `N` stands for the number of the shape, `H` for the type of a handler and `T` for the one of a router.
func (s *shape) top(text string) { s.tops.WriteString(s.fill(text) + "\n") }

func (s *shape) fill(text string) string {
	return strings.NewReplacer("«N»", strconv.Itoa(s.n), "«H»", s.handler, "«T»", s.typ, "«args»", s.args, "«call»", s.call, "«new»", s.new, "«get»", s.get).Replace(text)
}

type way[T any] struct {
	name string
	does T
}

func pick[T any](s *shape, from []way[T]) T {
	w := from[s.Intn(len(from))]
	s.used = append(s.used, w.name)
	return w.does
}

func (s *shape) write() (body string) {
	for i := range 4 {
		body := `answer(w, "h«N»_` + strconv.Itoa(i) + `")`
		if s.name == "gin" {
			body = strings.Replace(body, "(w", "(c.Writer", 1)
		}
		s.top("func h«N»_" + strconv.Itoa(i) + "(«args») { " + body + " }")
	}
	s.top("type row«N» struct {\n\tp string\n\th «H»\n}")
	before, router := "", "m"
	pick(s, []way[func()]{
		{"a variable", func() { before = "m := «new»\n" }},
		{"a field of a literal", func() {
			s.top("type app«N» struct {\n\tm «T»\n\tpre string\n}")
			before, router = "s := &app«N»{m: «new»}\n", "s.m"
		}},
		{"a field that is set later", func() {
			s.top("type app«N» struct {\n\tpre string\n\tm «T»\n}")
			before, router = "s := &app«N»{}\ns.m = «new»\n", "s.m"
		}},
		{"an embedded router", func() {
			s.top("type app«N» struct {\n\t«T»\n}")
			before, router = "other := app«N»{«new»}\nother.«get»(\"/s«N»/other\", h«N»_3)\ns := app«N»{«new»}\n", "s"
		}},
		{"a function that makes it", func() {
			s.top("func new«N»(p string, h «H») «T» {\n\tm := «new»\n\tm.«get»(p, h)\n\treturn m\n}")
			before = "m := new«N»(\"/made\", h«N»_3)\nnew«N»(\"/lost\", h«N»_2)\n"
		}},
		{"a variable of the package", func() {
			s.top("var pkg«N» «T» = «new»")
			before, router = "", "pkg«N»"
		}},
	})()
	// below is what stands in front of each path in the program, and mount puts the router behind the prefix of the shape.
	below, mount := s.mount(router)
	path := func(p string) string { return p }
	pick(s, []way[func()]{
		{"the text", func() { path = func(p string) string { return strconv.Quote(below) + " + " + p } }},
		{"a variable that changes later", func() {
			before += "pre := " + strconv.Quote(below) + "\n"
			path = func(p string) string { return "pre + " + p }
			mount = "pre = \"/later\"\n" + router + ".«get»(pre+\"/z\", h«N»_3)\n" + mount
		}},
		{"a field that changes later", func() {
			s.top("type conf«N» struct{ pre string }")
			before += "conf := &conf«N»{pre: " + strconv.Quote(below) + "}\n"
			path = func(p string) string { return "conf.pre + " + p }
			mount = "conf.pre = \"/later\"\n" + router + ".«get»(conf.pre+\"/z\", h«N»_3)\n" + mount
		}},
		{"Sprintf", func() { path = func(p string) string { return "fmt.Sprintf(\"" + below + "%s\", " + p + ")" } }},
		{"path.Join", func() {
			path = func(p string) string { return "path.Join(\"/\", " + strconv.Quote(below) + ", " + p + ")" }
		}},
		{"a function", func() {
			s.top("func at«N»(p string) string {\n\tif !strings.HasPrefix(p, \"/\") {\n\t\tp = \"/\" + p\n\t}\n\treturn " + strconv.Quote(below) + " + p\n}")
			path = func(p string) string { return "at«N»(" + p + ")" }
		}},
	})()
	around := func(h string) string { return h }
	pick(s, []way[func()]{
		{"nothing around", func() {}},
		{"nothing around it", func() {}},
		{"a wrapper", func() {
			s.top("func wrap«N»(h «H») «H» {\n\treturn func(«args») { h(«call») }\n}")
			around = func(h string) string { return "wrap«N»(" + h + ")" }
		}},
		{"a list of wrappers", func() {
			s.top("func wrap«N»(h «H») «H» {\n\treturn func(«args») { h(«call») }\n}")
			s.top("func all«N»(h «H», ws ...func(«H») «H») «H» {\n\tfor _, f := range ws {\n\t\th = f(h)\n\t}\n\treturn h\n}")
			around = func(h string) string { return "all«N»(" + h + []string{"", ", wrap«N»"}[s.Intn(2)] + ")" }
		}},
	})()
	s.reg = func(p, h string) string { return router + ".«get»(" + p + ", " + h + ")" }
	pick(s, s.registers(router, &before))()
	reg := s.reg
	s.reg = func(p, h string) string { return reg(path(p), around(h)) }
	rows := pick(s, s.rows())()
	if s.Intn(3) == 0 { // each handler comes from a function that gives it, `m7_0()`
		s.used = append(s.used, "functions that give the handlers")
		for i := range 4 {
			k := strconv.Itoa(i)
			answers := strings.Replace(`answer(w, "m«N»_`+k+`")`, "(w", map[bool]string{true: "(c.Writer", false: "(w"}[s.name == "gin"], 1)
			switch s.Intn(3) {
			case 0:
				s.top("func m«N»_" + k + "() «H» {\n\treturn func(«args») { " + answers + " }\n}")
			case 1:
				s.top("type t«N»_" + k + " struct{}\n\nfunc (t«N»_" + k + ") serve(«args») { " + answers + " }\nfunc m«N»_" + k + "() «H» { return t«N»_" + k + "{}.serve }")
			default:
				s.top("func i«N»_" + k + "() «H» {\n\treturn func(«args») { " + answers + " }\n}\nfunc m«N»_" + k + "() «H» { return i«N»_" + k + "() }")
			}
		}
		rows = regexp.MustCompile(`h«N»_(\d)`).ReplaceAllString(rows, "m«N»_$1()")
	}
	return s.fill(before + rows + mount)
}

// value gives the router itself. One that is embedded has the name of its type.
func (s *shape) value(m string) string {
	if m == "s" {
		return map[string]string{"std": "s.ServeMux", "chi": "s.Router", "mux": "s.Router", "gin": "s.IRouter"}[s.name]
	}
	return m
}

// registers are the ways to register one row.
func (s *shape) registers(m string, before *string) []way[func()] {
	call, arg := "m.«get»(p, h)", s.value(m)
	ways := []way[func()]{
		{"direct", func() {}},
		{"a helper", func() {
			s.top("func reg«N»(m «T», p string, h «H») { " + call + " }")
			s.reg = func(p, h string) string { return "reg«N»(" + arg + ", " + p + ", " + h + ")" }
		}},
		{"a helper of a helper", func() {
			s.top("func reg«N»(m «T», h «H», p string) { " + call + " }\nfunc sec«N»(m «T», p string, h «H») { reg«N»(m, h, \"\"+p) }")
			s.reg = func(p, h string) string { return "sec«N»(" + arg + ", " + p + ", " + h + ")" }
		}},
		{"a helper with a list of wrappers", func() {
			s.top("func reg«N»(m «T», p string, h «H», ws ...func(«H») «H») {\n\tfor _, w := range ws {\n\t\th = w(h)\n\t}\n\t" + call + "\n}")
			s.reg = func(p, h string) string { return "reg«N»(" + arg + ", " + p + ", " + h + ")" }
		}},
		{"a closure", func() {
			*before += "reg := func(p string, h «H») { " + m + ".«get»(p, h) }\n"
			s.reg = func(p, h string) string { return "reg(" + p + ", " + h + ")" }
		}},
		{"a method", func() {
			s.top("type regs«N» struct{ m «T» }\n\nfunc (x regs«N») add(p string, h «H») { x." + call + " }")
			*before += "regs := regs«N»{" + arg + "}\n"
			s.reg = func(p, h string) string { return "regs.add(" + p + ", " + h + ")" }
		}},
		{"a method that is a value", func() {
			*before += "reg := " + m + ".«get»\n"
			s.reg = func(p, h string) string { return "reg(" + p + ", " + h + ")" }
		}},
		{"a group with its middleware", func() {
			s.top("type group«N» struct {\n\tm «T»\n\tpre string\n\tws []func(«H») «H»\n}\n\nfunc (g *group«N») group(p string) *group«N» { return &group«N»{m: g.m, pre: g.pre + p, ws: g.ws} }\nfunc (g *group«N») get(p string, h «H») {\n\tfor _, w := range g.ws {\n\t\th = w(h)\n\t}\n\tg.m.«get»(g.pre+p, h)\n}\nfunc around«N»(h «H») «H» {\n\treturn func(«args») { h(«call») }\n}")
			*before += "g := &group«N»{m: " + arg + []string{"", ", ws: []func(«H») «H»{around«N»}"}[s.Intn(2)] + "}\ng.group(\"/two\").group(\"/two\").get(\"/x\", h«N»_3)\n"
			nest := strings.Repeat(`.group("")`, s.Intn(3))
			s.reg = func(p, h string) string { return "g" + nest + ".get(" + p + ", " + h + ")" }
		}},
		{"an interface", func() {
			s.top("type reger«N» interface{ add(p string, h «H») }\ntype one«N» struct{ m «T» }\ntype two«N» struct{ m «T» }\n\nfunc (x one«N») add(p string, h «H») { x." + call +
				" }\nfunc (x two«N») add(p string, h «H») { x.m.«get»(\"/two\"+p, h) }")
			*before += "var reg, other_ reger«N» = one«N»{" + arg + "}, two«N»{" + arg + "}\nother_.add(\"/x\", h«N»_3)\n"
			s.reg = func(p, h string) string { return "reg.add(" + p + ", " + h + ")" }
		}},
	}
	if s.name == "std" {
		ways = append(ways, way[func()]{"a method with the router as an argument", func() {
			s.reg = func(p, h string) string { return "(*http.ServeMux).HandleFunc(" + arg + ", " + p + ", " + h + ")" }
		}})
	}
	return ways
}

// rows are the places where paths and handlers come from.
func (s *shape) rows() []way[func() string] {
	table := "[]row«N»{{\"/a\", h«N»_0}, {\"/b\", h«N»_1}}"
	return []way[func() string]{
		{"one by one", func() string { return s.reg(`"/a"`, "h«N»_0") + "\n" + s.reg(`"/b"`, "h«N»_1") + "\n" }},
		{"variables that change", func() string {
			return "p, h := \"/a\", «H»(h«N»_0)\n" + s.reg("p", "h") + "\np, h = \"/b\", h«N»_1\n" + s.reg("p", "h") + "\n"
		}},
		{"a table", func() string { return "for _, x := range " + table + " {\n" + s.reg("x.p", "x.h") + "\n}\n" }},
		{"a table by its index", func() string {
			return "rs := " + table + "\nfor i := range rs {\n" + s.reg("rs[i].p", "rs[i].h") + "\n}\n"
		}},
		{"one row of a table", func() string { return "rs := " + table + "\n" + s.reg("rs[1].p", "rs[1].h") + "\n" }},
		{"a table with a row that is left out", func() string {
			return "for _, x := range []row«N»{{\"/a\", h«N»_0}, {\"/b\", nil}, {\"/c\", h«N»_2}} {\nif x.h == nil {\ncontinue\n}\n" + s.reg("x.p", "x.h") + "\n}\n"
		}},
		{"a table for a function", func() string {
			return "add := func(rs []row«N») {\nfor _, x := range rs {\n" + s.reg("x.p", "x.h") + "\n}\n}\nadd([]row«N»{{\"/a\", h«N»_0}, {\"/b\", h«N»_1}})\nadd([]row«N»{{\"/c\", h«N»_2}})\n"
		}},
		{"a list of arguments", func() string {
			return "add := func(rs ...row«N») {\nfor _, x := range rs {\n" + s.reg("x.p", "x.h") + "\n}\n}\nadd(row«N»{\"/a\", h«N»_0}, row«N»{\"/b\", h«N»_1})\nadd()\nadd(row«N»{\"/c\", h«N»_2})\n"
		}},
		{"a map", func() string {
			return "for p, h := range map[string]«H»{\"/a\": h«N»_0, \"/b\": h«N»_1} {\n" + s.reg("p", "h") + "\n}\n"
		}},
		{"a map by its keys", func() string {
			return "hs := map[string]«H»{\"/a\": h«N»_0}\nhs[\"/b\"] = h«N»_1\nfor k := range hs {\n" + s.reg("k", "hs[k]") + "\n}\n"
		}},
		{"one entry of a map", func() string {
			return "hs := map[string]«H»{\"/a\": h«N»_0, \"/b\": h«N»_1}\n" + s.reg(`"/b"`, `hs["/b"]`) + "\n"
		}},
		{"two lists", func() string {
			return "ps, hs := []string{\"/a\", \"/b\"}, []«H»{h«N»_1, h«N»_0}\nfor i, p := range ps {\n" + s.reg("p", "hs[i]") + "\n}\n"
		}},
		{"values behind an interface", func() string {
			s.top("type part«N» interface {\n\tpath() string\n\tserve() «H»\n}\ntype a«N» struct{}\ntype b«N» struct{ p string }\n\nfunc (a«N») path() string { return \"/a\" }\nfunc (a«N») serve() «H» { return h«N»_0 }\n" +
				"func (x b«N») path() string { return x.p }\nfunc (b«N») serve() «H» { return h«N»_1 }")
			return "for _, x := range []part«N»{a«N»{}, b«N»{\"/b\"}, &b«N»{\"/c\"}} {\n" + s.reg("x.path()", "x.serve()") + "\n}\n"
		}},
		{"a list that grows", func() string {
			return "var rs []row«N»\nfor _, p := range []string{\"/a\", \"/b\"} {\nrs = append(rs, row«N»{p, h«N»_0})\n}\nrs = append(rs, row«N»{\"/c\", h«N»_1})\nfor _, x := range rs {\n" + s.reg("x.p", "x.h") + "\n}\n"
		}},
		{"a setting that is read", func() string {
			s.top("type set«N» struct {\n\tPre string\n\tOn bool\n\tIn struct{ On bool }\n}")
			return "set := &set«N»{Pre: \"/c\"}\n_ = json.Unmarshal([]byte(`{\"Pre\":\"/a\",\"On\":true,\"In\":{\"On\":true}}`), set)\nif set.On {\n" + s.reg("set.Pre", "h«N»_0") + "\n}\nif set.In.On {\n" + s.reg(`"/b"`, "h«N»_1") + "\n}\n"
		}},
		{"a handler that is made from others", func() string {
			s.top("func byMethod«N»(get, post http.HandlerFunc) http.HandlerFunc {\n\treturn func(w http.ResponseWriter, r *http.Request) {\n\t\tif r.Method == http.MethodGet {\n\t\t\tget(w, r)\n\t\t\treturn\n\t\t}\n\t\tpost(w, r)\n\t}\n}\nfunc g«N»(w http.ResponseWriter, _ *http.Request) { answer(w, \"g«N»\") }\nfunc post«N»(w http.ResponseWriter, _ *http.Request) {}\nfunc first«N»(h, _ http.HandlerFunc) http.HandlerFunc { return h }")
			if s.name == "gin" {
				return s.reg(`"/a"`, "gin.WrapF(byMethod«N»(g«N», post«N»))") + "\n" + s.reg(`"/b"`, "gin.WrapF(first«N»(g«N», post«N»))") + "\n"
			}
			return s.reg(`"/a"`, "byMethod«N»(g«N», post«N»)") + "\n" + s.reg(`"/b"`, "first«N»(g«N», post«N»)") + "\n"
		}},
		{"a truth that a helper gets", func() string {
			return "add := func(p string, on bool) {\nh := «H»(h«N»_0)\nif on {\nh = h«N»_1\n}\n" + s.reg("p", "h") + "\n}\nadd(\"/a\", true)\nadd(\"/b\", false)\n"
		}},
		{"rows with a truth", func() string {
			s.top("type sw«N» struct {\n\tp string\n\th «H»\n\ton, off bool\n}")
			return "for _, x := range []sw«N»{{\"/a\", h«N»_0, true, false}, {\"/b\", h«N»_1, false, false}, {p: \"/c\", h: h«N»_2, off: true}} {\nif x.off {\ncontinue\n}\nif x.on {\n" + s.reg(`"/v1"+x.p`, "x.h") + "\n} else {\n" + s.reg(`"/v2"+x.p`, "x.h") + "\n}\n}\n"
		}},
		{"a route that a truth leaves out", func() string {
			return "add := func(pre string, short bool) {\n" + s.reg(`pre+"/a"`, "h«N»_0") + "\nif !short {\n" + s.reg(`pre+"/b"`, "h«N»_1") + "\n}\n}\nadd(\"/v1\", true)\nadd(\"/v2\", false)\n"
		}},
		{"a switch that falls through", func() string {
			s.top("func kind«N»(k string) «H» {\n\tvar h «H» = h«N»_3\n\tswitch k {\n\tcase \"a\":\n\t\th = h«N»_0\n\t\tfallthrough\n\tcase \"b\":\n\t\th = h«N»_1\n\tcase \"c\":\n\t\th = h«N»_2\n\t}\n\treturn h\n}")
			return s.reg(`"/a"`, `kind«N»("a")`) + "\n" + s.reg(`"/b"`, `kind«N»("b")`) + "\n" + s.reg(`"/c"`, `kind«N»("c")`) + "\n" + s.reg(`"/x"`, `kind«N»("d")`) + "\n"
		}},
		{"a chain", func() string {
			s.top("type link«N» struct {\n\tp string\n\th «H»\n}\n\nfunc on«N»(p string) *link«N» { return &link«N»{p: p} }\nfunc (l *link«N») to(h «H») *link«N» {\n\tl.h = h\n\treturn l\n}\nfunc (l *link«N») at(p string) *link«N» {\n\tl.p = p\n\treturn l\n}")
			at := []string{"", `.at("/c")`}[s.Intn(2)]
			return "one := on«N»(\"/a\").to(h«N»_0)\ntwo := on«N»(\"/b\").to(h«N»_1)" + at + "\n" + s.reg("one.p", "one.h") + "\n" + s.reg("two.p", "two.h") + "\n"
		}},
		{"a list that is sorted", func() string {
			sorts := []string{"sort.Slice(rs, func(i, j int) bool { return rs[i].p < rs[j].p })", "slices.SortFunc(rs, func(a, b row«N») int { return strings.Compare(a.p, b.p) })", "slices.Reverse(rs)"}
			return "ps, rs := []string{\"/b\", \"/a\"}, []row«N»{{\"/c\", h«N»_2}, {\"/b\", h«N»_1}}\nsort.Strings(ps)\n" + sorts[s.Intn(3)] + "\n" + s.reg("ps[0]", "h«N»_0") + "\n" + s.reg(`"/v1"+rs[0].p`, "rs[0].h") + "\nfor i, x := range rs {\n" + s.reg(`"/v2"+x.p`, "x.h") + "\n" + s.reg(`"/two"+ps[i]`, "x.h") + "\n}\n"
		}},
		{"a loop that stops", func() string {
			return "for _, x := range []row«N»{{\"/a\", h«N»_0}, {\"/b\", h«N»_1}, {\"/c\", h«N»_2}} {\nif x.p == \"/c\" {\nbreak\n}\n" + s.reg("x.p", "x.h") + "\n}\n"
		}},
		{"a copy of a struct", func() string {
			return "one := row«N»{\"/a\", h«N»_0}\ntwo := one\ntwo.p, two.h = \"/b\", h«N»_1\none.h = h«N»_2\n" + s.reg("one.p", "one.h") + "\n" + s.reg("two.p", "two.h") + "\n"
		}},
		{"a pointer to a struct", func() string {
			return "one := row«N»{\"/a\", h«N»_0}\ntwo := &one\ntwo.p = \"/b\"\n" + s.reg("one.p", "one.h") + "\ntwo.p, two.h = \"/c\", h«N»_1\n" + s.reg("one.p", "one.h") + "\n"
		}},
		{"rows that a loop changes", func() string {
			return "rs := " + table + "\nfor _, x := range rs {\nx.p = \"/v1\" + x.p\n" + s.reg("x.p", "x.h") + "\n}\nfor _, x := range rs {\n" + s.reg("x.p", "x.h") + "\n}\nfor i := range rs {\nrs[i].p = \"/v2\" + rs[i].p\n}\n" + s.reg("rs[0].p", "rs[0].h") + "\n"
		}},
		{"a list that another function changes", func() string {
			s.top("func swap«N»(rs []row«N») { rs[0].h = h«N»_2 }")
			return "rs := " + table + "\nswap«N»(rs)\nfor _, x := range rs {\n" + s.reg("x.p", "x.h") + "\n}\n"
		}},
		{"a loop in a loop", func() string {
			return "for _, v := range []string{\"/v1\", \"/v2\"} {\nfor _, x := range " + table + " {\n" + s.reg("v+x.p", "x.h") + "\n}\n}\n"
		}},
		{"a condition that is not known", func() string {
			return "p, h := \"/a\", «H»(h«N»_0)\nif flag {\np, h = \"/b\", h«N»_1\n}\n" + s.reg("p", "h") + "\n"
		}},
		{"a condition with an else", func() string {
			return "var h «H»\nif !flag {\nh = h«N»_0\n} else {\nh = h«N»_1\n}\n" + s.reg(`"/a"`, "h") + "\n"
		}},
		{"a switch", func() string {
			return "for _, p := range []string{\"/a\", \"/b\", \"/c\"} {\nh := «H»(h«N»_2)\nswitch p {\ncase \"/a\":\nh = h«N»_0\ncase \"/b\":\nh = h«N»_1\n}\n" + s.reg("p", "h") + "\n}\n"
		}},
		{"a function that chooses", func() string {
			s.top("func for«N»(p string) «H» {\n\tif p == \"/a\" {\n\t\treturn h«N»_0\n\t}\n\treturn h«N»_1\n}")
			return s.reg(`"/a"`, `for«N»("/a")`) + "\n" + s.reg(`"/b"`, `for«N»("/b")`) + "\n"
		}},
	}
}

// mount says what stands before the paths of a shape, and how its router gets below `/sN`.
func (s *shape) mount(m string) (below, returns string) {
	at := "/s" + strconv.Itoa(s.n)
	h := s.value(m)
	if s.name == "gin" {
		h += ".(*gin.Engine)"
		if strings.HasPrefix(m, "m") {
			h = "gin.IRouter(m).(*gin.Engine)"
		}
	}
	ways := []way[func() string]{
		{"at its own paths", func() string { below = at; return "return " + h + "\n" }},
		{"StripPrefix", func() string { return "return http.StripPrefix(\"" + at + "\", " + h + ")\n" }},
		{"StripPrefix in a router", func() string {
			s.top("func out«N»(w http.ResponseWriter, _ *http.Request) { answer(w, \"out«N»\") }")
			return "outer := http.NewServeMux()\nouter.Handle(\"" + at + "/in/\", http.StripPrefix(\"" + at + "/in\", " + h + "))\nouter.HandleFunc(\"" + at + "/out\", out«N»)\nreturn outer\n"
		}},
		{"StripPrefix in a function", func() string {
			s.top("func strip«N»(p string, h http.Handler) http.Handler {\n\treturn http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { http.StripPrefix(p, h).ServeHTTP(w, r) })\n}")
			return "return strip«N»(\"" + at + "\", " + h + ")\n"
		}},
		{"a path that a function changes", func() string {
			s.top("func strip«N»(p string, h http.Handler) http.Handler {\n\treturn http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {\n\t\tr = r.Clone(r.Context())\n\t\tr.URL.Path = strings.TrimPrefix(r.URL.Path, p)\n\t\th.ServeHTTP(w, r)\n\t})\n}")
			return "return strip«N»(\"" + at + "\", " + h + ")\n"
		}},
		{"a function that makes a handler for each path", func() string {
			s.top("func solo«N»(p string, h http.HandlerFunc) http.Handler {\n\tm := http.NewServeMux()\n\tm.HandleFunc(p, h)\n\treturn m\n}\nfunc x«N»(w http.ResponseWriter, _ *http.Request) { answer(w, \"x«N»\") }\nfunc y«N»(w http.ResponseWriter, _ *http.Request) { answer(w, \"y«N»\") }")
			return "outer := http.NewServeMux()\nouter.Handle(\"" + at + "/\", http.StripPrefix(\"" + at + "\", " + h + "))\nouter.Handle(\"" + at + "/two/\", http.StripPrefix(\"" + at + "/two\", solo«N»(\"/x\", x«N»)))\nouter.Handle(\"" + at +
				"/later/\", http.StripPrefix(\"" + at + "/later\", solo«N»(\"/x\", y«N»)))\nreturn outer\n"
		}},
		{"beside the default router", func() string {
			s.top("func given«N»(m *http.ServeMux, p string, h http.Handler) { m.Handle(p, h) }\nfunc d«N»(w http.ResponseWriter, _ *http.Request) { answer(w, \"d«N»\") }")
			return "http.HandleFunc(\"" + at + "/def\", d«N»)\nouter := http.NewServeMux()\nouter.Handle(\"" + at + "/\", http.StripPrefix(\"" + at + "\", " + h + "))\ngiven«N»(outer, \"" + at + "/def\", http.DefaultServeMux)\nreturn outer\n"
		}},
		{"a struct with a handler", func() string {
			s.top("type outer«N» struct{ http.Handler }")
			return "o := &outer«N»{}\no.Handler = " + h + "\nreturn http.StripPrefix(\"" + at + "\", o)\n"
		}},
		{"a struct that hands on", func() string {
			s.top("type outer«N» struct{ h http.Handler }\n\nfunc (o *outer«N») ServeHTTP(w http.ResponseWriter, r *http.Request) { o.h.ServeHTTP(w, r) }")
			return "o := &outer«N»{h: " + h + "}\nreturn http.StripPrefix(\"" + at + "\", o)\n"
		}},
	}
	if s.name == "chi" {
		ways = append(ways, way[func() string]{"Mount", func() string {
			return "outer := chi.NewRouter()\nouter.Mount(\"" + at + "\", " + h + ")\nreturn outer\n"
		}},
			way[func() string]{"Route", func() string {
				return "outer := chi.NewRouter()\nouter.Route(\"" + at + "\", func(r chi.Router) {\nr.Get(\"/own\", h«N»_3)\nr.Mount(\"/in\", " + h + ")\n})\nreturn outer\n"
			}})
	}
	returns = pick(s, ways)()
	if s.name == "mux" && s.Intn(2) == 0 { // a route that other statements change, and one without a path
		s.used = append(s.used, "routes of gorilla that change")
		s.top("func f«N»(w http.ResponseWriter, _ *http.Request) { answer(w, \"f«N»\") }\nfunc q«N»(w http.ResponseWriter, _ *http.Request) { answer(w, \"q«N»\") }")
		more := "q := " + m + ".Path(\"" + below + "/q\")\n" + []string{"q.Methods(\"POST\")\nq.HandlerFunc(q«N»)\n", "q.HandlerFunc(q«N»)\nq.Methods(\"GET\")\n"}[s.Intn(2)]
		returns = more + []string{"", m + ".NewRoute().HandlerFunc(f«N»)\n", m + ".Methods(\"OPTIONS\", \"GET\").HandlerFunc(f«N»)\n"}[s.Intn(3)] + returns
	}
	return below, returns
}

func write(seed int64, count int) {
	var tops, roots strings.Builder
	for n := range count {
		s := &shape{Rand: rand.New(rand.NewSource(seed*1000 + int64(n))), n: n}
		s.kind = kinds[s.Intn(len(kinds))]
		body := s.write()
		fmt.Fprintf(&tops, "\n// %s: %s\n%s\nfunc s%d() http.Handler {\n%s}\n", s.name, strings.Join(s.used, "; "), s.tops.String(), n, body)
		fmt.Fprintf(&roots, "\troot.Handle(\"/s%d/\", s%d())\n", n, n)
	}
	fmt.Print(`package main

import (
	"encoding/json"
	"fmt"
	"net/http"
	"net/http/httptest"
	"os"
	"path"
	"slices"
	"sort"
	"strings"

	"github.com/gin-gonic/gin"
	"github.com/go-chi/chi/v5"
	"github.com/gorilla/mux"
)

var flag = os.Getenv("FLAG") != ""

func answer(w http.ResponseWriter, name string) { fmt.Fprint(w, name) }

var _ = json.Marshal
var _ = path.Join
var _ = strings.Join
var _ = sort.Strings
var _ = slices.Max[[]int]
var _ chi.Router
var _ *mux.Router
var _ = gin.New
` + tops.String() + "\nfunc main() {\n\troot := http.NewServeMux()\n" + roots.String() + `	for _, q := range os.Args[1:] {
		w := httptest.NewRecorder()
		method, path, _ := strings.Cut(q, " ")
		root.ServeHTTP(w, httptest.NewRequest(method, path, nil))
		fmt.Printf("%s\t%s\n", q, strings.TrimSpace(w.Body.String()))
	}
}
`)
}

// found is a line of the reader about `serves`.
type found struct {
	Rel, From, To, Hole, Among, Group string
	Under, Words                      []string
}

// in says that a group has an operation.
func (g found) in(op string) bool {
	last := op[strings.LastIndex(op, "/")+1:]
	return slices.ContainsFunc(g.Under, func(f string) bool { return strings.HasPrefix(op, f) }) && (g.Words == nil || slices.Contains(g.Words, last))
}

var starts = regexp.MustCompile(`(?m)^// (std|chi|mux|gin): `)

// check asks the program each request, twice: a setting of it can have two values. What answers has to be known, or a hole of the same shape has to stand for it.
// What is known has to answer. A handler of `m7_0()` answers with the name of that function, and that one has to be known, not only what it gives. A handler `d7` has to be known: a hole is no answer for a route as plain as that.
func check(dir, reader string, requests []string) bool {
	run := func(cmd string, env string, args ...string) string {
		c := exec.Command(cmd, args...)
		c.Dir, c.Stderr, c.Env = dir, os.Stderr, append(os.Environ(), "GIN_MODE=release", env)
		out, err := c.Output()
		if err != nil {
			fmt.Printf("crash: %s: %v\n0 right, 0 behind a hole, 0 too wide, 1 silent or not known\n", cmd, err)
			os.Exit(2)
		}
		return string(out)
	}
	code, err := os.ReadFile(filepath.Join(dir, "main.go"))
	if err != nil {
		panic(err)
	}
	// Each shape has its own lines, and its paths start with its number.
	var at []int
	for _, m := range starts.FindAllIndex(code, -1) {
		at = append(at, 1+strings.Count(string(code[:m[0]]), "\n"))
	}
	number := regexp.MustCompile(`^\S+ /s(\d+)(/|$)`)
	place := regexp.MustCompile(`main\.go:(\d+)`)
	near := func(hole, op string) bool {
		m := number.FindStringSubmatch(op)
		if len(at) == 0 {
			return true
		} else if m == nil {
			return false
		}
		n, _ := strconv.Atoi(m[1])
		return slices.ContainsFunc(place.FindAllStringSubmatch(hole, -1), func(p []string) bool {
			line, _ := strconv.Atoi(p[1])
			return line >= at[n] && (n+1 == len(at) || line < at[n+1])
		})
	}
	groups, links, holes := map[string]found{}, map[[2]string]bool{}, []found{}
	runs := map[string][]string{} // what each function leads to, as a walk goes
	for text := range strings.Lines(run(reader, "", "facts", "go", ".")) {
		var l found
		if json.Unmarshal([]byte(text), &l) != nil {
			continue
		}
		if l.Group != "" {
			groups[l.Group] = l
		} else if l.Rel == "serves" && l.Hole != "" {
			holes = append(holes, l)
		} else if l.Rel == "serves" && strings.Contains(l.To, " /") {
			links[[2]string{l.To, l.From[strings.LastIndex("/"+l.From, "/"):]}] = true
		} else if l.Hole == "" && !slices.Contains([]string{"sends", "serves", "forwards", "takes"}, l.Rel) {
			from := l.From[strings.LastIndex("/"+l.From, "/"):]
			runs[from] = append(runs[from], l.To[strings.LastIndex("/"+l.To, "/"):])
		}
	}
	// leads says if what answers, `h3_1`, is this function or behind it: a wrapper runs what it was given.
	leads := func(f, who string) bool {
		seen, todo := set{f: true}, []string{f}
		for len(todo) > 0 {
			f, todo = todo[0], todo[1:]
			if named(f[strings.Index(f, ".")+1:]) == who {
				return true
			}
			for _, g := range runs[f] {
				if !seen[g] {
					seen[g] = true
					todo = append(todo, g)
				}
			}
		}
		return false
	}
	request := func(op string) string {
		return strings.NewReplacer("* /", "GET /", "{**}", "zz/yy", "{}", "9").Replace(op)
	}
	if len(requests) == 0 {
		for n := range at {
			for _, a := range []string{"", "/in", "/two", "/later", "/v1", "/v2", "/two/v1", "/two/v2", "/in/two", "/in/v1", "/in/v2", "/in/later"} {
				for _, p := range []string{"/a", "/b", "/c", "/x", "/z", "/own", "/out", "/other", "/made", "/lost", "/def", "/q"} {
					requests = append(requests, fmt.Sprintf("GET /s%d%s%s", n, a, p))
				}
			}
		}
	}
	for l := range links {
		for _, r := range []string{request(l[0]), request(l[0]) + "/"} {
			if !slices.Contains(requests, r) && !strings.Contains(r[5:], " ") {
				requests = append(requests, r)
			}
		}
	}
	said := map[string]set{}
	run("go", "", "build", "-o", "prog", ".")
	for _, env := range []string{"", "FLAG=1"} {
		for l := range strings.Lines(run(filepath.Join(dir, "prog"), env, requests...)) {
			if r, who, _ := strings.Cut(strings.TrimSpace(l), "\t"); regexp.MustCompile(`^\w+$`).MatchString(who) {
				if said[r] == nil {
					said[r] = set{}
				}
				said[r][who] = true
			}
		}
	}
	// wide is what the answer lists besides, for values that are at one place together. It is counted by itself, and only the rest fails: that count says if it grows.
	right, hole, wide, bad := 0, 0, 0, []string{}
	for l := range links {
		who := l[1][strings.Index(l[1], ".")+1:]
		if regexp.MustCompile(`^(outer|strip|Front|post)|^(for|kind|first|byMethod)\d+$|^[ab]\d+\.serve$|^[AB]\.Handler$`).MatchString(who) { // it runs in front of the one that answers, or for another method, or gives the one that answers
			continue
		}
		who = named(who)
		r := request(l[0])
		if strings.Contains(l[0], "{prefix}") { // where the router stands is not known, so nobody can ask for it
			continue
		}
		if all := links[[2]string{l[0] + "/{**}", l[1]}] && said[request(l[0]+"/{**}")][who]; !all && !said[r][who] && !said[r+"/"][who] && !strings.Contains(r[5:], " ") && !strings.HasSuffix(who, ".func1") {
			wide++
			bad = append(bad, fmt.Sprintf("too wide: %s by %s, and the program says %v", l[0], who, said[r]))
		}
	}
	for r, all := range said {
		method, path, _ := strings.Cut(r, " ")
		for who := range all {
			knows := func(op, f string) bool {
				m, p, _ := strings.Cut(op, " ")
				p = strings.NewReplacer(`/\{prefix\}`, "(/.*)?", `\{\*\*\}`, ".+", `\{\}`, "[^/]+").Replace(regexp.QuoteMeta(p))
				return (m == "*" || m == method) && regexp.MustCompile("^"+p+"/?$").MatchString(path) && leads(f, who)
			}
			known := false
			for l := range links {
				known = known || knows(l[0], l[1])
			}
			if known {
				right++
			} else if op := strings.TrimSuffix(path, "/"); slices.ContainsFunc(holes, func(h found) bool {
				return near(h.Hole, r) && (h.From == "" || leads(h.From[strings.LastIndex("/"+h.From, "/"):], who)) && slices.ContainsFunc([]string{method + " " + op, "* " + op}, func(op string) bool {
					return h.To == op || h.To == "" && (h.Among == "" || groups[h.Among].in(op))
				})
			}) {
				if hole++; regexp.MustCompile(`^d\d+$`).MatchString(who) {
					bad = append(bad, fmt.Sprintf("not known: %s answers %s, and this one stands at the call", who, r))
				}
			} else {
				bad = append(bad, fmt.Sprintf("silent: %s answers %s", who, r))
			}
		}
	}
	slices.Sort(bad)
	for _, b := range bad {
		if m := number.FindStringSubmatch(regexp.MustCompile(`\S+ /s\S*`).FindString(b)); m != nil {
			n, _ := strconv.Atoi(m[1])
			b += "\n  " + strings.Split(string(code), "\n")[at[n]-1]
		}
		fmt.Println(b)
	}
	fmt.Printf("%d right, %d behind a hole, %d too wide, %d silent or not known\n", right, hole, wide, len(bad)-wide)
	return len(bad) == wide
}

type set map[string]bool

var given = regexp.MustCompile(`^[mit](\d+_\d)(\.func1|\.serve)?$`)

// named: who answers writes the name of the function that gives it, `m1_0` for `m1_0.func1`.
// This accepts nothing else: the numbers are of this one handler, and `m1_1.func1` is still not `m1_0`, so a route whose own handler is missing stays silent.
func named(who string) string {
	if m := given.FindStringSubmatch(who); m != nil {
		return "m" + m[1]
	}
	return who
}

func main() {
	switch os.Args[1] {
	case "write":
		seed, _ := strconv.ParseInt(os.Args[2], 10, 64)
		count, _ := strconv.Atoi(os.Args[3])
		write(seed, count)
	case "check":
		if !check(os.Args[2], os.Args[3], os.Args[4:]) {
			os.Exit(1)
		}
	}
}
