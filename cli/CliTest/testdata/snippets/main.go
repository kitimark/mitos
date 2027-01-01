package main

import (
	"fmt"
	"net/http"
	"net/http/httptest"
	"os"
	"strings"

	"github.com/gin-gonic/gin"
	"github.com/go-chi/chi/v5"
	"github.com/gorilla/mux"
	"github.com/labstack/echo/v4"
)

func answer(w http.ResponseWriter, name string) { fmt.Fprint(w, name) }

func aa(w http.ResponseWriter, _ *http.Request) { answer(w, "aa") }
func bb(w http.ResponseWriter, _ *http.Request) { answer(w, "bb") }
func cc(w http.ResponseWriter, _ *http.Request) { answer(w, "cc") }
func dd(w http.ResponseWriter, _ *http.Request) { answer(w, "dd") }
func ga(c *gin.Context)                         { answer(c.Writer, "ga") }
func gb(c *gin.Context)                         { answer(c.Writer, "gb") }
func ea(c echo.Context) error                   { answer(c.Response(), "ea"); return nil }
func eb(c echo.Context) error                   { answer(c.Response(), "eb"); return nil }

type rt struct {
	p string
	h http.HandlerFunc
}
type gt struct {
	p string
	h gin.HandlerFunc
}

func reg(m *http.ServeMux, rs []rt) {
	for _, x := range rs {
		m.HandleFunc(x.p, x.h)
	}
}
func regs(m *http.ServeMux, rs ...rt) {
	for _, x := range rs {
		m.HandleFunc(x.p, x.h)
	}
}
func regg(m gin.IRouter, rs ...gt) {
	for _, x := range rs {
		m.GET(x.p, x.h)
	}
}

const X = 1

var P = []string{"/t2/p0", "/t2/p1"}

type R interface {
	Path() string
	Handler() http.Handler
}
type A struct{}
type B struct{}

func (A) Path() string          { return "/t3/a" }
func (A) Handler() http.Handler { return http.HandlerFunc(aa) }
func (B) Path() string          { return "/t3/b" }
func (B) Handler() http.Handler { return http.HandlerFunc(bb) }

type I interface {
	Reg(m *http.ServeMux, p string)
}
type C struct{}
type D struct{}

func (C) Reg(m *http.ServeMux, p string) { m.HandleFunc(p, cc) }
func (D) Reg(m *http.ServeMux, p string) { m.HandleFunc(p, dd) }

type Router struct{ http.Handler }
type Front struct{ h http.Handler }

func (f *Front) ServeHTTP(w http.ResponseWriter, r *http.Request) { f.h.ServeHTTP(w, r) }

type wr struct{ chi.Router }
type srv struct {
	pre string
	m   *http.ServeMux
}
type mw func(http.Handler) http.Handler

func get(m *http.ServeMux, p string, h http.Handler, ws ...mw) {
	for _, f := range ws {
		h = f(h)
	}
	m.Handle("GET "+p, h)
}
func strip(p string, h http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { http.StripPrefix(p, h).ServeHTTP(w, r) })
}
func strip2(p string, h http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		r.URL.Path = strings.TrimPrefix(r.URL.Path, p)
		h.ServeHTTP(w, r)
	})
}
func one(p string, h http.HandlerFunc) http.Handler {
	m := http.NewServeMux()
	m.HandleFunc(p, h)
	return m
}

func std() http.Handler {
	m := http.NewServeMux()
	reg(m, []rt{{"/t1/a", aa}, {"/t1/b", bb}})
	regs(m, rt{"/t1/c", cc}, rt{"/t1/d", dd})
	rs := []rt{{"/t2/a", aa}, {"/t2/b", bb}}
	for i := range rs {
		m.HandleFunc(rs[i].p, rs[i].h)
	}
	m.HandleFunc(P[X], cc)
	hs := map[string]http.HandlerFunc{"/t2/x": aa, "/t2/y": bb}
	m.HandleFunc("/t2/one", hs["/t2/x"])
	for k := range hs {
		m.HandleFunc(k, hs[k])
	}
	for _, r := range []R{A{}, B{}} {
		m.Handle(r.Path(), r.Handler())
	}
	var i I = C{}
	i.Reg(m, "/t3/c")
	var j I = D{}
	j.Reg(m, "/t3/d")
	r := &Router{}
	sub := http.NewServeMux()
	sub.HandleFunc("/z", aa)
	r.Handler = sub
	m.Handle("/t6/", http.StripPrefix("/t6", r))
	f := &Front{h: one("/z", bb)}
	m.Handle("/t6b/", http.StripPrefix("/t6b", f))
	s := &srv{pre: "/t7", m: m}
	s.m.HandleFunc(s.pre+"/a", aa)
	s.pre = "/t7q"
	s.m.HandleFunc(s.pre+"/b", bb)
	get(m, "/t8/x", http.HandlerFunc(bb))
	get(m, "/t8/y", http.HandlerFunc(cc), func(h http.Handler) http.Handler { return h })
	m.Handle("/t9/", strip("/t9", one("/z", cc)))
	m.Handle("/t9b/", strip2("/t9b", one("/z", dd)))
	kept := (*http.ServeMux).HandleFunc
	kept(m, "/m1/a", aa)
	h := m.HandleFunc
	h("/m1/b", bb)
	m.HandleFunc("/sp%20a", aa)
	m.HandleFunc("/pct%2Fa/x", bb)
	return m
}

func other() http.Handler {
	c := chi.NewRouter()
	c.HandleFunc("GET /c5/z", cc)
	c.Handle("POST /c5/z", http.HandlerFunc(dd))
	w1, w2 := wr{chi.NewRouter()}, wr{chi.NewRouter()}
	w1.Get("/a", aa)
	w2.Get("/b", bb)
	c.Mount("/c7", w1)
	c.Mount("/c8", w2)
	n := chi.NewRouter()
	n.Get("/a", aa)
	n.NotFound(dd)
	c.Mount("/c9", n)
	return c
}

func gins() http.Handler {
	e := gin.New()
	g := e.Group("/v")
	g.GET("/x", ga).POST("/x", gb)
	regg(e, gt{"/w/a", ga}, gt{"/w/b", gb})
	regg(g, gt{"/a", gb})
	e.NoRoute(gb)
	return e
}

func gorillas() http.Handler {
	r := mux.NewRouter()
	a := r.HandleFunc("/r/a", aa)
	a.Methods("GET")
	r.HandleFunc("/r/b", bb).Methods("GET", "PUT")
	r.NotFoundHandler = http.HandlerFunc(dd)
	return r
}

func echos() http.Handler {
	e := echo.New()
	e.GET("/e/a", ea)
	e.RouteNotFound("/e/*", eb)
	return e
}

func main() {
	all := http.NewServeMux()
	all.Handle("/std/", http.StripPrefix("/std", std()))
	all.Handle("/chi/", http.StripPrefix("/chi", other()))
	all.Handle("/gin/", http.StripPrefix("/gin", gins()))
	all.Handle("/mux/", http.StripPrefix("/mux", gorillas()))
	all.Handle("/echo/", http.StripPrefix("/echo", echos()))
	for _, q := range os.Args[1:] {
		method, path, _ := strings.Cut(q, " ")
		w := httptest.NewRecorder()
		all.ServeHTTP(w, httptest.NewRequest(method, strings.ReplaceAll(path, "SPACE", "%20"), nil))
		fmt.Printf("%s\t%s\n", q, strings.TrimSpace(w.Body.String()))
	}
}
