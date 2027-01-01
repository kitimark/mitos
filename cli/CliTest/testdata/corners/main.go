package main

import (
	"fmt"
	"net/http"
	"net/http/httptest"
	"os"
	"slices"
	"sort"
	"strings"

	"github.com/go-chi/chi/v5"
	"github.com/gorilla/mux"
)

func answer(w http.ResponseWriter, name string) { fmt.Fprint(w, name) }

func aa(w http.ResponseWriter, _ *http.Request) { answer(w, "aa") }
func bb(w http.ResponseWriter, _ *http.Request) { answer(w, "bb") }
func cc(w http.ResponseWriter, _ *http.Request) { answer(w, "cc") }
func dd(w http.ResponseWriter, _ *http.Request) { answer(w, "dd") }

func lg(h http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { h.ServeHTTP(w, r) })
}

type G struct {
	m   *http.ServeMux
	pre string
	mws []int
}

func (g *G) Group(p string) *G { return &G{m: g.m, pre: g.pre + p, mws: g.mws} }
func (g *G) Get(p string, h http.Handler) {
	for range g.mws {
		h = lg(h)
	}
	g.m.Handle(g.pre+p, h)
}

func one() http.Handler {
	m := http.NewServeMux()
	g := &G{m: m, mws: []int{1}}
	g.Group("/a").Group("/b").Get("/x", http.HandlerFunc(aa))
	g.Get("/x", http.HandlerFunc(bb))
	return m
}

func reg(m *http.ServeMux, p string, admin bool) {
	h := aa
	if admin {
		h = bb
	}
	m.HandleFunc(p, h)
}

type row struct {
	p       string
	h       http.HandlerFunc
	on, off bool
}

func api(m *http.ServeMux, pre string, ro bool) {
	m.HandleFunc("GET "+pre, aa)
	if !ro {
		m.HandleFunc("PUT "+pre, bb)
	}
}
func byKind(m *http.ServeMux, p, kind string) {
	h := dd
	switch kind {
	case "a":
		h = aa
		fallthrough
	case "b":
		h = bb
	case "c":
		h = cc
	}
	m.HandleFunc(p, h)
}
func two() http.Handler {
	m := http.NewServeMux()
	reg(m, "/r/user", false)
	reg(m, "/r/admin", true)
	for _, r := range []row{{"/t/a", aa, true, false}, {"/t/b", bb, false, false}, {"/t/c", cc, true, true}} {
		if r.off {
			continue
		}
		if r.on {
			m.HandleFunc(r.p+"/on", r.h)
		} else {
			m.HandleFunc(r.p+"/not", r.h)
		}
	}
	api(m, "/ro", true)
	api(m, "/rw", false)
	byKind(m, "/k/a", "a")
	byKind(m, "/k/b", "b")
	byKind(m, "/k/c", "c")
	byKind(m, "/k/d", "d")
	return m
}

type B struct {
	p string
	h http.HandlerFunc
}

func P(p string) *B                   { return &B{p: p} }
func (b *B) To(h http.HandlerFunc) *B { b.h = h; return b }
func (b *B) At(p string) *B           { b.p = p; return b }
func (b *B) On(m *http.ServeMux)      { m.HandleFunc(b.p, b.h) }

func three() http.Handler {
	m := http.NewServeMux()
	P("/x").To(aa).On(m)
	P("/y").To(bb).On(m)
	P("/z").At("/zz").To(cc).On(m)
	return m
}

func four() http.Handler {
	m := http.NewServeMux()
	ps := []string{"/s/b", "/s/a"}
	sort.Strings(ps)
	m.HandleFunc(ps[0], aa)
	rs := []row{{"/s/d", dd, false, false}, {"/s/c", cc, false, false}}
	sort.Slice(rs, func(i, j int) bool { return rs[i].p < rs[j].p })
	m.HandleFunc(rs[0].p+"/first", rs[0].h)
	qs := []row{{"/s/f", aa, false, false}, {"/s/e", bb, false, false}}
	slices.SortFunc(qs, func(a, b row) int { return strings.Compare(a.p, b.p) })
	m.HandleFunc(qs[0].p+"/low", qs[0].h)
	for _, r := range qs {
		m.HandleFunc(r.p, r.h)
	}
	return m
}

func five() http.Handler {
	r := mux.NewRouter()
	r.HandleFunc("/g/a", aa).Methods("GET")
	r.Methods("OPTIONS").HandlerFunc(bb)
	q := r.Path("/g/f")
	q.Methods("POST")
	q.HandlerFunc(aa)
	q2 := r.Path("/g/h")
	q2.HandlerFunc(dd)
	q2.Methods("POST")
	r.NewRoute().HandlerFunc(cc)
	return r
}

func six() http.Handler {
	r := chi.NewRouter()
	r.Get("/c/a", aa)
	r.MethodNotAllowed(dd)
	return r
}

func main() {
	all := http.NewServeMux()
	all.Handle("/one/", http.StripPrefix("/one", one()))
	all.Handle("/two/", http.StripPrefix("/two", two()))
	all.Handle("/three/", http.StripPrefix("/three", three()))
	all.Handle("/four/", http.StripPrefix("/four", four()))
	all.Handle("/five/", http.StripPrefix("/five", five()))
	all.Handle("/six/", http.StripPrefix("/six", six()))
	for _, q := range os.Args[1:] {
		method, path, _ := strings.Cut(q, " ")
		w := httptest.NewRecorder()
		all.ServeHTTP(w, httptest.NewRequest(method, path, nil))
		fmt.Printf("%s\t%s\n", q, strings.TrimSpace(w.Body.String()))
	}
}
