package main

import (
	"fmt"
	"net/http"
	"net/http/httptest"
	"os"
	"strings"
)

type store struct{}

func newStore() *store         { return &store{} }
func (s *store) Rules() string { return "rules" }

// These give a handler. The code at the route calls them, and they are what people ask about.

func planHandler(s *store) http.HandlerFunc {
	return func(w http.ResponseWriter, _ *http.Request) { fmt.Fprint(w, "plan ", s.Rules()) }
}
func byName(s *store) http.HandlerFunc { return s.serve }

type page struct{ s *store }

func newPage(s *store) http.Handler     { return &page{s} }
func newExact(s *store) *page           { return &page{s} }
func (s *store) made() http.HandlerFunc { return inner(s) }
func inner(s *store) http.HandlerFunc {
	return func(w http.ResponseWriter, _ *http.Request) { fmt.Fprint(w, "made") }
}

func (s *store) serve(w http.ResponseWriter, _ *http.Request)    { fmt.Fprint(w, "name") }
func (p *page) ServeHTTP(w http.ResponseWriter, _ *http.Request) { fmt.Fprint(w, "page") }

type maker interface{ handler() http.Handler }
type first struct{ s *store }
type second struct{ s *store }

func (f first) handler() http.Handler  { return newPage(f.s) }
func (f second) handler() http.Handler { return planHandler(f.s) }

func wrap(h http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { h.ServeHTTP(w, r) })
}
func check(role string) func(http.Handler) http.Handler {
	return func(h http.Handler) http.Handler {
		return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { h.ServeHTTP(w, r) })
	}
}

func (s *store) list(w http.ResponseWriter, _ *http.Request) { fmt.Fprint(w, "list") }

func routes(s *store) *http.ServeMux {
	m := http.NewServeMux()
	m.HandleFunc("GET /api/plan", planHandler(s))
	m.Handle("GET /api/wrapped", wrap(planHandler(s)))
	m.HandleFunc("GET /api/name", byName(s))
	m.Handle("GET /api/page", newPage(s))
	exact := newExact(s)
	m.Handle("GET /api/exact", exact)
	m.HandleFunc("GET /api/made", s.made())
	m.Handle("GET /api/list", check("admin")(http.HandlerFunc(s.list)))
	var a, b maker = first{s}, second{s}
	m.Handle("GET /api/first", a.handler())
	m.Handle("GET /api/second", b.handler())
	return m
}

func main() {
	m := routes(newStore())
	for _, q := range os.Args[1:] {
		method, path, _ := strings.Cut(q, " ")
		w := httptest.NewRecorder()
		m.ServeHTTP(w, httptest.NewRequest(method, path, nil))
		fmt.Printf("%s\t%s\n", q, w.Body)
	}
}
