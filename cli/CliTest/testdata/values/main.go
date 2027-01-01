package main

import (
	"fmt"
	"net/http"
	"net/http/httptest"
	"os"
	"strings"
)

func one(w http.ResponseWriter, _ *http.Request)   { fmt.Fprint(w, "shop.one") }
func two(w http.ResponseWriter, _ *http.Request)   { fmt.Fprint(w, "shop.two") }
func three(w http.ResponseWriter, _ *http.Request) { fmt.Fprint(w, "shop.three") }

type row struct {
	path string
	h    http.HandlerFunc
}

// all registers a table that somebody else has.
func all(m *http.ServeMux, prefix string, rows ...row) {
	for _, x := range rows {
		m.HandleFunc(prefix+x.path, x.h)
	}
}

type part interface {
	add(m *http.ServeMux, path string)
}
type first struct{}
type second struct{ h http.HandlerFunc }

func (first) add(m *http.ServeMux, path string)    { m.HandleFunc(path, one) }
func (s second) add(m *http.ServeMux, path string) { m.HandleFunc(path, s.h) }

func router() *http.ServeMux {
	m := http.NewServeMux()
	m.HandleFunc("/here", one)
	all(m, "/v1", row{"/one", one}, row{"/two", two})
	all(m, "/v2", row{"/one", three})
	all(m, "/v3")
	rows := []row{{"/index/one", one}, {"/index/two", two}}
	for i := range rows {
		m.HandleFunc(rows[i].path, rows[i].h)
	}
	byPath := map[string]http.HandlerFunc{"/map/one": one}
	byPath["/map/two"] = two
	for path := range byPath {
		m.HandleFunc(path, byPath[path])
	}
	var a, b part = first{}, second{three}
	a.add(m, "/part/a")
	b.add(m, "/part/b")
	path, h := "/late/one", http.HandlerFunc(one)
	m.HandleFunc(path, h)
	path, h = "/late/two", two
	m.HandleFunc(path, h)
	return m
}

func main() {
	m := router()
	for _, q := range os.Args[1:] {
		method, path, _ := strings.Cut(q, " ")
		w := httptest.NewRecorder()
		m.ServeHTTP(w, httptest.NewRequest(method, path, nil))
		fmt.Printf("%s\t%s\n", q, w.Body)
	}
}
