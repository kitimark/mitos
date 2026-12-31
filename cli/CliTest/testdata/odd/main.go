// Command odd registers routes in ways that are easy to take for something else, and answers the requests in its arguments.
package main

import (
	"fmt"
	"net/http"
	"net/http/httptest"
	"os"
	"strings"
)

var got string

func h1(http.ResponseWriter, *http.Request) { got = "odd.h1" }
func h2(http.ResponseWriter, *http.Request) { got = "odd.h2" }

type route struct {
	path string
	h    http.HandlerFunc
}
type server struct {
	mux    *http.ServeMux
	prefix string
}

func (s *server) add(p string, h http.HandlerFunc) { s.mux.HandleFunc(s.prefix+p, h) }

func fill(m map[string]http.HandlerFunc) { m["/filled"] = h2 }
func change(rs []route)                  { rs[0].path = "/changed" }
func replace(rs []route)                 { rs[0] = route{"/replaced", h1} }
func setText(p *string)                  { *p = "/set" }

func rewrite(next http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		r.URL.Path = strings.TrimPrefix(r.URL.Path, "/old")
		next.ServeHTTP(w, r)
	})
}

type bySelf struct{ next http.Handler }

func (b bySelf) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	if r.URL.Path == "/self" {
		h2(w, r)
		return
	}
	b.next.ServeHTTP(w, r)
}

func main() {
	m := http.NewServeMux()
	// 1 a map that a function fills
	ms := map[string]http.HandlerFunc{"/literal": h1}
	fill(ms)
	for p, f := range ms {
		m.HandleFunc(p, f)
	}
	// 2 a list that a function changes
	rs := []route{{"/first", h1}, {"/second", h2}}
	replace(rs)
	for _, r := range rs {
		m.HandleFunc(r.path, r.h)
	}
	// 3 a text behind a pointer
	p := "/unset"
	setText(&p)
	m.HandleFunc(p, h1)
	// 4 two servers of one type
	(&server{mux: m}).add("/bare", h1)
	(&server{mux: m, prefix: "/pre"}).add("/x", h1)
	a, b := &server{mux: m}, &server{mux: m}
	a.prefix, b.prefix = "/sa", "/sb"
	a.add("/1", h1)
	b.add("/2", h2)
	// 5 an encoded text
	m.HandleFunc("/e/a%3Ab", h1)
	m.HandleFunc("/e/a%2Fb", h1)
	// 6 a middleware that changes the path
	in := http.NewServeMux()
	in.HandleFunc("/rw", h1)
	m.Handle("/old/", rewrite(in))
	// 7 StripPrefix as a value, and one with a / at its end
	strip := http.StripPrefix
	in2 := http.NewServeMux()
	in2.HandleFunc("/st", h1)
	m.Handle("/kept/", strip("/kept", in2))
	in3 := http.NewServeMux()
	in3.HandleFunc("/sl", h1)
	m.Handle("/slash/", http.StripPrefix("/slash/", in3))
	// 8 a closure that writes a variable
	c := "/before"
	set := func() { c = "/after" }
	set()
	m.HandleFunc(c, h2)
	// 9 a map with a key that is added
	mk := map[string]http.HandlerFunc{}
	mk["/key"] = h2
	for p, f := range mk {
		m.HandleFunc(p, f)
	}
	srv := http.Server{Handler: bySelf{m}}
	for _, q := range os.Args[1:] {
		got = ""
		method, path, _ := strings.Cut(q, " ")
		srv.Handler.ServeHTTP(httptest.NewRecorder(), httptest.NewRequest(method, path, nil))
		fmt.Printf("%s\t%s\n", q, got)
	}
}
