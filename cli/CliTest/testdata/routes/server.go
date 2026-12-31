package main

import (
	"fmt"
	"net/http"
	"os"
	"strings"

	"shop/api"
)

const base = "/api"

type server struct {
	mux    *http.ServeMux
	prefix string
}

// handle is a helper, so each path has to stay with its own handler.
func (s *server) handle(path string, h http.HandlerFunc) { s.mux.HandleFunc(s.prefix+path, h) }

func home(w http.ResponseWriter, _ *http.Request)   { w.Write([]byte("shop.home")) }
func about(w http.ResponseWriter, _ *http.Request)  { w.Write([]byte("shop.about")) }
func exact(w http.ResponseWriter, _ *http.Request)  { w.Write([]byte("shop.exact")) }
func a(w http.ResponseWriter, _ *http.Request)      { w.Write([]byte("shop.a")) }
func b(w http.ResponseWriter, _ *http.Request)      { w.Write([]byte("shop.b")) }
func hidden(w http.ResponseWriter, _ *http.Request) { w.Write([]byte("shop.hidden")) }

type page struct{ title string }

func (p page) ServeHTTP(w http.ResponseWriter, _ *http.Request) {
	w.Write([]byte("shop.page.ServeHTTP"))
}

func newHandler() http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, _ *http.Request) { w.Write([]byte("shop.newHandler.func1")) })
}

func auth(next http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { next.ServeHTTP(w, r) })
}

type app struct{ *http.ServeMux }

func build() http.Handler {
	s := &server{mux: http.NewServeMux(), prefix: "/web"}
	s.handle("/home", home)
	s.handle("/about", about)
	s.mux.HandleFunc("/exact/{$}", exact)
	s.mux.Handle("/page", page{"x"})
	s.mux.Handle("/made", newHandler())
	for _, r := range []struct {
		path string
		h    http.HandlerFunc
	}{{"/table/a", a}, {"/table/b", b}} {
		s.mux.HandleFunc(r.path, r.h)
	}
	v1 := http.NewServeMux()
	(&api.API{}).Register(v1)
	s.mux.Handle(base+"/v1/", http.StripPrefix(base+"/v1", auth(v1)))
	in := app{http.NewServeMux()}
	in.HandleFunc("/inner/x", a)
	in.HandleFunc("/other", hidden) // the router around it gives it only what is below /inner/
	s.mux.Handle("/inner/", in)
	s.mux.HandleFunc(fmt.Sprintf("/v%d/%s", 2, "b"), b)
	if name := os.Getenv("SHOP"); name != "" {
		s.mux.HandleFunc("/"+name+"/late", b)
	}
	s.mux.HandleFunc("/static/", home)
	return auth(s.mux)
}

func main() {
	if len(os.Args) == 1 {
		http.ListenAndServe(":0", build())
	}
	h := build()
	for _, q := range os.Args[1:] {
		method, path, _ := strings.Cut(q, " ")
		r, _ := http.NewRequest(method, "http://shop.example"+path, nil)
		w := &answer{header: http.Header{}}
		h.ServeHTTP(w, r)
		fmt.Printf("%s\t%s\n", q, w.text)
	}
}

// answer keeps what a handler writes: its own name.
type answer struct {
	header http.Header
	text   string
}

func (a *answer) Header() http.Header         { return a.header }
func (a *answer) Write(b []byte) (int, error) { a.text += string(b); return len(b), nil }
func (a *answer) WriteHeader(int)             {}
