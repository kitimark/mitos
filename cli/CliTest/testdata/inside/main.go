package main

import (
	"fmt"
	"net/http"
	"net/http/httptest"
	"os"
	"strings"

	"github.com/go-chi/chi/v5"
)

type app struct{ *http.ServeMux }
type srv struct{ chi.Router }
type reg interface {
	HandleFunc(string, func(http.ResponseWriter, *http.Request))
}

func a(w http.ResponseWriter, _ *http.Request) { w.Write([]byte("shop.a")) }
func b(w http.ResponseWriter, _ *http.Request) { w.Write([]byte("shop.b")) }
func add(r reg)                                { r.HandleFunc("/in/a", a) }
func more(r chi.Router)                        { r.Get("/b", b) }

func main() {
	m := http.NewServeMux()
	in := app{http.NewServeMux()}
	add(in)
	m.Handle("/in/", in)
	s := srv{chi.NewRouter()}
	more(s)
	m.Handle("/c/", http.StripPrefix("/c", s))
	for _, q := range os.Args[1:] {
		method, path, _ := strings.Cut(q, " ")
		w := httptest.NewRecorder()
		m.ServeHTTP(w, httptest.NewRequest(method, path, nil))
		fmt.Printf("%s\t%s\n", q, w.Body)
	}
}
