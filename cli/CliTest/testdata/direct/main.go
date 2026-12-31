package main

import (
	"fmt"
	"net/http"
	"net/http/httptest"
	"os"
	"strings"
)

func list(w http.ResponseWriter, _ *http.Request)  { fmt.Fprint(w, "shop.list") }
func item(w http.ResponseWriter, _ *http.Request)  { fmt.Fprint(w, "shop.item") }
func files(w http.ResponseWriter, _ *http.Request) { fmt.Fprint(w, "shop.files") }
func other(w http.ResponseWriter, _ *http.Request) { fmt.Fprint(w, "shop.other") }

type page struct{}

func (page) ServeHTTP(w http.ResponseWriter, _ *http.Request) { fmt.Fprint(w, "shop.page.ServeHTTP") }

const prefix = "/v1"

// Late is for another program. Nothing here says which path it gets.
func Late(m *http.ServeMux, path string) { m.HandleFunc(path, other) }

func main() {
	m := http.NewServeMux()
	m.HandleFunc("GET /items", list)
	m.HandleFunc("GET "+prefix+"/items/{id}", item)
	m.HandleFunc("/files/", files)
	m.Handle("/page", page{})
	path := "/first"
	m.HandleFunc(path, list)
	path = "/second"
	m.HandleFunc(path, item)
	for _, q := range os.Args[1:] {
		method, path, _ := strings.Cut(q, " ")
		w := httptest.NewRecorder()
		m.ServeHTTP(w, httptest.NewRequest(method, path, nil))
		fmt.Printf("%s\t%s\n", q, w.Body)
	}
}
