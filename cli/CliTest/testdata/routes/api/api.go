package api

import "net/http"

type API struct{ rules []string }

func (a *API) list(w http.ResponseWriter, _ *http.Request)   { w.Write([]byte("api.API.list")) }
func (a *API) get(w http.ResponseWriter, _ *http.Request)    { w.Write([]byte("api.API.get")) }
func (a *API) add(w http.ResponseWriter, _ *http.Request)    { w.Write([]byte("api.API.add")) }
func (a *API) files(w http.ResponseWriter, _ *http.Request)  { w.Write([]byte("api.API.files")) }
func (a *API) remove(w http.ResponseWriter, _ *http.Request) { w.Write([]byte("api.API.remove")) }

type result struct{ text string }

func (a *API) stats(*http.Request) result  { return result{"api.API.stats"} }
func (a *API) health(*http.Request) result { return result{"api.API.health"} }

// Register is called with a router that stands below /api/v1.
func (a *API) Register(m *http.ServeMux) {
	wrap := func(f func(*http.Request) result) http.HandlerFunc {
		return func(w http.ResponseWriter, r *http.Request) { w.Write([]byte(f(r).text)) }
	}
	m.HandleFunc("GET /items", a.list)
	m.HandleFunc("POST /items", logged(a.add))
	m.HandleFunc("GET /items/{id}", a.get)
	m.HandleFunc("GET /items/{id}/files/{path...}", a.files)
	m.HandleFunc("DELETE shop.example/items/{id}", a.remove)
	m.Handle("/stats", wrap(a.stats))
	m.Handle("/health", wrap(a.health))
}

func logged(h http.HandlerFunc) http.HandlerFunc {
	return func(w http.ResponseWriter, r *http.Request) { h(w, r) }
}
