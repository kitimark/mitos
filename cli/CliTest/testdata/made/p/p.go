package p

import (
	"net/http"
	"net/http/httptest"

	"github.com/julienschmidt/httprouter"
)

func one(w http.ResponseWriter, r *http.Request)                      {}
func two(w http.ResponseWriter, r *http.Request, _ httprouter.Params) {}
func hit(h http.Handler, r *http.Request)                             { h.ServeHTTP(httptest.NewRecorder(), r) }

func own() {
	m := http.NewServeMux()
	m.HandleFunc("/one", one)
	m.ServeHTTP(httptest.NewRecorder(), httptest.NewRequest("GET", "/one", nil))
}
func strange() {
	m := httprouter.New()
	m.GET("/two", two)
	m.ServeHTTP(httptest.NewRecorder(), httptest.NewRequest("GET", "/two", nil))
}
