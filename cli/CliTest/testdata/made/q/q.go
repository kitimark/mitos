package q

import (
	"net/http"
	"net/http/httptest"

	"github.com/julienschmidt/httprouter"
)

func three(w http.ResponseWriter, r *http.Request, _ httprouter.Params) {}
func hit(h http.Handler, r *http.Request) {
	h.ServeHTTP(httptest.NewRecorder(), r.WithContext(r.Context()))
}
func behind() {
	m := httprouter.New()
	m.GET("/three", three)
	hit(m, httptest.NewRequest("GET", "/three", nil))
}
