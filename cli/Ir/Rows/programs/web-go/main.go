// Each router with its forms of a route. It prints which handler a request comes to. `web.py` asks the rows for the same.
package main

import (
	"context"
	"fmt"
	"net/http"
	"net/http/httptest"
	"strings"

	"github.com/gin-gonic/gin"
	"github.com/go-chi/chi/v5"
	"github.com/gorilla/mux"
	"github.com/labstack/echo/v4"
)

var ran []string

func muxA(http.ResponseWriter, *http.Request)       { ran = append(ran, "muxA") }
func muxB(http.ResponseWriter, *http.Request)       { ran = append(ran, "muxB") }
func muxBelow(http.ResponseWriter, *http.Request)   { ran = append(ran, "muxBelow") }
func muxInner(http.ResponseWriter, *http.Request)   { ran = append(ran, "muxInner") }
func chiA(http.ResponseWriter, *http.Request)       { ran = append(ran, "chiA") }
func chiB(http.ResponseWriter, *http.Request)       { ran = append(ran, "chiB") }
func chiMounted(http.ResponseWriter, *http.Request) { ran = append(ran, "chiMounted") }
func chiRest(http.ResponseWriter, *http.Request)    { ran = append(ran, "chiRest") }
func gorA(http.ResponseWriter, *http.Request)       { ran = append(ran, "gorA") }
func gorB(http.ResponseWriter, *http.Request)       { ran = append(ran, "gorB") }
func gorC(http.ResponseWriter, *http.Request)       { ran = append(ran, "gorC") }
func ginA(*gin.Context)                             { ran = append(ran, "ginA") }
func ginB(*gin.Context)                             { ran = append(ran, "ginB") }
func ginRest(*gin.Context)                          { ran = append(ran, "ginRest") }
func ginAround(*gin.Context)                        { ran = append(ran, "ginAround") }
func echoA(echo.Context) error                      { ran = append(ran, "echoA"); return nil }
func echoB(echo.Context) error                      { ran = append(ran, "echoB"); return nil }

func chiAround(next http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { around(); next.ServeHTTP(w, r) })
}
func around() { ran = append(ran, "around") }
func echoAround(next echo.HandlerFunc) echo.HandlerFunc {
	return func(c echo.Context) error { aroundEcho(); return next(c) }
}
func aroundEcho() { ran = append(ran, "aroundEcho") }

func netMux() http.Handler {
	m, inner := http.NewServeMux(), http.NewServeMux()
	m.HandleFunc("GET /mux/a", muxA)
	m.Handle("/mux/b/{id}", http.HandlerFunc(muxB))
	m.HandleFunc("/mux/below/", muxBelow)
	inner.HandleFunc("/x", muxInner)
	m.Handle("/mux/in/", http.StripPrefix("/mux/in", inner))
	return m
}

func chiMux() http.Handler {
	r := chi.NewRouter()
	r.Use(chiAround)
	r.Get("/chi/a", chiA)
	r.Route("/chi/r", func(r chi.Router) { r.Post("/{id:[0-9]+}/b", chiB) })
	sub := chi.NewRouter()
	sub.Method("PUT", "/m", http.HandlerFunc(chiMounted))
	r.Mount("/chi/sub", sub)
	r.Get("/chi/files/*", chiRest)
	return r
}

func gorMux() http.Handler {
	r := mux.NewRouter()
	r.HandleFunc("/gor/a/{id}", gorA).Methods("GET")
	s := r.PathPrefix("/gor/s").Subrouter()
	s.Handle("/b", http.HandlerFunc(gorB)).Methods("DELETE")
	r.Methods("POST").Path("/gor/c").HandlerFunc(gorC)
	return r
}

func ginMux() http.Handler {
	gin.SetMode(gin.ReleaseMode)
	r := gin.New()
	r.GET("/gin/a/:id", ginA)
	g := r.Group("/gin/g", ginAround)
	g.POST("/b", ginB)
	r.Any("/gin/files/*path", ginRest)
	return r
}

func echoMux() http.Handler {
	e := echo.New()
	e.Use(echoAround)
	e.GET("/echo/a/:id", echoA)
	e.Group("/echo/g").Add("PATCH", "/b", echoB)
	return e
}

func main() {
	for _, t := range []struct {
		h    http.Handler
		asks string
	}{
		{netMux(), "GET /mux/a,POST /mux/b/7,GET /mux/below/x/y,GET /mux/in/x"},
		{chiMux(), "GET /chi/a,POST /chi/r/7/b,PUT /chi/sub/m,GET /chi/files/a/b"},
		{gorMux(), "GET /gor/a/7,DELETE /gor/s/b,POST /gor/c"},
		{ginMux(), "GET /gin/a/7,POST /gin/g/b,GET /gin/files/a/b"},
		{echoMux(), "GET /echo/a/7,PATCH /echo/g/b"},
	} {
		s := httptest.NewServer(t.h)
		for _, a := range strings.Split(t.asks, ",") {
			method, path, _ := strings.Cut(a, " ")
			ran = nil
			q, _ := http.NewRequestWithContext(context.Background(), method, s.URL+path, nil)
			if _, err := http.DefaultClient.Do(q); err != nil {
				panic(err)
			}
			fmt.Printf("%s\t%s\n", a, strings.Join(ran, " "))
		}
		s.Close()
	}
}
