// Command shop registers routes with five routers and answers the requests in its arguments, such as `chi GET /users/7`. A handler writes its own name.
package main

import (
	"fmt"
	"net/http"
	"net/http/httptest"
	"os"
	"strings"

	"github.com/gin-gonic/gin"
	"github.com/go-chi/chi/v5"
	"github.com/gorilla/mux"
	"github.com/labstack/echo/v4"
	"github.com/prometheus/common/route"
)

func list(w http.ResponseWriter, _ *http.Request)   { w.Write([]byte("shop.list")) }
func one(w http.ResponseWriter, _ *http.Request)    { w.Write([]byte("shop.one")) }
func add(w http.ResponseWriter, _ *http.Request)    { w.Write([]byte("shop.add")) }
func files(w http.ResponseWriter, _ *http.Request)  { w.Write([]byte("shop.files")) }
func health(w http.ResponseWriter, _ *http.Request) { w.Write([]byte("shop.health")) }
func deep(w http.ResponseWriter, _ *http.Request)   { w.Write([]byte("shop.deep")) }

func log(next http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { next.ServeHTTP(w, r) })
}

func withChi() http.Handler {
	r := chi.NewRouter()
	r.Use(log)
	r.Get("/chi/health", health)
	r.Route("/chi/users", func(r chi.Router) {
		r.Get("/", list)
		r.With(log).Post("/", add)
		r.Route("/{id}", func(r chi.Router) {
			r.Get("/", one)
			r.Method(http.MethodPut, "/name", http.HandlerFunc(add))
		})
	})
	r.Group(func(r chi.Router) { r.Get("/chi/files/*", files) })
	r.Mount("/chi/admin", admin())
	inner := http.NewServeMux() // it sees the whole path
	inner.HandleFunc("/chi/std/x", deep)
	r.Mount("/chi/std", inner)
	return r
}

func admin() http.Handler {
	r := chi.NewRouter()
	r.Get("/deep/{id:[0-9]+}", deep)
	r.Handle("/any", http.HandlerFunc(health))
	return r
}

func withGorilla() http.Handler {
	r := mux.NewRouter()
	r.Use(log)
	r.HandleFunc("/gorilla/health", health)
	r.HandleFunc("/gorilla/users", list).Methods("GET", "HEAD").Name("users")
	r.Methods(http.MethodPost).Path("/gorilla/users").HandlerFunc(add)
	s := r.PathPrefix("/gorilla/v2").Subrouter()
	s.HandleFunc("/users/{id:[a-z]+}", one).Methods("GET")
	s.Handle("/files/{path:.*}", http.HandlerFunc(files))
	r.PathPrefix("/gorilla/static/").Handler(http.StripPrefix("/gorilla/static", http.HandlerFunc(deep)))
	return r
}

func ginList(c *gin.Context)  { c.Writer.WriteString("shop.ginList") }
func ginOne(c *gin.Context)   { c.Writer.WriteString("shop.ginOne") }
func ginAdd(c *gin.Context)   { c.Writer.WriteString("shop.ginAdd") }
func ginFiles(c *gin.Context) { c.Writer.WriteString("shop.ginFiles") }

func withGin() http.Handler {
	gin.SetMode(gin.ReleaseMode)
	r := gin.New()
	r.GET("/gin/health", gin.WrapF(health))
	v1 := r.Group("/gin/v1")
	users(v1.Group("users"))
	v1.GET("files/*path", ginFiles)
	return r
}

func users(g *gin.RouterGroup) {
	g.GET("", ginList)
	g.GET("/:id", ginOne)
	g.Handle("PATCH", "/:id", ginAdd)
	g.Any("/:id/all", ginAdd)
}

type api struct{ store map[string]string }

func (a *api) list(c echo.Context) error { return c.String(200, "shop.api.list") }
func (a *api) one(c echo.Context) error  { return c.String(200, "shop.api.one") }
func (a *api) add(c echo.Context) error  { return c.String(200, "shop.api.add") }

func guard(next echo.HandlerFunc) echo.HandlerFunc {
	return func(c echo.Context) error { return next(c) }
}

func withEcho() http.Handler {
	e := echo.New()
	a := &api{}
	e.GET("/echo/health", echo.WrapHandler(http.HandlerFunc(health)))
	g := e.Group("/echo/v1", guard)
	g.GET("/users", a.list)
	g.GET("/users/:id", a.one, guard)
	g.Add(http.MethodPost, "/users", a.add)
	g.Match([]string{"PUT", "PATCH"}, "/users/:id", a.add)
	e.Any("/echo/files/*", echo.WrapHandler(http.StripPrefix("/echo/files", http.HandlerFunc(files))))
	return e
}

// getter is an interface of this program that a router fits.
type getter interface {
	Get(string, http.HandlerFunc)
}

func withRoute() http.Handler {
	r := route.New().WithInstrumentation(func(_ string, h http.HandlerFunc) http.HandlerFunc { return h })
	r.Get("/route/health", health)
	r = r.WithPrefix("/route/v1")
	r.Get("/label/:name/values", one)
	r.Del("/label/:name", add)
	register(r)
	return r
}

func register(r getter) { r.Get("/files/*path", files) }

func main() {
	all := http.NewServeMux()
	all.Handle("/chi/", withChi())
	all.Handle("/gorilla/", withGorilla())
	all.Handle("/gin/", withGin())
	all.Handle("/echo/", withEcho())
	all.Handle("/route/", withRoute())
	for _, q := range os.Args[1:] {
		method, path, _ := strings.Cut(q, " ")
		w := httptest.NewRecorder()
		all.ServeHTTP(w, httptest.NewRequest(method, path, nil))
		fmt.Printf("%s\t%s\n", q, strings.TrimSpace(w.Body.String()))
	}
}
