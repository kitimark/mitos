// One function around many handlers. A request runs its own handler and what the function runs besides, and no handler of another route.
package main

import (
	"fmt"
	"net/http"
	"net/http/httptest"
	"os"
	"sort"
	"strings"
	"time"

	"github.com/go-chi/chi/v5"
)

type H = http.Handler
type W = http.ResponseWriter
type Q = *http.Request

// What one request ran.
var ran map[string]bool

func h01()   { ran["h01"] = true }
func h02()   { ran["h02"] = true }
func h03()   { ran["h03"] = true }
func h04()   { ran["h04"] = true }
func h05()   { ran["h05"] = true }
func h06()   { ran["h06"] = true }
func h07()   { ran["h07"] = true }
func h08()   { ran["h08"] = true }
func h09()   { ran["h09"] = true }
func h10()   { ran["h10"] = true }
func h11()   { ran["h11"] = true }
func h12()   { ran["h12"] = true }
func h13()   { ran["h13"] = true }
func deny()  { ran["deny"] = true }
func cfged() { ran["cfged"] = true }
func other() { ran["other"] = true }

// A second handler that the middleware has itself.
func guard(next H) H {
	no := http.HandlerFunc(func(w W, r Q) { deny() })
	return http.HandlerFunc(func(w W, r Q) {
		if r.Header.Get("x") == "" {
			no.ServeHTTP(w, r)
			return
		}
		next.ServeHTTP(w, r)
	})
}

// It hands on in a closure.
func inner(next H) H {
	return http.HandlerFunc(func(w W, r Q) {
		do := func() { next.ServeHTTP(w, r) }
		do()
	})
}

// A struct with the handler.
type mw struct{ next H }

func (m mw) ServeHTTP(w W, r Q) { m.next.ServeHTTP(w, r) }

// Through the library.
func slow(next H) H { return http.TimeoutHandler(next, time.Second, "") }

// Middleware that is made with something.
func with(f func()) func(H) H {
	return func(next H) H {
		return http.HandlerFunc(func(w W, r Q) { f(); next.ServeHTTP(w, r) })
	}
}

// The handler of another route comes by a variable.
var last H

func keep(next H) H {
	last = next
	return http.HandlerFunc(func(w W, r Q) { last.ServeHTTP(w, r) })
}

// The next one is changed on the way.
func swap(next H) H {
	if time.Now().Unix() > 1 {
		next = http.HandlerFunc(func(w W, r Q) { other() })
	}
	return http.HandlerFunc(func(w W, r Q) { next.ServeHTTP(w, r) })
}

func main() {
	m := http.NewServeMux()
	m.Handle("/1", guard(http.HandlerFunc(func(W, Q) { h01() })))
	m.Handle("/2", guard(inner(http.HandlerFunc(func(W, Q) { h02() }))))
	m.Handle("/3", inner(http.HandlerFunc(func(W, Q) { h03() })))
	m.Handle("/4", mw{http.HandlerFunc(func(W, Q) { h04() })})
	m.Handle("/5", mw{guard(http.HandlerFunc(func(W, Q) { h05() }))})
	m.Handle("/6", slow(http.HandlerFunc(func(W, Q) { h06() })))
	m.Handle("/7", with(cfged)(http.HandlerFunc(func(W, Q) { h07() })))
	m.Handle("/8", with(other)(guard(http.HandlerFunc(func(W, Q) { h08() }))))
	m.Handle("/9", keep(http.HandlerFunc(func(W, Q) { h09() })))
	m.Handle("/10", keep(http.HandlerFunc(func(W, Q) { h10() })))
	m.Handle("/11", swap(http.HandlerFunc(func(W, Q) { h11() })))
	c := chi.NewRouter()
	c.Use(guard, with(cfged))
	c.Get("/12", func(W, Q) { h12() })
	c.Group(func(r chi.Router) {
		r.Use(swap)
		r.Get("/13", func(W, Q) { h13() })
	})
	m.Handle("/", c)
	if len(os.Args) == 1 {
		http.ListenAndServe(":1", m)
	}
	// What really runs, for each path: the test compares it with the answer.
	for _, path := range os.Args[1:] {
		ran = map[string]bool{}
		for _, x := range []string{"", "x"} {
			r := httptest.NewRequest("GET", path, nil)
			r.Header.Set("x", x)
			m.ServeHTTP(httptest.NewRecorder(), r)
		}
		var names []string
		for n := range ran {
			names = append(names, n)
		}
		sort.Strings(names)
		fmt.Println(path, strings.Join(names, " "))
	}
}
