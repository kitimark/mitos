package main

import (
	"go/types"
	"regexp"
	"slices"
	"strings"
)

// The routers that are known, each with its rows. A row was written from the source of the package and compared with what a program does that asks the router
// (`testdata/routers` of the suite `Routes`).

// router is a kind of router. A package can have more than one type for it, such as an interface or a part of a router.
type router struct {
	pkg   string // without `/v5`
	names []string
	rows  map[string]row
	path  func(path string) taken
	slash bool // it puts a `/` between two parts of a path
	split bool // a path can start with a method of HTTP
}

type kind int

const (
	aRoute kind = iota
	aPart       // it gives a router whose paths stand below this one, or a route that has no handler yet
	aMount      // it puts a router below a path, which that one does not see
	runs        // it gets functions that run around each handler
	allows      // it says for which methods of HTTP a route is
)

// row says where the arguments of a method stand, counted from 1. A place is 0 if there is none.
type row struct {
	kind                  kind
	verb                  string // the method of HTTP. It is empty if an argument or the path says it
	method, path, handler int
	router                int  // a function that gets the router
	below                 bool // it takes all paths below its own
	first                 bool // of `runs`: also for a path that no route has
	other                 bool // it answers a path that has a route, and none for the method
}

const gateway = "github.com/grpc-ecosystem/grpc-gateway/runtime"

// withVerbs adds a row for each method of Go that has the name of a method of HTTP.
func withVerbs(rows map[string]row, names ...string) map[string]row {
	for _, n := range names {
		verb := strings.ToUpper(n)
		if verb == "DEL" {
			verb = "DELETE"
		}
		rows[n] = row{verb: verb, path: 1, handler: 2}
	}
	return rows
}

var routers = []*router{
	{"net/http", []string{"ServeMux"}, map[string]row{
		"Handle": {path: 1, handler: 2}, "HandleFunc": {path: 1, handler: 2},
	}, muxPath, false, false},
	{"github.com/prometheus/common/route", []string{"Router"}, withVerbs(map[string]row{
		"WithPrefix": {kind: aPart, path: 1}, "WithInstrumentation": {kind: runs, handler: 1},
	}, "Get", "Post", "Put", "Del", "Options", "Head", "Query"), colonPath, false, false},
	{"github.com/gorilla/mux", []string{"Router", "Route"}, map[string]row{
		"Handle": {verb: "*", path: 1, handler: 2}, "HandleFunc": {verb: "*", path: 1, handler: 2},
		"Handler": {verb: "*", handler: 1}, "HandlerFunc": {verb: "*", handler: 1},
		"Path": {kind: aPart, path: 1}, "PathPrefix": {kind: aPart, path: 1, below: true},
		"Methods": {kind: allows, method: 1}, "Use": {kind: runs, handler: 1},
	}, bracePath, false, false},
	{"github.com/go-chi/chi", []string{"Router", "Mux"}, withVerbs(map[string]row{
		"Handle": {verb: "*", path: 1, handler: 2}, "HandleFunc": {verb: "*", path: 1, handler: 2},
		"Method": {method: 1, path: 2, handler: 3}, "MethodFunc": {method: 1, path: 2, handler: 3},
		"Mount": {kind: aMount, verb: "*", path: 1, handler: 2, below: true},
		"Route": {kind: aPart, path: 1, router: 2}, "Group": {kind: aPart, router: 1},
		"Use": {kind: runs, handler: 1, first: true}, "NotFound": {verb: "*", handler: 1, below: true}, "MethodNotAllowed": {verb: "*", handler: 1, other: true}, "With": {kind: runs, handler: 1},
	}, "Get", "Post", "Put", "Patch", "Delete", "Options", "Head", "Connect", "Trace", "Query"), bracePath, false, true},
	{"github.com/gin-gonic/gin", []string{"Engine", "RouterGroup", "IRouter", "IRoutes"}, withVerbs(map[string]row{
		"Handle": {method: 1, path: 2, handler: 3}, "Match": {method: 1, path: 2, handler: 3}, "Any": {verb: "*", path: 1, handler: 2},
		"Static": {verb: "GET", path: 1, below: true}, "StaticFS": {verb: "GET", path: 1, below: true},
		"StaticFile": {verb: "GET", path: 1}, "StaticFileFS": {verb: "GET", path: 1},
		"Group": {kind: aPart, path: 1, handler: 2}, "Use": {kind: runs, handler: 1, first: true}, "NoRoute": {verb: "*", handler: 1, below: true}, "NoMethod": {verb: "*", handler: 1, other: true},
	}, methods[1:]...), colonPath, true, false},
	{gateway, []string{"ServeMux"}, map[string]row{
		"Handle": {method: 1, path: 2, handler: 3}, "HandlePath": {method: 1, path: 2, handler: 3},
	}, gatewayPath, false, false},
	{"github.com/labstack/echo", []string{"Echo", "Group"}, withVerbs(map[string]row{
		"Add": {method: 1, path: 2, handler: 3}, "Match": {method: 1, path: 2, handler: 3}, "Any": {verb: "*", path: 1, handler: 2},
		"Static": {verb: "GET", path: 1, below: true}, "StaticFS": {verb: "GET", path: 1, below: true},
		"File": {verb: "GET", path: 1}, "FileFS": {verb: "GET", path: 1},
		"Group": {kind: aPart, path: 1, handler: 2}, "Use": {kind: runs, handler: 1, first: true}, "Pre": {kind: runs, handler: 1, first: true},
		"RouteNotFound": {verb: "*", path: 1, handler: 2},
	}, methods[1:]...), colonPath, false, false},
}

// isAt says that this router comes from the package with this path, in any major version.
func (r *router) isAt(path string) bool {
	return path == r.pkg || len(path) > len(r.pkg) && len(path) < len(r.pkg)+5 && majorVersion.ReplaceAllString(path, "") == r.pkg
}

var majorVersion = regexp.MustCompile(`/v[0-9]+\b`)

// has says that a type of this router's package has one of its names.
func (r *router) has(t types.Type) bool {
	n := named(t)
	return n != nil && n.Obj().Pkg() != nil && slices.Contains(r.names, n.Obj().Name()) && r.isAt(n.Obj().Pkg().Path())
}

// joined puts one path of a router behind another one.
func (r *router) joined(prefix, path string) string {
	if r.slash && prefix != "" && path != "" {
		return strings.TrimSuffix(prefix, "/") + "/" + strings.TrimPrefix(path, "/")
	}
	return prefix + path
}

func routerOf(t types.Type) *router {
	for _, r := range routers {
		if r.has(t) {
			return r
		}
	}
	return nil
}

// registers gives the router that a method belongs to, and its row. `http.HandleFunc` is a method of the default router.
func registers(f *types.Func) (*router, row, bool) {
	if f == nil || f.Pkg() == nil {
		return nil, row{}, false
	}
	for _, r := range routers {
		if x, ok := r.rows[f.Name()]; ok {
			if recv := f.Signature().Recv(); recv != nil && r.has(recv.Type()) || recv == nil && r.pkg == "net/http" && f.Pkg().Path() == r.pkg {
				return r, x, true
			}
		}
	}
	return nil, row{}, false
}

// routerPackage says that a package has a router other than the one of Go. A handler of such a one gets a value of its package in place of a request.
func routerPackage(p *types.Package) bool {
	return slices.ContainsFunc(routers[1:], func(r *router) bool { return r.isAt(p.Path()) })
}
