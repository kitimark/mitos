package main

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"go/version"
	"maps"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/packages"
)

// Which HTTP operation a handler serves: `serves` leads from the function to `GET /api/v1/rules`.
//
// A router is found by its type, so a `Get` of a cache is none. `routers` has what each kind of router offers. Two rules hold for all of it:
//
//   - A route prints a path with a handler only if both come from one run of the code (see `whence.go`).
//   - A route that was read is never left out. If its path, its handler or the place of its router is not known, it is a hole of `serves` with its place, for the operations with
//     the methods and the end that are known.
//
// A router has a place if a server gets it, or if it stands in another router that has one. Then it has the path of that place in front, and loses what `http.StripPrefix` takes away.
// A function in front of a router that compares the path by itself is a hole for all paths there, and one that changes it makes each path behind it not known (see `pathuse.go`).
// A server without a router gives its handler each path. What stands behind a handler is in `behind.go`.
//
// Left out, and nothing says so in the output:
//
//   - A variable that the linker sets, with `-ldflags -X`.
//   - A route that a library registers when it is imported. Only `net/http/pprof` and `expvar` are known.
//   - A handler for what no route has, if a field or a function of the router sets it: `NotFoundHandler` of gorilla, `HTTPErrorHandler` of echo.

// aroundRoutes is what has to be true if nothing is missing at a function around a handler.
const aroundRoutes = "a function that is put around a handler, such as one that checks a login, leads there"

// server is a function that serves, or that stands around one that does.
type server struct {
	name string
	of   any          // a *types.Func, or its text
	lit  *ast.FuncLit // if it has no name in the code
	why  string       // it is not sure that it serves
}

// placed is a router.
type placed struct {
	id     ident
	router *router
	strip  string // what is taken away from the path before it gets a request
	lost   bool   // the part of the path that the router around it hands on is not known either
	// These are of a part of it: what its paths start with, and the only methods.
	prefix   string
	methods  []string
	has      bool // a route of gorilla has a path. Without one it takes each path
	held     bool // other statements change this route, so more of it is not known
	below    bool
	nothing  bool // it is nil
	uncalled bool // nobody calls the function that gets it
}

// ident tells routers apart: by the expression, the variable or the field that made one, and by the calls and the turns of loops in which that ran. Not all of these
// are known at each place.
type ident struct {
	node   any    // nil if nobody knows which one it is
	in     string // for a field: which struct
	levels []level
}

type level struct {
	of    any // the function
	turns map[*loop]int
	call  *ast.CallExpr // of this function
}

// is says that both can be one router.
func (a ident) is(b ident) bool {
	if a.node == nil || a.node != b.node || a.in != "" && b.in != "" && a.in != b.in {
		return false
	}
	for i := range min(len(a.levels), len(b.levels)) {
		x, y := a.levels[i], b.levels[i]
		for l, n := range x.turns {
			if m, ok := y.turns[l]; ok && m != n {
				return false
			}
		}
		if x.of != y.of || x.call == nil || y.call == nil {
			break
		} else if x.call != y.call {
			return false
		}
	}
	return true
}

func (a ident) String() string {
	at := func(x any) string {
		if x, ok := x.(interface{ Pos() token.Pos }); ok {
			return fmt.Sprint(x.Pos())
		}
		return fmt.Sprint(x)
	}
	s := at(a.node) + " " + a.in
	for _, l := range a.levels {
		if l.call != nil {
			s += fmt.Sprint(" ", l.call.Pos())
		}
		turns := []string{}
		for l, n := range l.turns {
			turns = append(turns, fmt.Sprint(l.stmt.Pos(), "=", n))
		}
		slices.Sort(turns)
		s += fmt.Sprint(turns)
	}
	return s
}

// ident is for a router that was made at this place.
func (g *routing) ident(o origin, node any, at token.Pos) ident {
	id := ident{node: node, in: o.path}
	f := o.frame
	for range mostCalls {
		of := g.w.owner(at)
		if of == nil {
			break
		}
		l := level{of: of, turns: map[*loop]int{}}
		for t, n := range g.w.turns {
			if around(t.loop.stmt.Body, at) && t.path == f.base().name() {
				l.turns[t.loop] = n
			}
		}
		if f = f.base(); f != nil && f.of == of {
			l.call, f = f.call, f.from
		} else if c, ok := g.w.calls[of]; f == nil && ok {
			l.call, _ = c.expr.(*ast.CallExpr)
			f = c.frame
		}
		if id.levels = append(id.levels, l); l.call == nil {
			break
		}
		at = l.call.Pos()
	}
	return id
}

// route is a handler with its path in one router.
type route struct {
	router       *router
	in           ident
	method, path string
	below, mount bool
	to           answers
	forwards     []string // operations of gRPC
	at           token.Pos
	ways         map[string]bool // the conditions that it needs
	quiet        bool            // it says nothing if the place of its router is not known
	silent       bool            // it is not known which call of gRPC it makes
	why          string          // if the path is not known
}

// location is a place of a router: what stands before its paths, what is taken away from the path of a request, and what the routers around it let through. The first two differ
// for a router in one of its own kind, which hands on the rest of the path beside the request.
type location struct {
	prefix, cut, method string
	within              []taken
	before              []taken // routes beside it that get a request first
	around              []server
	ways                map[string]bool
	why                 string // if it is not known
}

// top is a router that gets each request.
type top struct {
	id  ident
	loc location
}

// inFront is what a router runs around each handler.
type inFront struct {
	id    ident
	by    []server
	first bool // before it looks for a route
}

type routing struct {
	*values
	w      *whence
	routes []route
	tops   []top // the routers that a server has
	asked  []top // those that get a request which the program made itself. This counts only for a router that is nowhere else
	places map[string][]location
	runs   []inFront
	over   map[*ast.CallExpr]*ast.CallExpr // the call of a method on what this one gives
	fit    map[*types.Interface]*router
	owns   map[*types.Func]bool // see hasRouter
	looked map[[2]any]pathUse
	old    bool // before Go 1.22 a pattern had no method and no parameter. What it is there is not known.
	// see gateway.go
	sends  map[string][]string
	offers map[*types.Func][]string
	wraps  []string               // the reasons of holes for `aroundRoutes`
	uses   map[*types.Var]int     // how many statements change the route of gorilla in this variable
	given  []found                // calls of a library that get a router
	drops  map[*ast.CallExpr]bool // calls whose value nobody takes
	itself bool                   // the program asks a handler itself
	nobody bool                   // a server has no handler, so it takes the default router
}

// found is a call of a method of a router.
type found struct {
	info   *types.Info
	call   *ast.CallExpr
	router *router
	row    row
	kept   bool // the method is a value
}

// serveRoutes finds each route, and prints what serves it.
func (v *values) serveRoutes() {
	g := &routing{values: v, places: map[string][]location{}, looked: map[[2]any]pathUse{}, over: map[*ast.CallExpr]*ast.CallExpr{}, fit: map[*types.Interface]*router{}, owns: map[*types.Func]bool{}, drops: map[*ast.CallExpr]bool{}, uses: map[*types.Var]int{}}
	all, tops := g.scan()
	if len(tops) == 0 && !g.itself && !slices.ContainsFunc(all, func(f found) bool { return f.row.kind == aRoute || f.row.kind == aMount }) {
		return
	}
	v.r.routes = true
	for _, p := range v.r.pkgs {
		if m := p.Module; m != nil && m.Main && m.GoVersion != "" && version.Compare("go"+m.GoVersion, "go1.22") < 0 {
			g.old = true
		}
	}
	g.w = newWhence(v)
	for _, f := range all {
		if n := f.row.router; n > 0 && n <= len(f.call.Args) {
			g.w.passes(f.info, f.call, f.call.Args[n-1])
		}
	}
	for _, f := range all {
		g.register(f)
	}
	for _, f := range g.given {
		g.away(f)
	}
	for _, t := range tops {
		g.serveAll(t, true)
	}
	served := len(g.tops)
	for _, t := range g.w.drives {
		g.serveAll(t, false)
	}
	g.tops, g.asked = g.tops[:served:served], g.tops[served:]
	if g.nobody { // `http.Server` without a handler, and `http.ListenAndServe(":80", nil)`
		g.tops = append(g.tops, top{ident{node: "net/http"}, location{method: "*"}})
	}
	g.byImport()
	for _, r := range g.routes {
		g.print(r)
	}
	for _, m := range g.runs {
		if !m.first {
			continue
		}
		for _, l := range g.locations(m.id, nil) {
			if s := (taken{method: l.method, path: "/"}).under(l.prefix); !strings.Contains(s.path, unknown) {
				g.decides(m.by, s)
			} else {
				for _, f := range m.by {
					if g.usesPath(f.of, nil).decides {
						g.keep(f)
						g.lose(token.NoPos, "a function that looks at the path by itself runs in a router whose place is computed", s, f)
					}
				}
			}
		}
	}
	if len(g.wraps) > 0 {
		slices.Sort(g.wraps)
		v.r.lines = append(v.r.lines, line{Unless: aroundRoutes, Holes: slices.Compact(g.wraps)})
	}
}

// away is a hole for a router that a library gets, because that can register more: `prom.Use(engine)`.
func (g *routing) away(f found) {
	of, once := function(f.info, f.call.Fun), set{}
	whole := g.w.each(func() {
		in := g.which(origin{info: f.info, expr: f.call.Args[f.row.handler]})
		if g.w.question != nil || in.nothing || !g.w.happens(f.call) || once[in.id.String()] {
			return
		}
		once[in.id.String()] = true
		g.routes = append(g.routes, route{router: in.router, in: in.id, method: "*", path: unknown, to: answers{by: []server{{name: g.r.name(of), of: of}}}, at: f.call.Lparen, why: "gives the router to a library, which can register more"})
	})
	if !whole {
		g.lose(f.call.Lparen, "gives a router to a library in too many ways to follow", taken{method: "*", path: unknown}, server{name: g.r.name(of)})
	}
}

// imports gives the place where a package imports another one.
func imports(p *packages.Package, path string) token.Pos {
	for _, f := range p.Syntax {
		for _, s := range f.Imports {
			if s.Path.Value == strconv.Quote(path) {
				return s.Pos()
			}
		}
	}
	return token.NoPos
}

// register reads one call of a method of a router, for each way in which it can run.
func (g *routing) register(f found) {
	args := f.call.Args
	if g.isExpression(f.info, f.call.Fun) && len(args) > 0 {
		args = args[1:]
	}
	isRoute := f.row.kind == aRoute || f.row.kind == aMount
	if fn := function(f.info, f.call.Fun); fn != nil && fn.Signature().Variadic() && isRoute && len(args) == f.row.handler-1 {
		f.row.handler = 0 // gin takes a route without a handler
	}
	if n := len(args); n < f.row.handler && !isRoute {
		return // `Group("/v1")`, with nothing to run around it
	} else if !f.kept && !pair(f) && n < max(f.row.path, f.row.handler) || f.call.Ellipsis.IsValid() && f.row.handler < n {
		g.loseAll(f, "registers a route with arguments that are not read")
		return
	}
	once, some := set{}, false
	whole := g.w.each(func() {
		n := len(g.routes) + len(g.runs)
		done := g.found(f, once)
		if g.w.question != nil { // it is read again with an answer
			return
		}
		some = some || done || n != len(g.routes)+len(g.runs)
	})
	switch {
	case !whole:
		g.loseAll(f, "registers a route in too many ways to follow")
	case !some:
		g.loseAll(f, "registers a route in a way that is not followed")
	}
}

// serveAll is for the handler of a server, or of a request that the program makes itself.
func (g *routing) serveAll(t origin, real bool) {
	some := false
	whole := g.w.each(func() {
		if o := g.w.follow(t, always); g.w.question == nil && o.uncalled { // `func Serve(h http.Handler)` that nothing here calls: no handler of this repository gets there
			some = true
			return
		}
		g.w.question = nil
		to := answers{}
		g.find(t, "", &to, 0)
		if g.w.question != nil {
			return
		}
		if some = true; to.nothing && len(to.by)+len(to.routers) == 0 {
			g.nobody = true
			return
		}
		decides := g.decides(to.around, taken{method: "*", path: "/"})
		if len(to.routers) > 0 {
			g.decides(to.by, taken{method: "*", path: "/"})
		} else if real && (!decides || len(to.by) == 1) { // it answers each request by itself
			g.routes = append(g.routes, route{router: routers[0], method: "*", path: "/", in: ident{node: "a server"}, to: to, at: t.expr.Pos()})
		} else if !decides {
			g.decides(to.by, taken{method: "*", path: "/"})
		}
		for _, r := range to.routers {
			if r.id.node != nil {
				g.tops = append(g.tops, top{r.id, location{prefix: r.strip, cut: r.strip, method: "*", around: to.around, ways: maps.Clone(g.w.chosen)}})
			}
		}
	})
	if real && (!whole || !some) {
		g.lose(t.expr.Pos(), "gives a server its handler in a way that is not followed", taken{method: "*", path: unknown}, server{})
	}
}

// byImport adds what two packages of Go's library register when they are imported.
func (g *routing) byImport() {
	verb := "GET"
	if g.old {
		verb = "*"
	}
	for _, p := range g.r.pkgs {
		for pkg, paths := range map[string]map[string]string{
			"net/http/pprof": {"/debug/pprof/": "Index", "/debug/pprof/cmdline": "Cmdline", "/debug/pprof/profile": "Profile", "/debug/pprof/symbol": "Symbol", "/debug/pprof/trace": "Trace"},
			"expvar":         {"/debug/vars": "Handler"},
		} {
			if p.Imports[pkg] == nil || g.r.inTests[p.TypesInfo] {
				continue
			}
			for _, path := range slices.Sorted(maps.Keys(paths)) {
				if f, ok := p.Imports[pkg].Types.Scope().Lookup(paths[path]).(*types.Func); ok {
					g.routes = append(g.routes, route{router: routers[0], in: ident{node: "net/http"}, method: verb, path: path, to: answers{by: []server{{name: g.r.name(f), of: f}}}, quiet: true, at: imports(p, pkg)})
				}
			}
		}
	}
}

// scan looks for calls of the methods of routers, and for the handlers that a server gets.
func (g *routing) scan() (all []found, tops []origin) {
	bare, set := false, false // a server without a handler, and one that gets it from a statement
	sinks := regexp.MustCompile(`^(ListenAndServe|Serve|Listen|Run|Start)`)
	g.r.each(func(p *packages.Package, node ast.Node, _ types.Object) {
		info := p.TypesInfo
		if g.r.inTests[info] {
			return
		}
		ast.Inspect(node, func(x ast.Node) bool {
			switch x := x.(type) {
			case *ast.ExprStmt:
				if c, ok := x.X.(*ast.CallExpr); ok {
					g.drops[c] = true
				}
			case *ast.CallExpr:
				f := function(info, x.Fun)
				if f == nil {
					return true
				}
				g.itself = g.itself || f.Name() == "ServeHTTP"
				if s, ok := ast.Unparen(x.Fun).(*ast.SelectorExpr); ok {
					if c, ok := ast.Unparen(s.X).(*ast.CallExpr); ok {
						g.over[c] = x
					}
				}
				if s, ok := ast.Unparen(x.Fun).(*ast.SelectorExpr); ok && slices.Contains([]string{"Path", "PathPrefix", "Methods", "Handler", "HandlerFunc"}, f.Name()) {
					if v, ok := object(info, s.X).(*types.Var); ok {
						g.uses[v.Origin()]++
					}
				}
				if g.outer(f) && f.Pkg() != nil && !routerPackage(f.Pkg()) && f.Pkg().Path() != "net/http" {
					ps := f.Signature().Params()
					for i, a := range x.Args {
						if ps.Len() > 0 && routerOf(ps.At(min(i, ps.Len()-1)).Type()) != nil && routerOf(typeIn(info, a)) != nil {
							g.given = append(g.given, found{info: info, call: x, router: routerOf(typeIn(info, a)), row: row{handler: i}})
						}
					}
				}
				if r, row, ok := g.registers(f); ok {
					all = append(all, found{info, x, r, row, false})
				} else if g.outer(f) && sinks.MatchString(f.Name()) && f.Name() != "ServeHTTP" { // `http.ListenAndServe(":80", h)`, `engine.Run()`
					if s, ok := ast.Unparen(x.Fun).(*ast.SelectorExpr); ok && f.Signature().Recv() != nil && routerOf(receiverType(f)) != nil {
						tops = append(tops, origin{info: info, expr: s.X})
					}
					ps := f.Signature().Params()
					for i, a := range x.Args {
						if ps.Len() > 0 && isType(ps.At(min(i, ps.Len()-1)).Type(), "net/http", "Handler") && serves(typeIn(info, a)) {
							tops = append(tops, origin{info: info, expr: a})
						} else if info.Types[a].IsNil() && f.Pkg().Path() == "net/http" {
							g.nobody = true
						}
					}
				} else if f.Pkg() != nil && f.Pkg().Path() == "net/http/httptest" && strings.HasSuffix(f.Name(), "Server") { // `httptest.NewServer(h)`
					for _, a := range x.Args {
						if serves(typeIn(info, a)) {
							tops = append(tops, origin{info: info, expr: a})
						}
					}
				}
			case *ast.CompositeLit:
				if isType(typeIn(info, x), "net/http", "Server") {
					if h := fieldIn(info, x, "Handler"); h != nil {
						tops = append(tops, origin{info: info, expr: h})
					} else {
						bare = true
					}
				}
			case *ast.AssignStmt:
				for i, e := range x.Lhs {
					if s, ok := ast.Unparen(e).(*ast.SelectorExpr); ok && s.Sel.Name == "Handler" && isType(typeIn(info, s.X), "net/http", "Server") && len(x.Lhs) == len(x.Rhs) {
						set = true
						tops = append(tops, origin{info: info, expr: x.Rhs[i]})
					}
				}
			}
			return true
		})
	})
	once := map[*ast.CallExpr]bool{}
	for _, s := range g.sites {
		if s.call != nil && !g.r.inTests[s.info] && function(s.info, s.call.Fun) == nil {
			for _, f := range s.fun {
				for h := range f.has {
					if r, row, ok := registers(h.fn); ok && !once[s.call] {
						once[s.call] = true
						all = append(all, found{s.info, s.call, r, row, true})
					}
				}
			}
		}
	}
	g.nobody = g.nobody || bare && !set
	return all, tops
}

// registers is for a method of an interface of the repository too, if a router fits it.
func (g *routing) registers(f *types.Func) (*router, row, bool) {
	it, ok := receiverType(f).Underlying().(*types.Interface)
	if !ok || g.outer(f) {
		return registers(f)
	}
	if _, ok := g.fit[it]; !ok {
		g.fit[it] = nil
		for _, p := range g.r.all {
			for _, r := range routers {
				if r.isAt(p.PkgPath) {
					for _, n := range r.names {
						if t, ok := p.Types.Scope().Lookup(n).(*types.TypeName); ok && types.Implements(types.NewPointer(t.Type()), it) {
							g.fit[it] = r
						}
					}
				}
			}
		}
	}
	if r := g.fit[it]; r != nil {
		x, ok := r.rows[f.Name()]
		return r, x, ok
	}
	return nil, row{}, false
}

// pair says that one call gives both the path and the handler, as in `mux.Handle(shopconnect.NewOrdersHandler(orders))`.
func pair(f found) bool {
	if len(f.call.Args) != 1 || f.row.path != 1 || f.row.handler != 2 {
		return false
	}
	_, ok := typeIn(f.info, f.call.Args[0]).(*types.Tuple)
	return ok
}

// isExpression says that a function is a method with its value as the first argument, `(*http.ServeMux).Handle`.
func (g *routing) isExpression(info *types.Info, f ast.Expr) bool {
	s, ok := ast.Unparen(f).(*ast.SelectorExpr)
	return ok && info.Selections[s] != nil && info.Selections[s].Kind() == types.MethodExpr
}

// found adds the route of one call, with the answers that hold now. It is true if nothing is to add.
func (g *routing) found(f found, once set) bool {
	w := g.w
	args, in := f.call.Args, placed{id: ident{node: "net/http"}, router: f.router, methods: []string{"*"}}
	method := origin{info: f.info, expr: f.call.Fun}
	if f.kept {
		method = w.follow(method, never)
		if method.expr == nil {
			method.info = nil
		} else if _, x, ok := registers(function(method.info, method.expr)); ok {
			f.row = x
		} else {
			return !method.unknown // it is another function now
		}
	}
	switch s, ok := (ast.Expr)(nil), false; {
	case method.info == nil:
		in.id = ident{}
	case g.isExpression(method.info, method.expr) && len(args) > 0:
		in, args = g.which(origin{info: f.info, expr: args[0]}), args[1:]
	default:
		if s, ok = ast.Unparen(method.expr).(*ast.SelectorExpr); ok && method.info.Selections[s.(*ast.SelectorExpr)] != nil {
			in = g.receiver(method.info, s.(*ast.SelectorExpr), method.frame)
		}
	}
	if w.question != nil {
		return false
	}
	if !w.happens(f.call) || in.nothing {
		return true
	}
	if len(args) < max(f.row.handler, f.row.path) && !pair(f) {
		return false
	}
	arg := func(n int) origin { return origin{info: f.info, expr: args[n-1]} }
	to := answers{}
	if pair(f) {
		g.find(origin{info: f.info, expr: args[0], part: 2}, "", &to, 0)
	} else if f.row.handler > 0 {
		g.handed(origin{info: f.info}, args[f.row.handler-1:], "", &to, 0)
		to.unknown = to.unknown || len(to.by)+len(to.routers) == 0 && !to.nothing
	} else if fn := function(f.info, f.call.Fun); fn != nil {
		to.by = []server{{name: g.r.name(fn)}} // the router serves files by itself
	}
	if w.question != nil {
		return false
	}
	if f.row.kind != aRoute && f.row.kind != aMount {
		if f.row.handler > 0 {
			g.runs = append(g.runs, inFront{in.id, slices.Concat(to.around, to.by), f.row.first})
		}
		return true
	}
	path, verbs := "", []string{f.row.verb}
	var forwards []string
	silent := false
	if f.router.pkg == gateway && len(args) == 3 {
		if l, ok := ast.Unparen(args[2]).(*ast.FuncLit); ok {
			forwards, silent = g.forwarded(l)
			g.r.gateway = g.r.gateway || silent || len(forwards) > 0
		}
	}
	if pair(f) {
		path = w.text(origin{info: f.info, expr: args[0], part: 1})
	} else if f.row.path > 0 && !isText(typeIn(f.info, args[f.row.path-1])) {
		path = w.compiledPath(arg(f.row.path))
	} else if f.row.path > 0 {
		path = w.text(arg(f.row.path))
	}
	below := f.row.below || in.below && f.row.path == 0
	if f.row.path == 0 && f.router.rows["Path"].kind == aPart && !in.has { // `r.Methods("OPTIONS").HandlerFunc(h)`
		if below = true; in.held {
			path = unknown
		}
	}
	why := ""
	if f.row.other {
		path, why = unknown, "answers each path that has no route for the method"
	}
	if f.row.method > 0 {
		verbs = g.words(origin{info: f.info}, args[f.row.method-1:f.row.method])
	}
	last := f.call
	for c := g.over[f.call]; c != nil; c = g.over[c] { // `r.HandleFunc("/a", a).Methods("GET")`
		if last = c; f.row.verb == "*" {
			if _, x, ok := registers(function(f.info, c.Fun)); ok && x.kind == allows {
				verbs = g.words(origin{info: f.info}, c.Args)
			}
		}
	}
	if f.router.rows["Methods"].kind == allows && !g.drops[last] && verbs[0] == "*" { // `route := r.HandleFunc("/a", a)`, and then `route.Methods("GET")`
		verbs = []string{unknown}
	}
	if w.question != nil {
		return false
	}
	if to.nothing && len(to.by)+len(to.routers) == 0 {
		return true // a router does not take nil
	}
	if in.id.node == nil && in.uncalled && g.lib.messages[g.r.fset.PositionFor(f.call.Pos(), false).Filename] {
		return true
	}
	for _, verb := range verbs {
		path := path
		if f.row.verb == "" && f.row.method == 0 {
			if g.old && strings.ContainsAny(path, " \t{") {
				path = unknown
			}
			verb, path = muxPattern(path)
		} else if verb == "*" && f.router.split && strings.ContainsAny(path, " \t") {
			verb, path = muxPattern(path)
			verb = strings.ToUpper(verb)
		}
		for _, m := range in.methods {
			verb := both(m, verb)
			if verb == "" {
				continue
			}
			new := route{f.router, in.id, verb, f.router.joined(in.prefix, path), below, f.row.kind == aMount, to, forwards, f.call.Lparen, maps.Clone(w.chosen), false, silent, why}
			if k := g.key(new); !once[k] {
				once[k] = true
				g.routes = append(g.routes, new)
			}
		}
	}
	return true
}

// words gives each method of HTTP in some arguments, which can be lists. One that is not known can be any.
func (g *routing) words(o origin, args []ast.Expr) []string {
	var all []string
	for _, a := range args {
		a := origin{info: o.info, expr: a, frame: o.frame}
		if isText(typeIn(a.info, a.expr)) {
			all = append(all, g.w.text(a))
			continue
		}
		list, known := g.w.elements(a)
		for _, e := range list {
			all = append(all, g.w.text(e))
		}
		if !known {
			all = append(all, unknown)
		}
	}
	for i := range all {
		all[i] = strings.ToUpper(all[i]) // chi and gorilla do so too
	}
	slices.Sort(all)
	return slices.Compact(all)
}

// key tells two ways to one registration apart, if they differ in anything that is printed.
func (g *routing) key(r route) string {
	var b strings.Builder
	b.WriteString(r.in.String() + " " + r.method + " " + r.path)
	for _, s := range r.to.by {
		b.WriteString(" " + s.name)
	}
	for _, s := range r.to.makers {
		b.WriteString(" made by " + s.name)
	}
	for _, s := range r.to.around {
		b.WriteString(" around " + s.name)
	}
	for _, p := range r.to.routers {
		b.WriteString(" to " + p.id.String() + p.strip)
	}
	b.WriteString(fmt.Sprint(r.ways))
	return b.String()
}

// receiver gives the router before the dot of a method. One that is embedded in a struct of the project has no name there.
func (g *routing) receiver(info *types.Info, s *ast.SelectorExpr, f *frame) placed {
	o := origin{info: info, expr: s.X, frame: f}
	if sel := info.Selections[s]; len(sel.Index()) > 1 && routerOf(sel.Recv()) == nil {
		return g.router(g.w.follow(g.w.field(g.w.follow(o, never), sel.Recv(), sel.Index()[:len(sel.Index())-1], s.Sel.Pos(), f), never), routerOf(receiverType(sel.Obj().(*types.Func))))
	}
	return g.which(o)
}

// which gives the router that an expression is.
func (g *routing) which(o origin) placed {
	one := g.router(g.w.follow(o, never), routerOf(typeIn(o.info, o.expr)))
	if v, ok := object(o.info, o.expr).(*types.Var); ok && g.uses[v.Origin()] > 1 && named(v.Type()) != nil && named(v.Type()).Obj().Name() == "Route" {
		one.held, one.methods = true, []string{unknown}
	}
	return one
}

func (g *routing) router(o origin, r *router) placed {
	one := placed{router: cmp.Or(r, routerOf(o.typeOf())), methods: []string{"*"}, uncalled: o.uncalled}
	pointer := func(t types.Type) bool {
		switch t := types.Unalias(t).(type) {
		case *types.Pointer:
			return true
		case *types.Basic:
			return t.Kind() == types.UntypedNil
		}
		return types.IsInterface(t)
	}
	switch {
	case o.unknown:
		if o.at != nil && o.at.Pkg() != nil && o.at.Pkg().Path() == "net/http" && o.at.Name() == "DefaultServeMux" {
			one.id = ident{node: "net/http"}
		}
	case o.zero != nil:
		if one.nothing = pointer(o.zero); !one.nothing && o.at != nil {
			one.id = g.ident(o, o.at, o.at.Pos())
		}
	case o.expr != nil && routerOf(typeIn(o.info, o.expr)) != nil:
		if c, ok := o.expr.(*ast.CallExpr); ok {
			if s, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && o.info.Selections[s] != nil {
				return g.part(o, c, s)
			}
		}
		one.id = g.ident(o, o.expr, o.expr.Pos())
	}
	return one
}

// part is for a method of a router that gives a router: the same one, or a part of it.
func (g *routing) part(o origin, c *ast.CallExpr, s *ast.SelectorExpr) placed {
	in := g.receiver(o.info, s, o.frame)
	r, x, ok := registers(function(o.info, c.Fun))
	if s.Sel.Name == "Subrouter" {
		in.below, in.has = false, false
	}
	if !ok || x.kind != aPart && x.kind != allows || len(c.Args) < max(x.path, x.method) {
		return in
	}
	switch {
	case x.kind == allows:
		var all []string
		for _, m := range g.words(origin{info: o.info, frame: o.frame}, c.Args) {
			for _, outer := range in.methods {
				if m := both(outer, m); m != "" {
					all = append(all, m)
				}
			}
		}
		in.methods = all
	case x.path > 0:
		in.prefix, in.below = r.joined(in.prefix, g.w.text(origin{info: o.info, expr: c.Args[x.path-1], frame: o.frame})), x.below
		in.has = true
	}
	return in
}

// locations gives each place of a router. `within` has the routers whose places are looked for now.
func (g *routing) locations(id ident, within []ident) []location {
	k := id.String()
	if id.node == nil {
		return []location{{prefix: unknown, cut: unknown, method: "*", why: "serves a path in a router that is not known"}}
	}
	if slices.ContainsFunc(within, func(w ident) bool { return w.String() == k }) {
		return nil
	}
	if all, ok := g.places[k]; ok && within == nil {
		return all
	}
	if id.node == "a server" {
		return []location{{method: "*"}}
	}
	all, shut := []location(nil), false
	for _, t := range g.tops {
		if t.id.is(id) {
			all = append(all, t.loc)
		}
	}
	for _, r := range g.routes {
		for _, p := range r.to.routers {
			if !p.id.is(id) {
				continue
			}
			for _, l := range g.locations(r.in, append(slices.Clone(within), id)) {
				m := both(l.method, r.method)
				if m == "" || !agree(l.ways, r.ways) {
					shut = true
					continue
				}
				in := location{prefix: l.cut + p.strip, cut: l.cut + p.strip, method: m, within: slices.Clone(l.within), around: slices.Concat(l.around, r.to.around, g.inFront(r.in)), ways: merged(l.ways, r.ways), why: l.why}
				if r.mount && p.router == r.router {
					if in.prefix, in.cut = g.taken(r, l).path, l.cut; p.lost {
						in.prefix, in.cut = another, another
					}
				}
				if s := g.taken(r, l); !strings.Contains(s.path, unknown) {
					in.within = append(in.within, s)
					in.before = append(slices.Clone(l.before), g.beside(r, l, s)...)
				}
				all = append(all, in)
			}
		}
	}
	for _, t := range g.asked {
		if len(all) == 0 && !shut && t.id.is(id) {
			all = append(all, t.loc)
		}
	}
	if len(all) == 0 && !shut { // nothing here puts it anywhere, or only into itself
		all = []location{{prefix: unknown, cut: unknown, method: "*", why: "serves a path in a router whose place is not seen"}}
	}
	if slices.ContainsFunc(g.runs, func(f inFront) bool {
		return f.first && f.id.is(id) && slices.ContainsFunc(f.by, func(s server) bool { return g.usesPath(s.of, nil).changes })
	}) {
		for i := range all {
			all[i].prefix, all[i].cut = another, another
		}
	}
	if within == nil {
		g.places[k] = all
	}
	return all
}

// beside gives the routes of the same `http.ServeMux` that take a part of what this one could give to the router below it.
func (g *routing) beside(r route, l location, s taken) (all []taken) {
	for _, q := range g.routes {
		if q.router == routers[0] && q.router == r.router && q.at != r.at && q.in.is(r.in) {
			if t := g.taken(q, l); t.method != "" && !strings.Contains(t.path+t.method, unknown) && t.above(s) {
				all = append(all, t)
			}
		}
	}
	return all
}

// inFront gives what a router runs around each handler.
func (g *routing) inFront(id ident) (all []server) {
	for _, f := range g.runs {
		if f.id.is(id) {
			all = append(all, f.by...)
		}
	}
	return all
}

// agree says that no condition has to be both true and false. The same function can run twice, so this is only for one that runs once.
func agree(a, b map[string]bool) bool {
	for k, is := range a {
		if other, ok := b[k]; ok && is != other {
			return false
		}
	}
	return true
}

func merged(a, b map[string]bool) map[string]bool {
	all := maps.Clone(a)
	if all == nil {
		return b
	}
	maps.Copy(all, b)
	return all
}

// taken reads the path of a route at a place of its router.
func (g *routing) taken(r route, l location) taken {
	s := r.router.path(r.path)
	s.below = s.below || r.below
	s.method = both(l.method, r.method)
	return s.under(l.prefix)
}

// print says what serves one route, at each place of its router.
func (g *routing) print(r route) {
	for _, l := range g.locations(r.in, nil) {
		s := g.taken(r, l)
		if s.method == "" || !agree(l.ways, r.ways) {
			continue
		}
		computed := strings.Contains(s.path+s.method, unknown)
		if !computed && !s.below && slices.ContainsFunc(l.before, func(b taken) bool { return b.takes(s.path) && (b.method == "*" || b.method == s.method) }) {
			continue
		}
		if !computed && slices.ContainsFunc(l.within, func(w taken) bool {
			return !w.meets(s.path) && !(s.below && taken{path: s.path, below: true}.meets(w.path))
		}) {
			continue // the router around it never gives it such a request
		}
		for _, w := range l.within { // a route for all paths gets only those that the router around it hands on
			if !computed && s.below && len(w.path) > len(s.path) && s.meets(w.path) {
				s.path, s.below = w.path, w.below
			}
		}
		by := r.to.by
		if len(r.forwards) > 0 || r.silent {
			by = nil // the generated function does nothing else
		} else if r.to.unknown {
			by = append(slices.Clone(by), server{})
		}
		if by = slices.Clone(by); len(by) > 0 && !slices.ContainsFunc(by, func(s server) bool { return s.name == "" }) {
			for _, f := range r.to.makers {
				if !slices.ContainsFunc(by, func(b server) bool { return b.name == f.name }) {
					by = append(by, f)
				}
			}
		}
		for _, f := range by {
			g.keep(f)
			switch {
			case computed:
				if !r.quiet {
					g.lose(r.at, cmp.Or(r.why, l.why, "serves a path that is computed"), s, f)
				}
			case f.why != "":
				for _, op := range s.names() {
					g.r.hole("serves", f.name, op, g.r.at(r.at)+": this "+f.why)
				}
			case f.name == "":
				for _, op := range s.names() {
					g.r.hole("serves", "", op, g.r.at(r.at)+" does not show which function serves "+op)
				}
			default:
				for _, op := range s.names() {
					g.r.emit(line{Rel: "serves", From: f.name, To: op, At: g.r.at(r.at)})
				}
			}
		}
		if len(r.to.routers) > 0 && !computed {
			g.decides(r.to.around, s)
		}
		if computed {
			if r.silent {
				g.r.emit(line{Rel: "forwards", FromAmong: g.r.httpGroup(s.method, tail(s)), Hole: g.r.at(r.at) + " does not show which call of gRPC this makes"})
			}
			for _, to := range r.forwards {
				g.r.emit(line{Rel: "forwards", FromAmong: g.r.httpGroup(s.method, tail(s)), To: to, Hole: g.r.at(r.at) + " serves a path that is computed"})
			}
			continue
		}
		for _, op := range s.names() {
			if r.silent {
				g.r.emit(line{Rel: "forwards", From: op, Hole: g.r.at(r.at) + " does not show which call of gRPC this makes"})
			}
		}
		for _, to := range r.forwards {
			for _, op := range s.names() {
				g.r.emit(line{Rel: "forwards", From: op, To: to, At: g.r.at(r.at)})
			}
		}
		if len(by)+len(r.forwards) == 0 {
			continue
		}
		for _, f := range slices.Concat(l.around, r.to.around, g.inFront(r.in)) {
			if slices.ContainsFunc(by, func(b server) bool { return b.name == f.name }) {
				continue // it has the link already
			}
			g.keep(f)
			why := g.r.at(r.at) + " puts " + f.name + " around what serves it"
			for _, op := range s.names() {
				g.r.hole("serves", f.name, op, why)
			}
			g.wraps = append(g.wraps, why)
		}
	}
}

// keep makes a function without a name one that has links of its own.
func (g *routing) keep(f server) {
	if f.lit != nil {
		g.routed = append(g.routed, f.lit)
	}
}

// httpOperations is the group of all operations of HTTP.
func (r *reader) httpOperations() string { return r.httpGroup("*", "") }

// httpGroup is the group of those with this method, and with this end if there is one.
func (r *reader) httpGroup(method, end string) string {
	name, under, words := "HTTP operations", methods, set(nil)
	if method != "*" && !strings.Contains(method, unknown) {
		name, under = name+" with "+method, []string{method}
	}
	folders := make([]string, len(under))
	for i, m := range under {
		folders[i] = m + " " // a name is in this folder if a `/` comes next
	}
	if end != "" {
		name, words = name+" that end with "+end, set{end: true, "": true, anyPart: true, anyParts: true}
	}
	return r.operations(name+" in "+r.unit, folders, words)
}

// lose is a hole for a path that is not known, or only in parts.
func (g *routing) lose(at token.Pos, why string, s taken, f server) {
	if at.IsValid() {
		why = g.r.at(at) + " " + why
	}
	g.r.emit(line{Rel: "serves", From: f.name, Among: g.r.httpGroup(s.method, tail(s)), Hole: why})
}

// loseAll is a hole for a call that is not followed. If the function stands in the call, only that one can serve.
func (g *routing) loseAll(f found, why string) {
	by := server{}
	if n := f.row.handler; n > 0 && n == len(f.call.Args) {
		if h := function(f.info, f.call.Args[n-1]); h != nil && !types.IsInterface(receiverType(h)) {
			by.name = g.r.name(h)
		}
	}
	g.lose(f.call.Lparen, why, taken{method: "*", path: unknown}, by)
}
