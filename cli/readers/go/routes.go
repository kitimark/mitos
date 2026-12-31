package main

import (
	"cmp"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

// Which HTTP operation a handler serves: `serves` leads from the function to `GET /api/v1/rules`.
//
// A router is found by its type, so a `Get` of a cache is none. `routers` has what each kind of router offers.
//
//   - The path, the handler and the router of one route come from one chain of calls (see `whence.go`).
//   - A router that stands in another one has the path of that place in front, and loses what `http.StripPrefix` takes away. If nothing here puts a router
//     anywhere, or an `http.Server` has it, its paths are whole.
//   - `wrap(api.rules)` leads to `api.rules`: to each function in the arguments that can serve. What `wrap` itself runs can matter too, and it gets the handlers of all other
//     routes, so a link to it would lead from each route to each handler. It is a hole of this one route, with a sentence.
//   - A path that is computed is a hole of `serves` with its place, for the operations with the methods and the end that are known.
//
// Left out, and nothing says so in the output:
//
//   - A handler that compares `r.URL.Path` by itself, and one that changes the path before it hands the request on.
//   - A route that a library registers, such as `net/http/pprof` when it is imported.

// aroundRoutes is what has to be true if nothing is missing at a function around a handler.
const aroundRoutes = "a function that is put around a handler, such as one that checks a login, leads there"

// server is a function that serves, or that stands around one that does.
type server struct {
	name string
	lit  *ast.FuncLit // if it has no name in the code
}

// answers is what stands behind a handler.
type answers struct {
	by, around []server
	routers    []placed
	unknown    bool
	seen       map[seen]bool // `h = wrap(h)` leads to itself
}

type seen struct {
	expr  ast.Expr
	strip string
	env   *env
}

// placed is a router, by the expression or the variable that made it.
type placed struct {
	id     any // nil if nobody knows which one it is
	router *router
	strip  string // what is taken away from the path before it gets a request
	// These are of a part of it: what its paths start with, and the only method.
	prefix, method string
	below          bool
	called         bool // without an id: something calls or keeps the function that gets it
}

// route is a handler with its path in one router.
type route struct {
	router       *router
	in           any
	method, path string
	below, mount bool
	to           answers
	forwards     []string // operations of gRPC
	at           token.Pos
}

// location is a place of a router: what stands before its paths, what is taken away from the path of a request, and what the routers around it let through. The first two differ
// for a router in one of its own kind, which hands on the rest of the path beside the request.
type location struct {
	prefix, cut, method string
	within              []taken
	around              []server
}

type routing struct {
	*values
	w      *whence
	routes []route
	tops   map[any][]location // for a router that a server has
	places map[any][]location
	runs   map[any][]server                // what a router runs around each handler
	over   map[*ast.CallExpr]*ast.CallExpr // the call of a method on what this one gives
	fit    map[*types.Interface]*router
	// see gateway.go
	sends   map[string][]string
	offers  map[*types.Func][]string
	parting map[*ast.CallExpr]bool
	wraps   []string // the reasons of holes for `aroundRoutes`
}

// found is a call of a method of a router.
type found struct {
	info   *types.Info
	call   *ast.CallExpr
	router *router
	row    row
	kept   bool // the method is a value, so the router before the dot is not seen
}

// serveRoutes finds each route, and prints what serves it.
func (v *values) serveRoutes() {
	g := &routing{values: v, tops: map[any][]location{}, places: map[any][]location{}, runs: map[any][]server{}, over: map[*ast.CallExpr]*ast.CallExpr{}, fit: map[*types.Interface]*router{}, parting: map[*ast.CallExpr]bool{}}
	all, tops := g.scan()
	if !slices.ContainsFunc(all, func(f found) bool { return f.row.kind == aRoute || f.row.kind == aMount }) {
		return
	}
	v.r.routes = true
	g.w = newWhence(v)
	for _, f := range all {
		if n := f.row.router; n > 0 && n <= len(f.call.Args) {
			g.w.passes(f.info, f.call, f.call.Args[n-1])
		}
	}
	for _, f := range all {
		once := set{}
		if fn := function(f.info, f.call.Fun); fn != nil && fn.Signature().Variadic() && f.row.kind == aRoute && len(f.call.Args) == f.row.handler-1 {
			f.row.handler = 0 // gin takes a route without a handler
		}
		if n := len(f.call.Args); n < f.row.handler && f.row.kind != aRoute && f.row.kind != aMount {
			continue // `Group("/v1")`, with nothing to run around it
		} else if !pair(f) && n < max(f.row.path, f.row.handler) || f.call.Ellipsis.IsValid() && f.row.handler < len(f.call.Args) {
			g.lose(f.call.Lparen, "registers a route with arguments that are not read", taken{method: "*", path: unknown}, server{})
		} else if !g.w.each(nil, func(e *env) { g.found(f, e, once) }) {
			g.lose(f.call.Lparen, "registers a route in too many ways to follow", taken{method: "*", path: unknown}, server{})
		}
	}
	for _, t := range tops {
		whole := g.w.each(nil, func(e *env) {
			t.env = e
			to := g.behind(t)
			if g.w.missing != nil {
				return
			}
			for _, r := range to.routers {
				if r.id != nil {
					g.tops[r.id] = append(g.tops[r.id], location{method: "*", around: to.around})
				}
			}
		})
		if !whole {
			g.lose(t.expr.Pos(), "gives a server its handler in too many ways to follow", taken{method: "*", path: unknown}, server{})
		}
	}
	// `http.Server` without a handler, and `http.ListenAndServe(":80", nil)`.
	g.tops["net/http"] = append(g.tops["net/http"], location{method: "*"})
	for _, r := range g.routes {
		g.print(r)
	}
	if len(g.wraps) > 0 {
		slices.Sort(g.wraps)
		v.r.lines = append(v.r.lines, line{Unless: aroundRoutes, Holes: slices.Compact(g.wraps)})
	}
}

// scan looks for calls of the methods of routers, and for the handlers that a server gets.
func (g *routing) scan() (all []found, tops []origin) {
	g.r.each(func(p *packages.Package, node ast.Node, _ types.Object) {
		info := p.TypesInfo
		if g.r.inTests[info] {
			return
		}
		ast.Inspect(node, func(x ast.Node) bool {
			switch x := x.(type) {
			case *ast.CallExpr:
				f := function(info, x.Fun)
				if f == nil {
					return true
				}
				if s, ok := ast.Unparen(x.Fun).(*ast.SelectorExpr); ok {
					if c, ok := ast.Unparen(s.X).(*ast.CallExpr); ok {
						g.over[c] = x
					}
				}
				if r, row, ok := g.registers(f); ok {
					all = append(all, found{info, x, r, row, false})
				} else if f.Pkg() != nil && f.Pkg().Path() == "net/http" && f.Signature().Recv() == nil && slices.Contains([]string{"ListenAndServe", "ListenAndServeTLS", "Serve", "ServeTLS"}, f.Name()) {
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
					}
				}
			case *ast.AssignStmt:
				for i, e := range x.Lhs {
					if s, ok := ast.Unparen(e).(*ast.SelectorExpr); ok && s.Sel.Name == "Handler" && isType(typeIn(info, s.X), "net/http", "Server") && len(x.Lhs) == len(x.Rhs) {
						tops = append(tops, origin{info: info, expr: x.Rhs[i]})
					}
				}
			}
			return true
		})
	})
	for _, s := range g.sites {
		if s.call != nil && !g.r.inTests[s.info] && function(s.info, s.call.Fun) == nil {
			for _, f := range s.fun {
				for h := range f.has {
					if r, row, ok := registers(h.fn); ok && !h.expr {
						all = append(all, found{s.info, s.call, r, row, true})
					}
				}
			}
		}
	}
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

// found adds the routes of one call for one chain of calls around it.
func (g *routing) found(f found, e *env, once set) {
	arg := func(n int) ast.Expr { return f.call.Args[n-1] }
	in := []placed{{id: "net/http", router: f.router, method: "*"}}
	if s, ok := ast.Unparen(f.call.Fun).(*ast.SelectorExpr); f.kept {
		in = []placed{{router: f.router, method: "*"}}
	} else if ok && f.info.Selections[s] != nil {
		in = g.receivers(f.info, s, e)
	}
	to := answers{}
	if pair(f) {
		g.find(origin{info: f.info, expr: f.call.Args[0], part: 2, env: e}, "", &to, 0)
	} else if f.row.handler > 0 {
		g.handed(origin{info: f.info, env: e}, f.call.Args[f.row.handler-1:], "", &to, 0)
		to.unknown = to.unknown || len(to.by)+len(to.routers) == 0
	} else if fn := function(f.info, f.call.Fun); fn != nil {
		to.by = []server{{name: g.r.name(fn)}} // the router serves files by itself
	}
	if f.row.kind != aRoute && f.row.kind != aMount {
		if g.w.missing == nil && f.row.handler > 0 {
			for _, r := range in {
				g.runs[r.id] = append(g.runs[r.id], append(to.around, to.by...)...)
			}
		}
		return
	}
	paths, verbs := []string{""}, []string{f.row.verb}
	var forwards []string
	if f.router.pkg == gateway && len(f.call.Args) == 3 {
		if l, ok := ast.Unparen(arg(3)).(*ast.FuncLit); ok {
			forwards = g.forwarded(l)
			g.r.gateway = g.r.gateway || len(forwards) > 0
		}
	}
	if pair(f) {
		paths = g.w.part(origin{info: f.info, expr: f.call.Args[0], part: 1, env: e})
	} else if f.row.path > 0 && !isText(typeIn(f.info, arg(f.row.path))) {
		paths = g.w.compiledPath(f.info, arg(f.row.path), e)
	} else if f.row.path > 0 {
		paths = g.w.known(f.info, arg(f.row.path), e)
	}
	if f.row.method > 0 {
		verbs = g.words(f.info, f.call.Args[f.row.method-1:f.row.method], e)
	}
	for c := g.over[f.call]; c != nil; c = g.over[c] { // `r.HandleFunc("/a", a).Methods("GET")`
		if _, x, ok := registers(function(f.info, c.Fun)); ok && x.kind == allows {
			verbs = g.words(f.info, c.Args, e)
		}
	}
	if g.w.missing != nil {
		return
	}
	// Nothing is left of a value that is only made of itself.
	if len(paths) == 0 {
		paths = []string{unknown}
	}
	if len(in) == 0 {
		in = []placed{{router: f.router, method: "*"}}
	}
	for _, r := range in {
		if r.id == nil && !r.called && g.lib.messages[g.r.fset.PositionFor(f.call.Pos(), false).Filename] {
			continue
		}
		for _, path := range paths {
			for _, verb := range verbs {
				if f.row.verb == "" && f.row.method == 0 {
					verb, path = muxPattern(path)
				}
				if verb = both(r.method, verb); verb == "" {
					continue
				}
				new := route{f.router, r.id, verb, f.router.joined(r.prefix, path), f.row.below || r.below && f.row.path == 0, f.row.kind == aMount, to, forwards, f.call.Lparen}
				if k := g.key(new); !once[k] {
					once[k] = true
					g.routes = append(g.routes, new)
				}
			}
		}
	}
}

// words gives each text of some arguments, which can be lists.
func (g *routing) words(info *types.Info, args []ast.Expr, e *env) []string {
	var all []string
	for _, a := range args {
		if isText(typeIn(info, a)) {
			all = append(all, g.w.known(info, a, e)...)
			continue
		}
		for _, o := range g.w.elements(info, a, e) {
			all = append(all, g.w.known(o.info, o.expr, o.env)...)
		}
	}
	return distinct(all)
}

// key tells two ways to one registration apart, if they differ in anything that is printed.
func (g *routing) key(r route) string {
	var b strings.Builder
	b.WriteString(g.id(r.in) + " " + r.method + " " + r.path)
	for _, s := range r.to.by {
		b.WriteString(" " + s.name)
	}
	for _, s := range r.to.around {
		b.WriteString(" around " + s.name)
	}
	for _, p := range r.to.routers {
		b.WriteString(" to " + g.id(p.id) + p.strip)
	}
	return b.String()
}

func (g *routing) id(x any) string {
	switch x := x.(type) {
	case ast.Node:
		return g.r.fset.Position(x.Pos()).String()
	case types.Object:
		return g.r.fset.Position(x.Pos()).String()
	case string:
		return x
	}
	return "?"
}

// receivers gives the routers before the dot of a method. One that is embedded in a struct of the project has no name there.
func (g *routing) receivers(info *types.Info, s *ast.SelectorExpr, e *env) []placed {
	if sel := info.Selections[s]; len(sel.Index()) > 1 && routerOf(sel.Recv()) == nil {
		t := sel.Recv()
		var field *types.Var
		for _, i := range sel.Index()[:len(sel.Index())-1] {
			field = structOf(t).Field(i)
			t = field.Type()
		}
		return g.inField(field, e)
	}
	return g.which(info, s.X, e)
}

func (g *routing) inField(field *types.Var, e *env) []placed {
	var all []placed
	for _, p := range g.w.puts[field.Origin()] {
		if p.expr != nil {
			all = append(all, g.which(p.info, p.expr, e)...)
		}
	}
	if len(all) == 0 && routerOf(field.Type()) != nil { // the field is the router itself, and nobody has to make it
		if _, pointer := types.Unalias(field.Type()).(*types.Pointer); !pointer {
			return []placed{{id: field.Origin(), router: routerOf(field.Type()), method: "*"}}
		}
	}
	if len(all) == 0 {
		return []placed{{router: routerOf(field.Type()), method: "*"}}
	}
	return all
}

// which gives the routers that an expression can be.
func (g *routing) which(info *types.Info, e ast.Expr, env *env) []placed {
	var all []placed
	for _, o := range g.w.origins(info, e, env, func(info *types.Info, c *ast.CallExpr) bool {
		f := function(info, c.Fun)
		return f != nil && g.outer(f)
	}) {
		var id any
		switch {
		case o.unknown && o.at != nil && o.at.Name() == "DefaultServeMux" && o.at.Pkg().Path() == "net/http":
			id = "net/http"
		case o.unknown && o.at != nil && routerOf(o.at.Type()) != nil: // a field that nobody sets is a router, unless it is a pointer to one
			if _, pointer := types.Unalias(o.at.Type()).(*types.Pointer); !pointer {
				id = o.at
			}
		case o.zero != nil:
			if _, pointer := types.Unalias(o.zero).(*types.Pointer); pointer {
				continue // nil is no router
			}
			id = o.at
		case o.expr != nil && routerOf(typeIn(o.info, o.expr)) != nil:
			id = o.expr
		}
		one := placed{id: id, called: !o.uncalled, router: cmp.Or(routerOf(typeIn(info, e)), routerOf(o.typeOf())), method: "*"}
		if c, ok := o.expr.(*ast.CallExpr); ok && id != nil {
			if s, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && o.info.Selections[s] != nil {
				all = append(all, g.part(o, c, s)...)
				continue
			}
		}
		all = append(all, one)
	}
	return all
}

// part is for a method of a router that gives a router: the same one, or a part of it.
func (g *routing) part(o origin, c *ast.CallExpr, s *ast.SelectorExpr) []placed {
	if g.parting[c] { // `r = r.WithPrefix("/a")` is a part of what `r` is without it
		return nil
	}
	g.parting[c] = true
	defer delete(g.parting, c)
	in := g.receivers(o.info, s, o.env)
	r, x, ok := registers(function(o.info, c.Fun))
	if s.Sel.Name == "Subrouter" {
		for i := range in {
			in[i].below = false
		}
	}
	if !ok || x.kind == runs || len(c.Args) < max(x.path, x.method) {
		return in
	}
	var all []placed
	for _, p := range in {
		switch {
		case x.kind == allows:
			for _, m := range g.words(o.info, c.Args, o.env) {
				q := p
				if q.method = both(p.method, m); q.method != "" {
					all = append(all, q)
				}
			}
		case x.path > 0:
			for _, t := range g.w.known(o.info, c.Args[x.path-1], o.env) {
				q := p
				q.prefix, q.below = r.joined(p.prefix, t), x.below
				all = append(all, q)
			}
		default:
			all = append(all, p)
		}
	}
	return all
}

// serves says that a value has a method ServeHTTP.
func serves(t types.Type) bool { return serveHTTP(t) != nil }

func serveHTTP(t types.Type) *types.Func {
	if t == nil {
		return nil
	}
	o, _, _ := types.LookupFieldOrMethod(t, true, nil, "ServeHTTP")
	f, _ := o.(*types.Func)
	return f
}

// canServe says that a function can answer a request, or that a list has such functions: it gets the request, or something that this repository made for it.
func (g *routing) canServe(t types.Type) bool {
	if t == nil {
		return false
	}
	if serves(t) {
		return true
	}
	if l, ok := t.Underlying().(interface{ Elem() types.Type }); ok {
		if _, pointer := l.(*types.Pointer); !pointer {
			return g.canServe(l.Elem())
		}
	}
	if s, ok := t.Underlying().(*types.Signature); ok {
		for p := range s.Params().Variables() {
			if n := named(p.Type()); n != nil && n.Obj().Pkg() != nil && (g.read[n.Obj().Pkg()] || routerPackage(n.Obj().Pkg()) || isType(n, "net/http", "Request") || isType(n, "net/http", "ResponseWriter") || isType(n, "context", "Context")) {
				return true
			}
		}
	}
	return false
}

// handles says that a value is a handler of `net/http`, or a function that can be one.
func handles(t types.Type) bool {
	s := signature(t)
	return serves(t) || s != nil && s.Params().Len() == 2 && isType(s.Params().At(0).Type(), "net/http", "ResponseWriter") && isType(s.Params().At(1).Type(), "net/http", "Request")
}

// makes says that a function gives a handler for a handler. It runs around what it gets.
func (g *routing) makes(t types.Type) bool {
	if t == nil {
		return false
	}
	if l, ok := t.Underlying().(*types.Slice); ok {
		return g.makes(l.Elem())
	}
	s, ok := t.Underlying().(*types.Signature)
	return ok && g.anyServes(s.Params()) && g.anyServes(s.Results())
}

func (g *routing) anyServes(of *types.Tuple) bool {
	for v := range of.Variables() {
		if g.canServe(v.Type()) {
			return true
		}
	}
	return false
}

func always(*types.Info, *ast.CallExpr) bool { return true }

// behind gives what serves if this handler gets a request.
func (g *routing) behind(o origin) answers {
	to := answers{}
	g.find(o, "", &to, 0)
	return to
}

func (g *routing) find(from origin, strip string, to *answers, depth int) {
	if from.unknown || from.expr == nil && !from.isList || depth > 20 {
		to.unknown = true
		return
	}
	if from.isList {
		for _, e := range from.list {
			g.find(origin{info: from.info, expr: e, env: from.env}, strip, to, depth+1)
		}
		return
	}
	if kv, ok := from.expr.(*ast.KeyValueExpr); ok {
		from.expr = kv.Value
	}
	if k := (seen{from.expr, strip, from.env}); to.seen[k] {
		return
	} else if to.seen == nil {
		to.seen = map[seen]bool{k: true}
	} else {
		to.seen[k] = true
	}
	if from.part > 0 {
		rs := g.w.results(from)
		for _, r := range rs {
			g.find(r, strip, to, depth+1)
		}
		to.unknown = to.unknown || len(rs) == 0
		return
	}
	static := typeIn(from.info, from.expr)
	if routerOf(static) != nil {
		for _, r := range g.which(from.info, from.expr, from.env) {
			r.strip = strip
			to.routers = append(to.routers, r)
		}
		return
	}
	// own is the method of the value, if its type says which one it is.
	var own *types.Func
	if f := serveHTTP(static); f != nil && !types.IsInterface(receiverType(f)) && signature(static) == nil {
		own = f
	}
	for _, o := range g.w.origins(from.info, from.expr, from.env, always) {
		if o.isList {
			g.find(o, strip, to, depth+1)
			continue
		}
		if o.expr == nil || o.unknown {
			if own != nil {
				g.method(own, static, from.env, strip, to, depth)
			} else {
				to.unknown = to.unknown || o.zero == nil
			}
			continue
		}
		t := typeIn(o.info, o.expr)
		if f := function(o.info, o.expr); f != nil {
			if s, ok := o.expr.(*ast.SelectorExpr); ok && f.Name() == "ServeHTTP" && o.info.Selections[s] != nil && o.info.Selections[s].Kind() == types.MethodVal {
				g.find(origin{info: o.info, expr: s.X, env: o.env}, strip, to, depth+1)
			} else {
				g.serve(server{name: g.r.name(f)}, f.Origin(), o.env, strip, to, depth)
			}
			continue
		}
		if routerOf(t) != nil {
			g.find(origin{info: o.info, expr: o.expr, env: o.env}, strip, to, depth+1)
			continue
		}
		switch x := o.expr.(type) {
		case *ast.FuncLit:
			g.serve(server{g.r.lits[x].name, x}, x, o.env, strip, to, depth)
		case *ast.CompositeLit:
			if g.handed(o, x.Elts, strip, to, depth) {
				if own := serveHTTP(t); own != nil && !g.outer(own) {
					to.around = append(to.around, server{name: g.r.name(own)})
				}
			} else if serves(t) {
				g.method(serveHTTP(t), t, o.env, strip, to, depth)
			} else if _, list := t.Underlying().(*types.Struct); list {
				to.unknown = true
			}
		case *ast.CallExpr:
			g.made(o, x, t, strip, to, depth)
		default:
			to.unknown = true
		}
	}
}

// made is for a handler that a call gives.
func (g *routing) made(o origin, c *ast.CallExpr, t types.Type, strip string, to *answers, depth int) {
	f := function(o.info, c.Fun)
	if isFunc(f, "net/http", "StripPrefix") && len(c.Args) == 2 {
		for _, s := range g.w.known(o.info, c.Args[0], o.env) {
			g.find(origin{info: o.info, expr: c.Args[1], env: o.env}, strip+s, to, depth+1)
		}
		return
	}
	from := c.Args
	if s, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && o.info.Selections[s] != nil && serves(typeIn(o.info, s.X)) {
		from = append([]ast.Expr{s.X}, from...) // `handler.WithLog()`
	}
	own := serveHTTP(t)
	known := own != nil && !types.IsInterface(receiverType(own)) && signature(t) == nil
	if known && !slices.ContainsFunc(from, func(e ast.Expr) bool { return handles(typeIn(o.info, e)) }) {
		g.method(own, t, o.env, strip, to, depth) // a function in the arguments can be anything that this type needs
		return
	}
	if g.handed(o, from, strip, to, depth) {
		to.around = append(to.around, g.callees(o, c)...)
		return
	}
	if f != nil && g.outer(f) && !types.IsInterface(receiverType(f)) {
		to.by = append(to.by, server{name: g.r.name(f)})
		return
	}
	rs := g.w.results(o)
	for _, r := range rs {
		g.find(r, strip, to, depth+1)
	}
	to.unknown = to.unknown || len(rs) == 0
}

// callees gives the functions of the repository that a call can run.
func (g *routing) callees(o origin, c *ast.CallExpr) []server {
	if f := function(o.info, c.Fun); f != nil {
		if g.outer(f) {
			return nil
		}
		return []server{{name: g.r.name(f)}}
	}
	var all []server
	for _, x := range g.w.origins(o.info, c.Fun, o.env, always) {
		if l, ok := x.expr.(*ast.FuncLit); ok {
			all = append(all, server{g.r.lits[l].name, l})
		} else if y, ok := x.expr.(*ast.CallExpr); ok {
			all = append(all, g.callees(x, y)...) // `chain(a, b)(h)`
		} else if x.expr != nil {
			if f := function(x.info, x.expr); f != nil && !g.outer(f) {
				all = append(all, server{name: g.r.name(f)})
			}
		}
	}
	return all
}

// handed looks for what can serve in the arguments of a call or in the fields of a struct. It is true if there is something.
func (g *routing) handed(o origin, es []ast.Expr, strip string, to *answers, depth int) bool {
	any := false
	for _, e := range es {
		if kv, ok := e.(*ast.KeyValueExpr); ok {
			e = kv.Value
		}
		t := typeIn(o.info, e)
		if t == nil || o.info.Types[e].IsNil() || !g.canServe(t) && !g.makes(t) {
			continue
		}
		any = true
		if g.makes(t) {
			around := answers{}
			g.find(origin{info: o.info, expr: e, env: o.env}, strip, &around, depth+1)
			to.around = append(to.around, around.by...)
			continue
		}
		g.find(origin{info: o.info, expr: e, env: o.env}, strip, to, depth+1)
	}
	return any
}

// method says that the method of a value serves.
func (g *routing) method(f *types.Func, t types.Type, env *env, strip string, to *answers, depth int) {
	if routerOf(receiverType(f)) != nil { // a struct that embeds a router
		o, index, _ := types.LookupFieldOrMethod(t, true, nil, "ServeHTTP")
		field := (*types.Var)(nil)
		for _, i := range index[:len(index)-1] {
			field = structOf(t).Field(i)
			t = field.Type()
		}
		if o != nil && field != nil {
			for _, r := range g.inField(field, env) {
				r.strip = strip
				to.routers = append(to.routers, r)
			}
		}
		return
	}
	g.serve(server{name: g.r.name(f)}, f.Origin(), env, strip, to, depth)
}

// serve adds a function, with the routers that it gives the request to.
func (g *routing) serve(s server, f any, env *env, strip string, to *answers, depth int) {
	to.by = append(to.by, s)
	for _, o := range g.w.serving[f] {
		if routerOf(typeIn(o.info, o.expr)) != nil || types.IsInterface(typeIn(o.info, o.expr)) {
			inner := answers{}
			o.env = env
			g.find(o, strip, &inner, depth+1)
			to.routers = append(to.routers, inner.routers...)
		}
	}
}

// locations gives each place of a router. `within` has the routers whose places are looked for now.
func (g *routing) locations(id any, within []any) []location {
	if id == nil {
		return []location{{prefix: unknown, cut: unknown, method: "*"}}
	}
	if slices.Contains(within, id) {
		return nil
	}
	if all, ok := g.places[id]; ok && within == nil {
		return all
	}
	all, shut := slices.Clone(g.tops[id]), false
	for _, r := range g.routes {
		for _, p := range r.to.routers {
			if p.id != id {
				continue
			}
			for _, l := range g.locations(r.in, append(slices.Clone(within), id)) {
				m := both(l.method, r.method)
				if m == "" {
					shut = true
					continue
				}
				in := location{l.cut + p.strip, l.cut + p.strip, m, slices.Clone(l.within), slices.Concat(l.around, r.to.around, g.runs[r.in])}
				if r.mount && p.router == r.router {
					in.prefix, in.cut = g.taken(r, l).path, l.cut
				}
				if s := g.taken(r, l); !strings.Contains(s.path, unknown) {
					in.within = append(in.within, s)
				}
				all = append(all, in)
			}
		}
	}
	if len(all) == 0 && !shut { // nothing here puts it anywhere, or only into itself
		all = []location{{method: "*"}}
	}
	if within == nil {
		g.places[id] = all
	}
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
		if s.method == "" {
			continue
		}
		computed := strings.Contains(s.path+s.method, unknown)
		if !computed && slices.ContainsFunc(l.within, func(w taken) bool {
			return !w.meets(s.path) && !(s.below && taken{path: s.path, below: true}.meets(w.path))
		}) {
			continue // the router around it never gives it such a request
		}
		by := r.to.by
		if len(r.forwards) > 0 {
			by = nil // the generated function does nothing else
		} else if r.to.unknown {
			by = append(slices.Clone(by), server{})
		}
		for _, f := range by {
			g.keep(f)
			switch {
			case computed:
				g.lose(r.at, "serves a path that is computed", s, f)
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
		if computed {
			for _, to := range r.forwards {
				g.r.emit(line{Rel: "forwards", FromAmong: g.r.httpGroup(s.method, tail(s)), To: to, Hole: g.r.at(r.at) + " serves a path that is computed"})
			}
			continue
		}
		for _, to := range r.forwards {
			for _, op := range s.names() {
				g.r.emit(line{Rel: "forwards", From: op, To: to, At: g.r.at(r.at)})
			}
		}
		if len(by)+len(r.forwards) == 0 {
			continue
		}
		for _, f := range slices.Concat(l.around, r.to.around, g.runs[r.in]) {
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
		name, words = name+" that end with "+end, set{end: true, anyPart: true, anyParts: true}
	}
	return r.group(name+" in "+r.unit, folders, words)
}

// lose is a hole for a path that is not known, or only in parts.
func (g *routing) lose(at token.Pos, why string, s taken, f server) {
	g.r.emit(line{Rel: "serves", From: f.name, Among: g.r.httpGroup(s.method, tail(s)), Hole: g.r.at(at) + " " + why})
}
