package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"regexp"
	"slices"
	"strings"
)

// What serves if a handler gets a request: a function, or a router with routes of its own.
//
//   - A function that this repository gives a handler to is entered, to see what it gives. `wrap(api.rules)` leads to `api.rules` if the function that `wrap` gives calls it. What
//     `wrap` itself runs can matter too, and it gets the handlers of all other routes, so a link to it would lead from each route to each handler. It is a hole of this one route,
//     with a sentence.
//   - Of a library only the packages in `known` are taken to call the handler that they get. For each other one the handler is a hole.
//   - A struct that has its `ServeHTTP` from a field is the handler in that field.

// answers is what stands behind a handler.
type answers struct {
	by, around []server
	makers     []server // the functions that give the ones in `by`: `planHandler(s)`
	routers    []placed
	unknown    bool
	nothing    bool // it is nil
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

// known are packages whose functions give a handler that calls the one that they get.
var known = regexp.MustCompile(`^net/http$|^golang.org/x/net/http2/h2c$|/otelhttp$|/promhttp$|^github.com/(gorilla|go-chi|gin-gonic|gin-contrib|labstack|justinas|rs/cors|rs/zerolog|NYTimes|klauspost/compress|felixge/httpsnoop|CAFxX/httpcompression|unrolled/secure|ulule/limiter|didip/tollbooth|getsentry/sentry-go|prometheus/client_golang|prometheus/common)(/|$)|^filippo.io/csrf|^connectrpc.com/|^github.com/AdguardTeam/golibs/netutil/httputil$`)

// find goes from a handler to what serves.
func (g *routing) find(from origin, strip string, to *answers, depth int) {
	switch {
	case g.w.question != nil:
		return
	case from.isList:
		for _, e := range from.list {
			g.find(origin{info: from.info, expr: e, frame: from.frame}, strip, to, depth+1)
		}
		return
	case from.unknown || from.expr == nil || depth > 20:
		to.unknown = to.unknown || from.zero == nil
		to.nothing = to.nothing || from.zero != nil
		return
	}
	if kv, ok := from.expr.(*ast.KeyValueExpr); ok {
		from.expr = kv.Value
	}
	if from.part > 0 {
		r, read := g.w.result(from)
		if !read {
			r = lost
		}
		g.find(r, strip, to, depth+1)
		return
	}
	static := typeIn(from.info, from.expr)
	if routerOf(static) != nil {
		g.toRouter(g.which(from), strip, to)
		return
	}
	if isList(static) {
		all, known := g.w.elements(from)
		for _, e := range all {
			g.find(e, strip, to, depth+1)
		}
		to.unknown = to.unknown || !known
		return
	}
	// own is the method of the value, if its type says which one it is.
	var own *types.Func
	if f := serveHTTP(static); f != nil && !types.IsInterface(receiverType(f)) && signature(static) == nil {
		own = f
	}
	o := g.w.follow(from, always)
	if o.isList || g.w.question != nil {
		g.find(o, strip, to, depth+1)
		return
	}
	if o.at != nil && routerOf(o.at.Type()) != nil { // `var h http.Handler = http.DefaultServeMux`
		g.toRouter(g.router(o, nil), strip, to)
		return
	}
	if o.expr == nil || o.unknown {
		if own != nil {
			if o.expr = nil; o.zero == nil {
				o = from
				if g.w.walking[from.place()] {
					o = lost
				}
			}
			g.method(own, static, o, strip, to, depth)
		} else {
			g.find(o, strip, to, depth+1)
		}
		return
	}
	t := typeIn(o.info, o.expr)
	if f := function(o.info, o.expr); f != nil {
		s, ok := o.expr.(*ast.SelectorExpr)
		isMethod := ok && o.info.Selections[s] != nil && o.info.Selections[s].Kind() == types.MethodVal
		recv := lost
		if isMethod {
			recv = origin{info: o.info, expr: s.X, frame: o.frame}
		}
		if isMethod && f.Name() == "ServeHTTP" {
			g.find(recv, strip, to, depth+1)
		} else {
			if isMethod && types.IsInterface(receiverType(f)) {
				if m := g.w.methodOf(g.w.follow(recv, never), f); m != nil {
					f = m
				}
			}
			g.serve(server{name: g.r.name(f), of: f.Origin()}, f.Origin(), recv, o.frame, strip, to, depth)
		}
		return
	}
	if routerOf(t) != nil {
		g.toRouter(g.which(o), strip, to)
		return
	}
	switch x := o.expr.(type) {
	case *ast.FuncLit:
		if o.frame != nil && g.closure(o, x, strip, to, depth) {
			return
		}
		g.serve(server{name: g.r.lits[x].name, of: x, lit: x}, x, lost, o.frame, strip, to, depth)
	case *ast.CompositeLit:
		own := serveHTTP(t)
		n := named(t)
		if own != nil && (n == nil || n.Obj().Pkg() == nil || g.read[n.Obj().Pkg()]) {
			g.method(own, t, o, strip, to, depth)
		} else if g.handed(o, x.Elts, strip, to, depth) {
			if own != nil && !g.transparent(own) {
				to.doubt("is inside of a value of a library")
			}
		} else if own != nil {
			g.method(own, t, o, strip, to, depth)
		} else {
			to.unknown = true
		}
	case *ast.CallExpr:
		g.made(o, x, t, strip, to, depth)
	default:
		to.unknown = true
	}
}

func (g *routing) toRouter(r placed, strip string, to *answers) {
	if r.nothing {
		to.nothing = true
		return
	}
	if r.strip = strip; strings.HasSuffix(strip, "/") { // then the path starts without one
		r.strip = unknown
	}
	if to.routers = append(to.routers, r); r.id.node == nil {
		to.unknown = true
	}
}

func (g *routing) transparent(f *types.Func) bool {
	return !g.outer(f) || f.Pkg() != nil && known.MatchString(f.Pkg().Path())
}

// doubt says that nobody here knows if these serve. It can be the function that gives the handler too, if there is one.
func (to *answers) doubt(why string, by ...server) {
	for i := range to.by {
		to.by[i].why = why
	}
	for i := range to.routers {
		to.routers[i].strip, to.routers[i].lost = another, true
	}
	for _, s := range by {
		s.why = "gives a handler that is not followed"
		to.by = append(to.by, s)
	}
	to.unknown = to.unknown || len(to.by) == 0
}

// add puts what is behind another handler to this.
func (to *answers) add(o answers) {
	to.by, to.around, to.routers, to.makers = append(to.by, o.by...), append(to.around, o.around...), append(to.routers, o.routers...), append(to.makers, o.makers...)
	to.unknown, to.nothing = to.unknown || o.unknown, to.nothing || o.nothing
}

// made is for a handler that a call gives.
func (g *routing) made(o origin, c *ast.CallExpr, t types.Type, strip string, to *answers, depth int) {
	f := function(o.info, c.Fun)
	if isFunc(f, "net/http", "StripPrefix") && len(c.Args) == 2 {
		g.find(origin{info: o.info, expr: c.Args[1], frame: o.frame}, strip+g.w.text(origin{info: o.info, expr: c.Args[0], frame: o.frame}), to, depth+1)
		return
	}
	from, away := c.Args, f != nil && g.outer(f)
	if s, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && away && o.info.Selections[s] != nil && serves(typeIn(o.info, s.X)) {
		from = append([]ast.Expr{s.X}, from...) // `handler.WithLog()`
	}
	own := serveHTTP(t)
	known := own != nil && !types.IsInterface(receiverType(own)) && signature(t) == nil
	if known && !slices.ContainsFunc(from, func(e ast.Expr) bool { return handles(typeIn(o.info, e)) }) {
		in, read := g.w.result(o)
		if !read || in.expr == nil { // a function in the arguments can be anything that this type needs
			in = o
		}
		made := answers{}
		g.method(own, t, in, strip, &made, depth)
		g.madeBy(&made, o, c)
		to.add(made)
		return
	}
	inner, by := answers{}, g.callees(o, c)
	gets := g.handed(o, from, strip, &inner, depth)
	if !away {
		exact := answers{}
		r, read := g.w.result(o)
		if !read {
			r = lost
		}
		g.find(r, strip, &exact, depth+1)
		if !exact.unknown || !gets {
			if gets && len(exact.by)+len(exact.routers) > 0 {
				exact.around = append(exact.around, by...)
				if !exact.has(inner) {
					inner.doubt("is given to a function that makes the handler, which is not seen to call it")
					exact.by = append(exact.by, inner.by...)
				}
			} else if !gets {
				g.madeBy(&exact, o, c)
			}
			to.add(exact)
			return
		}
		plain := func(t types.Type) bool {
			n, ok := types.Unalias(t).(*types.Named)
			return !ok || signature(n) != nil || isType(n, "net/http", "Handler")
		}
		if !plain(t) || slices.ContainsFunc(from, func(e ast.Expr) bool { return serves(typeIn(o.info, e)) && !plain(typeIn(o.info, e)) }) || slices.ContainsFunc(by, func(s server) bool { return g.usesPath(s.of, nil).strips || g.hasRouter(s.of) }) {
			inner.doubt("is given to a function that makes the handler in a way that is not followed", by...)
		}
	}
	if gets {
		if len(by) == 0 {
			inner.doubt("is given to a function that is not known")
		} else if f, ok := by[0].of.(*types.Func); ok && !g.transparent(f) {
			inner.doubt("is inside of what "+g.r.name(f)+" gives", by...)
		}
		g.moved(&inner, slices.Concat(inner.around, by))
		inner.around = append(inner.around, slices.DeleteFunc(by, func(s server) bool { f, ok := s.of.(*types.Func); return ok && g.outer(f) })...)
		to.add(inner)
		return
	}
	if away && !types.IsInterface(receiverType(f)) {
		to.by = append(to.by, server{name: g.r.name(f), of: f.Origin()})
		return
	}
	to.unknown = true
}

// madeBy notes the function of this repository that gives these. The code at the route calls it, and who asks for a page or for what a change touches asks for
// `planHandler`, and not for the function without a name in it. A function that makes a router is none, since most routes of that one are not about it.
func (g *routing) madeBy(to *answers, o origin, c *ast.CallExpr) {
	if len(to.by) == 0 || len(to.routers) > 0 {
		return
	}
	for _, s := range g.callees(o, c) {
		f, ok := s.of.(*types.Func)
		if sel, is := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && is && types.IsInterface(receiverType(f)) {
			if m := g.w.methodOf(g.w.quiet(origin{info: o.info, expr: sel.X, frame: o.frame}), f); m != nil {
				f, s = m, server{name: g.r.name(m), of: m}
			}
		}
		if !ok || !g.outer(f) {
			to.makers = append(to.makers, s)
		}
	}
}

// has says that these have each function of another one, or that it has none.
func (to *answers) has(o answers) bool {
	return !slices.ContainsFunc(o.by, func(s server) bool {
		return !slices.ContainsFunc(slices.Concat(to.by, to.around), func(t server) bool { return t.name == s.name })
	})
}

// closure is for a function without a name that another function gives. If it calls a handler that it has from there, it stands around that one. A handler of a library
// is only what it works with.
func (g *routing) closure(o origin, l *ast.FuncLit, strip string, to *answers, depth int) bool {
	inside, gets := answers{}, false
	for _, s := range g.w.serving[l] {
		has := false
		ast.Inspect(s.expr, func(x ast.Node) bool {
			if id, ok := x.(*ast.Ident); ok {
				v, ok := s.info.Uses[id].(*types.Var)
				has = has || ok && !v.IsField() && !around(l, v.Pos()) && g.w.homes[v] != nil
				gets = gets || has && g.w.params[v] != nil && g.canServe(v.Type())
			}
			return !has
		})
		if has {
			s.frame = o.frame
			g.find(s, strip, &inside, depth+1)
		}
	}
	if inside.unknown && gets {
		to.add(inside)
		return true
	}
	if len(inside.by)+len(inside.routers) == 0 || len(inside.routers) == 0 && !gets && !slices.ContainsFunc(inside.by, func(s server) bool { f, ok := s.of.(*types.Func); return !ok || !g.outer(f) }) {
		return false
	}
	g.moved(&inside, []server{{of: l}})
	to.add(inside)
	return true
}

// hasRouter says that a function of this repository has a router of its own in it.
func (g *routing) hasRouter(of any) bool {
	f, ok := of.(*types.Func)
	if b, read := g.r.bodies[f]; ok && read {
		if _, done := g.owns[f]; !done {
			has := false
			ast.Inspect(b.decl, func(x ast.Node) bool {
				if e, ok := x.(*ast.CallExpr); ok && !has {
					has = routerOf(typeIn(b.pkg.TypesInfo, e)) != nil
				}
				return !has
			})
			g.owns[f] = has
		}
		return g.owns[f]
	}
	return false
}

// callees gives the function that a call runs.
func (g *routing) callees(o origin, c *ast.CallExpr) []server {
	if f := function(o.info, c.Fun); f != nil {
		return []server{{name: g.r.name(f), of: f.Origin()}}
	}
	x := g.w.follow(origin{info: o.info, expr: c.Fun, frame: o.frame}, always)
	if l, ok := x.expr.(*ast.FuncLit); ok {
		return []server{{name: g.r.lits[l].name, of: l, lit: l}}
	} else if y, ok := x.expr.(*ast.CallExpr); ok {
		return g.callees(x, y) // `chain(a, b)(h)`
	} else if x.expr != nil {
		if f := function(x.info, x.expr); f != nil {
			return []server{{name: g.r.name(f), of: f.Origin()}}
		}
	}
	return nil
}

// handed looks for what can serve in the arguments of a call or in the fields of a struct. It is true if there is something.
func (g *routing) handed(o origin, es []ast.Expr, strip string, to *answers, depth int) bool {
	any := false
	for _, e := range es {
		if kv, ok := e.(*ast.KeyValueExpr); ok {
			e = kv.Value
		}
		t := typeIn(o.info, e)
		if o.info.Types[e].IsNil() || !g.canServe(t) && !g.makes(t) {
			to.nothing = to.nothing || o.info.Types[e].IsNil()
			continue
		}
		any = true
		if g.makes(t) {
			around := answers{}
			g.find(origin{info: o.info, expr: e, frame: o.frame}, strip, &around, depth+1)
			to.around = append(to.around, slices.Concat(around.by, around.makers)...)
			continue
		}
		g.find(origin{info: o.info, expr: e, frame: o.frame}, strip, to, depth+1)
	}
	return any
}

// method says that the method of a value serves. A struct can have it from a field, which is a router or any other handler.
func (g *routing) method(f *types.Func, t types.Type, of origin, strip string, to *answers, depth int) {
	_, index, _ := types.LookupFieldOrMethod(t, true, nil, "ServeHTTP")
	if len(index) > 1 && (routerOf(receiverType(f)) != nil || types.IsInterface(receiverType(f))) {
		o := g.w.field(g.w.follow(of, never), t, index[:len(index)-1], token.NoPos, nil)
		if r := routerOf(receiverType(f)); r != nil {
			g.toRouter(g.router(g.w.follow(o, never), r), strip, to)
		} else {
			g.find(o, strip, to, depth+1)
		}
		return
	}
	g.serve(server{name: g.r.name(f), of: f.Origin()}, f.Origin(), of, of.frame, strip, to, depth)
}

// serve adds a function, with the routers that it gives the request to. `recv` is the value of a method.
func (g *routing) serve(s server, f any, recv origin, in *frame, strip string, to *answers, depth int) {
	inside := answers{}
	if m, ok := f.(*types.Func); ok {
		if in = nil; m.Signature().Recv() != nil && (recv.expr != nil || recv.zero != nil) {
			in = &frame{of: f, binds: map[*types.Var]origin{m.Signature().Recv(): recv}, path: fmt.Sprintf("%s.%d", recv.frame.name(), m.Pos()), depth: recv.frame.deep() + 1, from: recv.frame}
		}
	}
	for _, o := range g.w.serving[f] {
		if routerOf(typeIn(o.info, o.expr)) != nil || types.IsInterface(typeIn(o.info, o.expr)) {
			inner := answers{}
			o.frame = in
			g.find(o, strip, &inner, depth+1)
			inside.add(inner)
		}
	}
	if m, ok := f.(*types.Func); len(inside.by) == 0 || !ok || m.Name() != "ServeHTTP" {
		to.by, inside.by = append(to.by, s), nil // it is a handler that uses another one
	}
	if len(inside.by)+len(inside.routers) > 0 { // it stands around them
		g.moved(&inside, []server{s})
		inside.around = append(inside.around, s)
		inside.unknown, inside.nothing = false, false // the calls of this function say so
		to.add(inside)
	}
}
