package main

import (
	"go/ast"
	"go/types"
	"strings"
)

// What serves if a handler gets a request: a function, or a router with routes of its own.

// answers is what stands behind a handler.
type answers struct {
	by, around []server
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
		g.serve(server{name: g.r.lits[x].name, of: x, lit: x}, x, lost, o.frame, strip, to, depth)
	case *ast.CompositeLit:
		own := serveHTTP(t)
		n := named(t)
		if own != nil && (n == nil || n.Obj().Pkg() == nil || g.read[n.Obj().Pkg()]) {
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

// made is for a handler that a call gives.
func (g *routing) made(o origin, c *ast.CallExpr, t types.Type, strip string, to *answers, depth int) {
	to.unknown = true // see what it gives
}

// handed looks for what can serve in the arguments of a call or in the fields of a struct. It is true if there is something.
func (g *routing) handed(o origin, es []ast.Expr, strip string, to *answers, depth int) bool {
	any := false
	for _, e := range es {
		if kv, ok := e.(*ast.KeyValueExpr); ok {
			e = kv.Value
		}
		t := typeIn(o.info, e)
		if o.info.Types[e].IsNil() || !g.canServe(t) {
			to.nothing = to.nothing || o.info.Types[e].IsNil()
			continue
		}
		any = true
		g.find(origin{info: o.info, expr: e, frame: o.frame}, strip, to, depth+1)
	}
	return any
}

// method says that the method of a value serves. A struct can have it from a field, which is a router or any other handler.
func (g *routing) method(f *types.Func, t types.Type, of origin, strip string, to *answers, depth int) {
	_, index, _ := types.LookupFieldOrMethod(t, true, nil, "ServeHTTP")
	if len(index) > 1 && (routerOf(receiverType(f)) != nil || types.IsInterface(receiverType(f))) {
		to.unknown = true
		return
	}
	g.serve(server{name: g.r.name(f), of: f.Origin()}, f.Origin(), of, of.frame, strip, to, depth)
}

// serve adds a function, with the routers that it gives the request to. `recv` is the value of a method.
func (g *routing) serve(s server, f any, recv origin, in *frame, strip string, to *answers, depth int) {
	to.by = append(to.by, s)
}
