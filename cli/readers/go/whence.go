package main

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"path"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

// Where a value comes from: the way back from a place in the code to the expressions that made what is there. `flow.go` goes forward, for
// functions and for nothing else. This goes back, for the few values that a route is made of: a router, a path and a handler.
//
// A route is often registered by a helper, as in `func (s *Server) handle(path string, h http.HandlerFunc) { s.mux.HandleFunc(path, h) }`. With all values
// of `path` and all of `h`, each path would lead to each handler. So a call of the helper gives both at once: an `env` has what one chain of calls
// gives to the parameters, and `each` tries every chain. The same holds for a loop over a table of routes.
//
// What is not known is `unknown`, in a text and as an origin, and never nothing.

// Above these numbers of calls around a place, of ways to it and of texts, a value counts as not known.
const mostCalls, mostWays, mostTexts = 12, 3000, 64

// origin is an expression with the package that has it. With `part` it is one of the values that a call gives, counted from 1. A list has the last
// arguments of a call.
type origin struct {
	info    *types.Info
	expr    ast.Expr
	part    int
	list    []ast.Expr
	isList  bool
	zero    types.Type // of a variable that nobody gave a value
	at      types.Object
	env     *env
	unknown bool
	// It is a parameter of a function that nothing calls or keeps.
	uncalled bool
	passed   ast.Expr // for a call that gives a function a router: that function
}

func (o origin) typeOf() types.Type {
	if o.expr == nil {
		return o.zero
	}
	return typeIn(o.info, o.expr)
}

// put is a value that a variable gets.
type put struct {
	origin
	in *ast.CompositeLit // the struct whose field gets it
	// For a variable of a function: where the statement ends, the block and the outermost loop around it, and the function.
	after       token.Pos
	block, loop ast.Node
	of          any
}

// typeIn gives the type of an expression, or the one that says that it is not known.
func typeIn(info *types.Info, e ast.Expr) types.Type {
	if t := info.TypeOf(e); t != nil {
		return t
	}
	return types.Typ[types.Invalid]
}

func around(n ast.Node, p token.Pos) bool {
	if d, ok := n.(*ast.FuncDecl); n == nil || ok && d == nil {
		return false
	}
	return n.Pos() <= p && p < n.End()
}

// before leaves out what a variable no longer has at a place of its function, since a later statement on the way there gives it another value. `param` says
// if it still can be what the caller gave.
func (w *whence) before(puts []put, p token.Pos) (left []put, param bool) {
	if len(puts) == 0 || slices.ContainsFunc(puts, func(x put) bool { return x.of == nil || x.of != puts[0].of || x.isList }) || slices.ContainsFunc(w.within[puts[0].of], func(l *ast.FuncLit) bool { return around(l, p) }) {
		return puts, true // a function without a name can run at any time
	}
	last := token.NoPos
	for _, x := range puts {
		if x.after <= p && around(x.block, p) {
			last = max(last, x.after)
		}
	}
	for _, x := range puts {
		if x.after >= last && x.after <= p || x.after > p && around(x.loop, p) {
			left = append(left, x)
		}
	}
	return left, last == token.NoPos
}

// env has what a variable is in this chain of calls.
type env struct {
	up    *env
	of    any // the function or the loop
	binds map[*types.Var]origin
	depth int
}

func (e *env) get(v *types.Var) (origin, bool) {
	for ; e != nil; e = e.up {
		if o, ok := e.binds[v]; ok {
			return o, true
		}
	}
	return origin{}, false
}

// times counts the calls of a function in this chain.
func (e *env) times(of any) (n int) {
	for ; e != nil; e = e.up {
		if e.of == of {
			n++
		}
	}
	return n
}

func (e *env) any(is func(of any) bool) bool {
	for ; e != nil; e = e.up {
		if is(e.of) {
			return true
		}
	}
	return false
}

func (e *env) with(of any, binds map[*types.Var]origin) *env {
	n := &env{e, of, binds, 1}
	if e != nil {
		n.depth = e.depth + 1
	}
	return n
}

var none env

type whence struct {
	v       *values
	puts    map[*types.Var][]put
	leaked  map[*types.Var]bool // code that is not read has its address, so it can change it
	calls   map[any][]origin    // the calls of a function, or of one without a name
	params  map[*types.Var]any  // the function of each parameter and receiver
	loops   map[*types.Var]*loop
	returns map[any][]*ast.ReturnStmt
	infos   map[any]*types.Info
	serving map[any][]origin // each value whose ServeHTTP a function calls
	texts   map[reading]set  // what is known so far of a text that is made of itself
	again   bool             // one of these was asked for
	walking map[reading]bool
	inside  map[entered]*env
	within  map[any][]*ast.FuncLit // the functions without a name in another one
	missing any                    // a function or a loop whose variables `env` lacks
}

// entered is a call that is followed to what its function returns. It has one env each time, so that who comes back to it can see that.
type entered struct {
	call *ast.CallExpr
	from *env
	of   any
}

// reading is a variable that is looked at in one chain of calls.
type reading struct {
	expr ast.Expr
	env  *env
}

type loop struct {
	info *types.Info
	stmt *ast.RangeStmt
}

func newWhence(v *values) *whence {
	w := &whence{v: v, puts: map[*types.Var][]put{}, leaked: map[*types.Var]bool{}, calls: map[any][]origin{}, params: map[*types.Var]any{}, loops: map[*types.Var]*loop{},
		returns: map[any][]*ast.ReturnStmt{}, infos: map[any]*types.Info{}, serving: map[any][]origin{}, texts: map[reading]set{}, walking: map[reading]bool{}, inside: map[entered]*env{}, within: map[any][]*ast.FuncLit{}}
	v.r.each(func(p *packages.Package, node ast.Node, owner types.Object) {
		if v, ok := owner.(*types.Var); ok {
			if e, ok := node.(ast.Expr); ok {
				w.put(v, put{origin: origin{info: p.TypesInfo, expr: e}})
			}
			w.read(p.TypesInfo, node, nil)
			return
		}
		f := owner.(*types.Func)
		w.declares(p.TypesInfo, f, f.Signature())
		w.read(p.TypesInfo, node, f)
	})
	for _, s := range v.sites { // a call of a function that a variable has
		if s.call != nil {
			for _, f := range s.fun {
				for g := range f.has {
					if g.lit != nil {
						w.calls[g.lit] = append(w.calls[g.lit], origin{info: s.info, expr: s.call})
					} else if g.fn != nil && !g.expr {
						w.calls[g.fn] = append(w.calls[g.fn], origin{info: s.info, expr: s.call})
					}
				}
			}
		}
	}
	for m, impls := range v.impls {
		for _, f := range impls {
			w.calls[f] = append(w.calls[f], w.calls[m]...)
		}
	}
	return w
}

// passes notes that a call of a router runs a function with a part of that router, as in `r.Route("/users", func(r chi.Router) { … })`.
func (w *whence) passes(info *types.Info, c *ast.CallExpr, f ast.Expr) {
	for _, o := range w.origins(info, f, nil, never) {
		var of any
		if l, ok := o.expr.(*ast.FuncLit); ok {
			of = l
		} else if o.expr != nil {
			if g := function(o.info, o.expr); g != nil {
				of = g.Origin()
			}
		}
		if of != nil {
			w.calls[of] = append(w.calls[of], origin{info: info, expr: c, passed: o.expr})
		}
	}
}

func (w *whence) declares(info *types.Info, f any, sig *types.Signature) {
	w.infos[f] = info
	for p := range sig.Params().Variables() {
		w.params[p] = f
	}
	if sig.Recv() != nil {
		w.params[sig.Recv()] = f
	}
}

func (w *whence) put(v types.Object, p put) {
	if v, ok := v.(*types.Var); ok && v != nil {
		if b, ok := v.Type().Underlying().(*types.Basic); !ok || b.Info()&types.IsString != 0 {
			w.puts[v.Origin()] = append(w.puts[v.Origin()], p)
		}
	}
}

// read notes what the code of one function puts into variables. `in` is that function.
func (w *whence) read(info *types.Info, node ast.Node, in any) {
	var stack []ast.Node
	local := func(p put) put { // of the statement that is read now
		p.of = in
		for i := len(stack) - 1; i >= 0; i-- {
			switch x := stack[i].(type) {
			case *ast.BlockStmt, *ast.CaseClause, *ast.CommClause, *ast.IfStmt, *ast.SwitchStmt, *ast.TypeSwitchStmt:
				if p.block == nil {
					p.block = x
				}
			case *ast.ForStmt, *ast.RangeStmt:
				if p.loop = x; p.block == nil {
					p.block = x
				}
			}
		}
		if p.after = stack[len(stack)-1].End(); p.block == nil {
			p.of = nil // a variable of the package
		}
		return p
	}
	of := func(e ast.Expr) types.Object {
		if id, ok := e.(*ast.Ident); ok && info.Defs[id] != nil {
			return info.Defs[id]
		}
		if s, ok := ast.Unparen(e).(*ast.StarExpr); ok {
			e = s.X
		}
		if i, ok := ast.Unparen(e).(*ast.IndexExpr); ok { // the list gets one more
			e = i.X
		}
		return object(info, e)
	}
	assigns := func(lhs, rhs []ast.Expr, plain bool) {
		for i, e := range lhs {
			switch {
			case !plain:
				w.put(of(e), local(put{origin: origin{unknown: true}}))
			case len(lhs) != len(rhs):
				w.put(of(e), local(put{origin: origin{info: info, expr: rhs[0], part: i + 1}}))
			default:
				o := origin{info: info, expr: rhs[i]}
				if _, ok := ast.Unparen(e).(*ast.IndexExpr); ok {
					o = origin{info: info, list: rhs[i : i+1], isList: true}
				}
				w.put(of(e), local(put{origin: o}))
			}
		}
	}
	ast.Inspect(node, func(x ast.Node) bool {
		if x == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		if l, ok := x.(*ast.FuncLit); !ok || l == node {
			stack = append(stack, x)
		}
		switch x := x.(type) {
		case *ast.FuncLit:
			w.within[in] = append(w.within[in], x)
			if sig, ok := typeIn(info, x).(*types.Signature); ok {
				w.declares(info, x, sig)
				w.read(info, x.Body, x)
			}
			return false
		case *ast.ReturnStmt:
			w.returns[in] = append(w.returns[in], x)
		case *ast.AssignStmt:
			assigns(x.Lhs, x.Rhs, x.Tok == token.ASSIGN || x.Tok == token.DEFINE)
		case *ast.ValueSpec:
			names := make([]ast.Expr, len(x.Names))
			for i, n := range x.Names {
				names[i] = n
			}
			if len(x.Values) > 0 {
				assigns(names, x.Values, true)
				return true
			}
			for _, n := range x.Names {
				if v, ok := info.Defs[n].(*types.Var); ok {
					w.put(v, local(put{origin: origin{zero: v.Type(), at: v}}))
				}
			}
		case *ast.RangeStmt:
			for _, e := range []ast.Expr{x.Key, x.Value} {
				if e != nil {
					if v, ok := of(e).(*types.Var); ok {
						w.loops[v] = &loop{info, x}
					}
				}
			}
		case *ast.UnaryExpr:
			if v, ok := object(info, x.X).(*types.Var); ok && x.Op == token.AND && isText(v.Type()) {
				w.leaked[v.Origin()] = true
			}
		case *ast.CompositeLit:
			st := structOf(typeIn(info, x))
			for i, e := range x.Elts {
				if kv, ok := e.(*ast.KeyValueExpr); ok {
					if k, ok := kv.Key.(*ast.Ident); ok && st != nil {
						w.put(info.Uses[k], put{origin: origin{info: info, expr: kv.Value}, in: x})
					}
				} else if st != nil && i < st.NumFields() {
					w.put(st.Field(i), put{origin: origin{info: info, expr: e}, in: x})
				}
			}
		case *ast.CallExpr:
			f := function(info, x.Fun)
			for _, a := range x.Args { // `json.Unmarshal(text, &config)`
				if u, ok := ast.Unparen(a).(*ast.UnaryExpr); ok && u.Op == token.AND && (f == nil || w.v.outer(f)) {
					if v, ok := object(info, u.X).(*types.Var); ok {
						w.leaked[v.Origin()] = true
					}
				}
			}
			if f != nil {
				w.calls[f.Origin()] = append(w.calls[f.Origin()], origin{info: info, expr: x})
				if s, ok := ast.Unparen(x.Fun).(*ast.SelectorExpr); ok && f.Name() == "ServeHTTP" && len(x.Args) == 2 {
					w.serving[in] = append(w.serving[in], origin{info: info, expr: s.X})
				}
			}
		}
		return true
	})
}

// each calls `try` with every chain of calls that leads to a place, as far as `try` asks for one: a parameter that it looks at has a value in the last call of
// `try` for this chain. It is false if there are too many.
func (w *whence) each(e *env, try func(*env)) bool {
	ways := 0
	var walk func(*env) bool
	walk = func(e *env) bool {
		if ways++; ways > mostWays {
			return false
		}
		w.missing = nil
		try(e)
		of := w.missing
		if of == nil {
			return true
		} else if e.times(of) > 1 { // it was asked for again, though it has a value
			return false
		}
		for _, b := range w.chances(of, e) {
			if !walk(e.with(of, b)) {
				return false
			}
		}
		return true
	}
	return walk(e)
}

// chances gives all that the variables of a function or a loop can be at once.
func (w *whence) chances(of any, e *env) []map[*types.Var]origin {
	var all []map[*types.Var]origin
	if l, ok := of.(*loop); ok {
		vars := [2]*types.Var{}
		for i, x := range []ast.Expr{l.stmt.Key, l.stmt.Value} {
			if id, ok := x.(*ast.Ident); ok {
				if vars[i], _ = l.info.Defs[id].(*types.Var); vars[i] == nil {
					vars[i], _ = l.info.Uses[id].(*types.Var)
				}
			}
		}
		of := func(o origin, i int) map[*types.Var]origin {
			b := map[*types.Var]origin{}
			for j, v := range vars {
				if v != nil {
					b[v] = origin{unknown: true}
					if i == j {
						b[v] = o
					}
				}
			}
			return b
		}
		for _, o := range w.elements(l.info, l.stmt.X, e) {
			if kv, ok := o.expr.(*ast.KeyValueExpr); ok {
				b := of(origin{info: o.info, expr: kv.Value, env: o.env}, 1)
				if _, list := typeIn(l.info, l.stmt.X).Underlying().(*types.Map); list && vars[0] != nil {
					b[vars[0]] = origin{info: o.info, expr: kv.Key, env: o.env}
				}
				all = append(all, b)
			} else {
				all = append(all, of(o, 1))
			}
		}
		return all
	}
	if e != nil && e.depth >= mostCalls || e.times(of) > 0 {
		return []map[*types.Var]origin{w.bind(of, origin{unknown: true})}
	}
	var itself []origin
	for _, c := range w.calls[of] {
		switch {
		case w.isIn(c, of):
			itself = append(itself, c)
		case e.any(func(f any) bool { return w.isIn(c, f) }): // two functions that call each other
			all = append(all, w.bind(of, origin{unknown: true}))
		default:
			all = append(all, w.bind(of, c))
		}
	}
	// A function that calls itself has any value where it changes one, and the same value where it does not.
	for _, b := range slices.Clone(all) {
		if len(itself) > 0 {
			b = maps.Clone(b)
			for _, c := range itself {
				for v, o := range w.bind(of, c) {
					if o.expr == nil || object(c.info, o.expr) != v {
						b[v] = origin{unknown: true}
					}
				}
			}
			all = append(all, b)
		}
	}
	if len(all) == 0 { // nobody here calls it
		f, named := of.(*types.Func)
		all = append(all, w.bind(of, origin{unknown: true, uncalled: named && !w.v.r.stored[w.v.r.name(f)]}))
	}
	return all
}

// isIn says that a call stands inside of a function.
func (w *whence) isIn(c origin, of any) bool {
	switch f := of.(type) {
	case *types.Func:
		return around(w.v.r.bodies[f].decl, c.expr.Pos())
	case *ast.FuncLit:
		return around(f, c.expr.Pos())
	}
	return false
}

// bind gives each parameter of a function what this call has for it.
func (w *whence) bind(of any, c origin) map[*types.Var]origin {
	b := map[*types.Var]origin{}
	var sig *types.Signature
	switch f := of.(type) {
	case *types.Func:
		sig = f.Signature()
	case *ast.FuncLit:
		sig, _ = typeIn(w.infos[of], f).(*types.Signature)
	}
	call, _ := c.expr.(*ast.CallExpr)
	for i := range sig.Params().Len() {
		o := origin{unknown: true, uncalled: c.uncalled}
		if c.passed != nil {
			if routerOf(sig.Params().At(i).Type()) != nil {
				o = origin{info: c.info, expr: call}
			}
		} else if call != nil {
			if last := sig.Params().Len() - 1; sig.Variadic() && i == last && !call.Ellipsis.IsValid() && len(call.Args) >= last {
				o = origin{info: c.info, list: call.Args[last:], isList: true, env: c.env}
			} else if i < len(call.Args) {
				o = origin{info: c.info, expr: call.Args[i], env: c.env}
			}
		}
		b[sig.Params().At(i)] = o
	}
	if sig.Recv() != nil {
		b[sig.Recv()] = origin{unknown: true}
		if call != nil {
			f := call.Fun
			if c.passed != nil {
				f = c.passed
			}
			if s, ok := ast.Unparen(f).(*ast.SelectorExpr); ok && c.info.Selections[s] != nil {
				b[sig.Recv()] = origin{info: c.info, expr: s.X, env: c.env}
			}
		}
	}
	return b
}

// origins goes back over variables, fields and the results of functions to what made a value. A call of a function whose code is not read is an origin, and so is
// one that `stop` wants to see.
func (w *whence) origins(info *types.Info, e ast.Expr, in *env, stop func(*types.Info, *ast.CallExpr) bool) []origin {
	var all []origin
	var from func(origin, int)
	follow := func(o origin, e *env, depth int) {
		if o.env == nil {
			o.env = e
		}
		from(o, depth+1)
	}
	from = func(o origin, depth int) {
		if o.unknown || o.isList || o.zero != nil || depth > 40 {
			o.unknown = o.unknown || depth > 40
			all = append(all, o)
			return
		}
		e := ast.Unparen(o.expr)
		o.expr = e
		if o.info.Types[e].IsNil() {
			return
		}
		if function(o.info, e) != nil {
			all = append(all, o)
			return
		}
		switch x := e.(type) {
		case *ast.UnaryExpr:
			from(origin{info: o.info, expr: x.X, env: o.env}, depth+1)
		case *ast.StarExpr:
			from(origin{info: o.info, expr: x.X, env: o.env}, depth+1)
		case *ast.TypeAssertExpr:
			from(origin{info: o.info, expr: x.X, env: o.env}, depth+1)
		case *ast.IndexExpr:
			for _, y := range w.elements(o.info, x.X, o.env) {
				if kv, ok := y.expr.(*ast.KeyValueExpr); ok {
					y.expr = kv.Value
				}
				follow(y, o.env, depth)
			}
		case *ast.Ident, *ast.SelectorExpr:
			v, _ := object(o.info, e).(*types.Var)
			if v == nil {
				all = append(all, origin{unknown: true})
				return
			}
			for _, p := range w.held(o.info, e, v, o.env, depth) {
				if p.expr == nil {
					all = append(all, p)
				} else if k := (reading{e, o.env}); !w.walking[k] {
					w.walking[k] = true
					follow(p, o.env, depth)
					delete(w.walking, k)
				}
			}
		case *ast.CallExpr:
			if tv := o.info.Types[x.Fun]; tv.IsType() && len(x.Args) == 1 {
				from(origin{info: o.info, expr: x.Args[0], env: o.env}, depth+1)
				return
			}
			if stop(o.info, x) {
				all = append(all, o)
				return
			}
			rs := w.results(o)
			if rs == nil {
				all = append(all, o)
			}
			for _, r := range rs {
				follow(r, r.env, depth)
			}
		default:
			all = append(all, o)
		}
	}
	from(origin{info: info, expr: e, env: in}, 0)
	return all
}

// held gives what a variable can have. For a field it looks at the struct before the dot, if there is more than one that has something there.
func (w *whence) held(info *types.Info, e ast.Expr, v *types.Var, env *env, depth int) []origin {
	var all []origin
	puts, given := w.before(w.puts[v.Origin()], e.Pos())
	if o, ok := env.get(v); ok && given {
		if o.env == nil {
			o.env = env
		}
		all = append(all, o)
	} else if of := w.params[v]; of != nil && given {
		w.missing = of
		return []origin{{unknown: true}}
	}
	if w.params[v] != nil || len(all) > 0 {
		for _, p := range puts {
			all = append(all, p.origin)
		}
		return all
	}
	if l := w.loops[v]; l != nil {
		w.missing = l
		return []origin{{unknown: true}}
	}
	if v.IsField() && isText(v.Type()) && !w.v.read[v.Pkg()] {
		return []origin{{unknown: true}} // `r.URL.Path = "/a"` says nothing about another URL
	}
	var structs map[*ast.CompositeLit]*originsEnv
	if s, ok := ast.Unparen(e).(*ast.SelectorExpr); ok && v.IsField() && len(puts) > 1 && depth < 40 {
		structs = w.structs(info, s.X, env)
	}
	for _, p := range puts {
		if p.in != nil && structs != nil {
			at := structs[p.in]
			if at == nil {
				continue
			}
			p.origin.env = at.env
		}
		all = append(all, p.origin)
	}
	inside := v.IsField() || !w.v.read[v.Pkg()]
	switch {
	case structs != nil && len(all) == 0 && !w.leaked[v.Origin()]: // the field is left out
		return []origin{{zero: v.Type(), at: v}}
	case len(all) == 0 && !inside:
		all = append(all, origin{zero: v.Type(), at: v})
	case len(all) == 0, structs == nil && v.IsField() && v.Exported(), w.leaked[v.Origin()] && routerOf(v.Type()) == nil:
		// Code that is not read can set it, such as the one that reads a configuration.
		all = append(all, origin{unknown: true, at: v})
	}
	return all
}

type originsEnv struct{ env *env }

// structs gives each literal of a struct that an expression can be, or nil if that is not known.
func (w *whence) structs(info *types.Info, e ast.Expr, env *env) map[*ast.CompositeLit]*originsEnv {
	all := map[*ast.CompositeLit]*originsEnv{}
	before := w.missing
	for _, o := range w.origins(info, e, env, never) {
		l, ok := o.expr.(*ast.CompositeLit)
		if o.zero != nil {
			continue
		} else if !ok {
			// A parameter without a value here is worth a look at each caller, but only as long as that ends. See `each`.
			return nil
		}
		all[l] = &originsEnv{o.env}
	}
	w.missing = before
	return all
}

func never(*types.Info, *ast.CallExpr) bool { return false }

// elements gives what is in a list or a map. An entry of a map is a pair with its key.
func (w *whence) elements(info *types.Info, e ast.Expr, env *env) []origin {
	var all []origin
	for _, o := range w.origins(info, e, env, func(info *types.Info, c *ast.CallExpr) bool { return info.Types[c.Fun].IsBuiltin() }) {
		switch x := o.expr.(type) {
		case *ast.CompositeLit:
			for _, y := range x.Elts {
				all = append(all, origin{info: o.info, expr: y, env: o.env})
			}
		case *ast.CallExpr:
			id, _ := ast.Unparen(x.Fun).(*ast.Ident)
			switch {
			case id != nil && o.info.Types[x.Fun].IsBuiltin() && id.Name == "append" && len(x.Args) > 0:
				all = append(all, w.elements(o.info, x.Args[0], o.env)...)
				for _, a := range x.Args[1:] {
					if x.Ellipsis.IsValid() {
						all = append(all, w.elements(o.info, a, o.env)...)
					} else {
						all = append(all, origin{info: o.info, expr: a, env: o.env})
					}
				}
			case id != nil && o.info.Types[x.Fun].IsBuiltin() && id.Name == "make":
			default:
				all = append(all, origin{unknown: true})
			}
		default:
			switch {
			case o.isList:
				for _, y := range o.list {
					all = append(all, origin{info: o.info, expr: y, env: o.env})
				}
			case o.zero == nil && !(o.info != nil && o.expr != nil && o.info.Types[o.expr].IsNil()):
				all = append(all, origin{unknown: true})
			}
		}
	}
	return all
}

// results gives what the function in a call returns, or nil if its code is not read.
func (w *whence) results(o origin) []origin {
	c := o.expr.(*ast.CallExpr)
	var fs []any
	if f := function(o.info, c.Fun); f == nil {
		for _, x := range w.origins(o.info, c.Fun, o.env, never) {
			if l, ok := x.expr.(*ast.FuncLit); ok {
				fs = append(fs, l)
			} else if g := function(x.info, x.expr); g != nil {
				fs = append(fs, g.Origin())
			}
		}
	} else if fs = []any{f.Origin()}; types.IsInterface(receiverType(f)) {
		fs = nil
		for _, g := range w.v.impls[f.Origin()] {
			fs = append(fs, g)
		}
	}
	var all []origin
	for _, f := range fs {
		if w.infos[f] == nil || o.env.times(f) > 3 || o.env != nil && o.env.depth > 2*mostCalls {
			return nil
		}
		o := o
		if o.env == nil {
			o.env = &none
		}
		k := entered{c, o.env, f}
		in := w.inside[k]
		if in == nil {
			in = o.env.with(f, w.bind(f, o))
			w.inside[k] = in
		}
		for _, r := range w.returns[f] {
			i := max(o.part-1, 0)
			switch {
			case len(r.Results) == 1 && i > 0:
				all = append(all, origin{info: w.infos[f], expr: r.Results[0], part: i + 1, env: in})
			case i < len(r.Results):
				all = append(all, origin{info: w.infos[f], expr: r.Results[i], env: in})
			default:
				all = append(all, origin{unknown: true})
			}
		}
	}
	return all
}

// known gives each text that an expression can be, with `unknown` for what is not known of it.
func (w *whence) known(info *types.Info, e ast.Expr, env *env) []string {
	if all := w.text(info, e, env); len(all) > 0 {
		return all
	}
	return []string{unknown}
}

// text is the same, and gives nothing for a text that is only made of itself.
func (w *whence) text(info *types.Info, e ast.Expr, env *env) []string {
	if e == nil || info == nil {
		return []string{unknown}
	}
	e = ast.Unparen(e)
	if t, ok := text(info, e); ok {
		return []string{t}
	}
	switch e := e.(type) {
	case *ast.BinaryExpr:
		if e.Op == token.ADD {
			return joined(w.text(info, e.X, env), w.text(info, e.Y, env))
		}
	case *ast.Ident, *ast.SelectorExpr:
		if v, ok := object(info, e).(*types.Var); ok {
			return w.textOf(info, e, v, env)
		}
	case *ast.IndexExpr:
		var all []string
		for _, o := range w.elements(info, e.X, env) {
			if kv, ok := o.expr.(*ast.KeyValueExpr); ok {
				o.expr = kv.Value
			}
			all = append(all, w.text(o.info, o.expr, o.env)...)
		}
		return distinct(all)
	case *ast.CallExpr:
		if info.Types[e.Fun].IsType() && len(e.Args) == 1 && isText(typeIn(info, e.Args[0])) {
			return w.text(info, e.Args[0], env)
		}
		if f := function(info, e.Fun); f != nil && f.Pkg() != nil {
			if all := w.textFrom(info, f, e, env); all != nil {
				return all
			}
		}
		rs := w.results(origin{info: info, expr: e, env: env})
		if rs == nil {
			return []string{unknown}
		}
		var all []string
		for _, r := range rs {
			all = append(all, w.text(r.info, r.expr, r.env)...)
		}
		return distinct(all)
	}
	return []string{unknown}
}

// part is text for one of the values that a call gives.
func (w *whence) part(o origin) []string {
	if o.part == 0 || o.expr == nil {
		return w.text(o.info, o.expr, o.env)
	}
	rs := w.results(o)
	if rs == nil {
		return []string{unknown}
	}
	var all []string
	for _, r := range rs {
		all = append(all, w.part(r)...)
	}
	return distinct(all)
}

// textOf gives the texts of a variable. One can be made of the same variable, as in `p = "/" + p`. Then it is made again from what is known so far, and it is not known if
// that never ends.
func (w *whence) textOf(info *types.Info, e ast.Expr, v *types.Var, env *env) []string {
	key := reading{e, env}
	if so := w.texts[key]; so != nil {
		w.again = true
		return sorted(so)
	}
	before, so := w.again, set{}
	defer func() { w.again = before; delete(w.texts, key) }()
	for range 4 {
		w.texts[key], w.again = so, false
		next := set{}
		for _, o := range w.held(info, e, v, env, 0) {
			if o.zero != nil {
				next[""] = true
				continue
			}
			if o.env == nil {
				o.env = env
			}
			for _, t := range w.part(o) {
				next[t] = true
			}
		}
		if !w.again || len(next) == len(so) {
			return distinct(sorted(next))
		}
		so = next
	}
	so[unknown] = true
	return distinct(sorted(so))
}

// textFrom knows a few functions of Go's library that make a path. It gives nil for any other function.
func (w *whence) textFrom(info *types.Info, f *types.Func, c *ast.CallExpr, env *env) []string {
	args := func() [][]string { // each choice of texts for the arguments
		all := [][]string{nil}
		for _, a := range c.Args {
			var next [][]string
			for _, t := range w.text(info, a, env) {
				for _, x := range all {
					next = append(next, append(slices.Clone(x), t))
				}
			}
			if all = next; len(all) > mostTexts {
				return [][]string{slices.Repeat([]string{unknown}, len(c.Args))}
			}
		}
		return all
	}
	made := func(from func(a []string) string) []string {
		var all []string
		for _, a := range args() {
			if slices.ContainsFunc(a, func(s string) bool { return strings.Contains(s, unknown) }) || c.Ellipsis.IsValid() {
				return []string{unknown}
			}
			all = append(all, from(a))
		}
		return distinct(all)
	}
	switch f.FullName() {
	case "path.Join":
		return made(func(a []string) string { return path.Join(a...) })
	case "path.Dir":
		return made(func(a []string) string { return path.Dir(a[0]) })
	case "path.Base":
		return made(func(a []string) string { return path.Base(a[0]) })
	case "path.Clean":
		return made(func(a []string) string { return path.Clean(a[0]) })
	case "strings.Trim":
		return made(func(a []string) string { return strings.Trim(a[0], a[1]) })
	case "strings.TrimPrefix":
		return made(func(a []string) string { return strings.TrimPrefix(a[0], a[1]) })
	case "strings.TrimSuffix":
		return made(func(a []string) string { return strings.TrimSuffix(a[0], a[1]) })
	case "strings.TrimRight":
		return made(func(a []string) string { return strings.TrimRight(a[0], a[1]) })
	case "strings.TrimLeft":
		return made(func(a []string) string { return strings.TrimLeft(a[0], a[1]) })
	case "fmt.Sprintf":
		if format, ok := text(info, first(c.Args)); ok && !c.Ellipsis.IsValid() {
			return w.sprintf(info, format, c.Args[1:], env)
		}
	}
	return nil
}

func (w *whence) sprintf(info *types.Info, format string, args []ast.Expr, env *env) []string {
	all := []string{""}
	for {
		before, after, found := strings.Cut(format, "%")
		all = joined(all, []string{before})
		if !found {
			return all
		}
		if after != "" && after[0] == '%' {
			all, format = joined(all, []string{"%"}), after[1:]
			continue
		}
		// A width, or an argument by its number, moves what comes after it.
		if after == "" || len(args) == 0 || !strings.ContainsRune("svdxq", rune(after[0])) {
			return joined(all, []string{unknown})
		}
		one := []string{unknown}
		if v := info.Types[args[0]].Value; v != nil && v.Kind() == constant.Int && (after[0] == 'd' || after[0] == 'v') {
			one = []string{v.ExactString()}
		} else if (after[0] == 's' || after[0] == 'v') && isText(typeIn(info, args[0])) {
			one = w.text(info, args[0], env)
		}
		all, args, format = joined(all, one), args[1:], after[1:]
	}
}

func joined(a, b []string) []string {
	if len(a)*len(b) > mostTexts {
		return []string{unknown}
	}
	var all []string
	for _, x := range a {
		for _, y := range b {
			all = append(all, x+y)
		}
	}
	return distinct(all)
}

// distinct gives each text once. Two unknown parts next to each other are one.
func distinct(all []string) []string {
	once := set{}
	for _, t := range all {
		for strings.Contains(t, unknown+unknown) {
			t = strings.ReplaceAll(t, unknown+unknown, unknown)
		}
		once[t] = true
	}
	if len(once) > mostTexts {
		return []string{unknown}
	}
	return sorted(once)
}

func sorted(s set) []string {
	all := []string{}
	for t := range s {
		all = append(all, t)
	}
	slices.Sort(all)
	return all
}
