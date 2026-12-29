package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

// What a server offers, and what is registered for it.

// service is one grpc.ServiceDesc: each operation, with the method of the server interface that it calls.
type service struct {
	handler *types.Interface
	ops     map[string]*types.Func
}

func fields(l *ast.CompositeLit) map[string]ast.Expr {
	m := map[string]ast.Expr{}
	for _, e := range l.Elts {
		if kv, ok := e.(*ast.KeyValueExpr); ok {
			if k, ok := kv.Key.(*ast.Ident); ok {
				m[k.Name] = kv.Value
			}
		}
	}
	return m
}

func (r *reader) services() map[types.Object]*service {
	all := map[types.Object]*service{}
	for _, p := range r.pkgs {
		for _, f := range p.Syntax {
			ast.Inspect(f, func(x ast.Node) bool {
				vs, ok := x.(*ast.ValueSpec)
				if !ok || len(vs.Names) != 1 || len(vs.Values) != 1 {
					return true
				}
				l, ok := ast.Unparen(vs.Values[0]).(*ast.CompositeLit)
				if !ok || !isDesc(p.TypesInfo.TypeOf(l)) {
					return true
				}
				all[p.TypesInfo.Defs[vs.Names[0]]] = r.service(p, l)
				return false
			})
		}
	}
	return all
}

func isDesc(t types.Type) bool {
	n := named(t)
	return n != nil && n.Obj().Name() == "ServiceDesc" && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == grpc
}

func (r *reader) service(p *packages.Package, l *ast.CompositeLit) *service {
	s := &service{ops: map[string]*types.Func{}}
	fs := fields(l)
	name, ok := text(p.TypesInfo, fs["ServiceName"])
	if !ok {
		r.hole("serves", "", "", r.at(l.Pos())+" describes a service whose name is computed")
		return s
	}
	ofService := func() string { return r.group("operations of "+name+" in "+r.unit, []string{name}, nil) }
	if pt, ok := p.TypesInfo.TypeOf(fs["HandlerType"]).(*types.Pointer); ok {
		s.handler, _ = pt.Elem().Underlying().(*types.Interface)
	}
	for list, key := range map[string]string{"Methods": "MethodName", "Streams": "StreamName"} {
		ml, ok := fs[list].(*ast.CompositeLit)
		if !ok {
			continue
		}
		for _, e := range ml.Elts {
			el, ok := e.(*ast.CompositeLit)
			if !ok {
				r.emit(line{Rel: "serves", Among: ofService(), Hole: r.at(e.Pos()) + " describes an operation in a way that is not read"})
				continue
			}
			mf := fields(el)
			m, ok := text(p.TypesInfo, mf[key])
			if !ok {
				r.emit(line{Rel: "serves", Among: ofService(), Hole: r.at(e.Pos()) + " describes an operation whose name is computed"})
				continue
			}
			op := name + "/" + m
			s.ops[op] = r.called(function(p.TypesInfo, mf["Handler"]), s.handler)
			if s.ops[op] == nil {
				r.hole("serves", "", op, r.at(e.Pos())+" does not show which method serves "+op)
			}
		}
	}
	return s
}

// called finds the method of the server interface that a generated handler calls.
func (r *reader) called(h *types.Func, it *types.Interface) (found *types.Func) {
	b, ok := r.bodies[h]
	if !ok || it == nil {
		return nil
	}
	ast.Inspect(b.decl, func(x ast.Node) bool {
		if s, ok := x.(*ast.SelectorExpr); ok && found == nil {
			if f, ok := b.pkg.TypesInfo.Uses[s.Sel].(*types.Func); ok {
				for i := range it.NumMethods() {
					if it.Method(i) == f {
						found = f
					}
				}
			}
		}
		return found == nil
	})
	return found
}

// registrations finds what is registered for each service, through functions that pass their parameter on.
func (r *reader) registrations(all map[types.Object]*service) {
	type param struct {
		f *types.Func
		i int
	}
	passes := map[param]map[*service]bool{}
	type reg struct {
		s  *service
		at token.Pos
		t  types.Type
	}
	seen := map[reg]bool{}
	// note records that `arg`, written in a body of `in`, is registered for s. It is true if that is news.
	note := func(p *packages.Package, in types.Object, s *service, arg ast.Expr) bool {
		if id, ok := ast.Unparen(arg).(*ast.Ident); ok {
			if f, ok := in.(*types.Func); ok {
				for i := range f.Signature().Params().Len() {
					if p.TypesInfo.Uses[id] == f.Signature().Params().At(i) {
						k := param{f, i}
						if passes[k][s] {
							return false
						}
						if passes[k] == nil {
							passes[k] = map[*service]bool{}
						}
						passes[k][s] = true
						return true
					}
				}
			}
		}
		g := reg{s, arg.Pos(), p.TypesInfo.TypeOf(arg)}
		if seen[g] {
			return false
		}
		seen[g] = true
		r.register(s, g.t, r.at(arg.Pos()))
		return true
	}
	defer func() {
		for k, ss := range passes {
			if r.passes[k.f.Name()] == nil {
				r.passes[k.f.Name()] = map[*service]bool{}
			}
			maps.Copy(r.passes[k.f.Name()], ss)
		}
	}()
	held := r.held()
	r.connectSends(held)
	for _, c := range r.connectServes(held) {
		note(c.pkg, c.owner, c.service, c.server)
	}
	for news := true; news; {
		news = false
		r.each(func(p *packages.Package, node ast.Node, owner types.Object) {
			ast.Inspect(node, func(x ast.Node) bool {
				c, ok := x.(*ast.CallExpr)
				if !ok {
					return true
				}
				f := function(p.TypesInfo, c.Fun)
				if f == nil {
					return true
				}
				if f.Name() == "RegisterService" && len(c.Args) == 2 && isDesc(p.TypesInfo.TypeOf(c.Args[0])) {
					s := all[object(p.TypesInfo, c.Args[0])]
					if s == nil {
						if o, ok := owner.(*types.Func); !ok || o.Name() != "RegisterService" { // a wrapper passes it on
							r.hole("serves", "", "", r.at(c.Pos())+" registers a service that is not read")
						}
						return true
					}
					news = note(p, owner, s, c.Args[1]) || news
				}
				for i, a := range c.Args {
					for s := range passes[param{f.Origin(), i}] {
						news = note(p, owner, s, a) || news
					}
				}
				return true
			})
		})
	}
	// A registering function that is stored or passed can be called where nothing shows the value.
	r.each(func(p *packages.Package, node ast.Node, owner types.Object) {
		calls := map[ast.Expr]bool{}
		ast.Inspect(node, func(x ast.Node) bool {
			switch x := x.(type) {
			case *ast.CallExpr:
				calls[ast.Unparen(x.Fun)] = true
			case *ast.SelectorExpr:
				if calls[x] {
					calls[x.Sel] = true
				}
			case *ast.Ident:
				f, ok := p.TypesInfo.Uses[x].(*types.Func)
				if !ok || calls[x] {
					return true
				}
				for i := range f.Signature().Params().Len() {
					for s := range passes[param{f.Origin(), i}] {
						for op, m := range s.ops {
							r.holeFromMethod(op, m, r.at(x.Pos())+" passes "+f.Name()+" on, so what it registers is not read")
						}
					}
				}
			}
			return true
		})
	})
}

func object(info *types.Info, e ast.Expr) types.Object {
	switch e := ast.Unparen(e).(type) {
	case *ast.UnaryExpr:
		return object(info, e.X)
	case *ast.Ident:
		return info.Uses[e]
	case *ast.SelectorExpr:
		return info.Uses[e.Sel]
	}
	return nil
}

func (r *reader) register(s *service, t types.Type, at string) {
	for op, m := range s.ops {
		if m == nil {
			continue
		}
		link := func(f *types.Func) {
			r.emit(line{Rel: "serves", From: r.name(f), To: op, At: r.at(f.Pos())})
		}
		if t == nil || types.IsInterface(t) {
			// Then it can be anything that fits. The method of the interface leads there.
			r.dynamic[m] = true
			link(m)
			continue
		}
		if sel := types.NewMethodSet(t).Lookup(m.Pkg(), m.Name()); sel != nil {
			if f, ok := sel.Obj().(*types.Func); ok {
				if types.IsInterface(f.Signature().Recv().Type()) {
					r.dynamic[f.Origin()] = true
				}
				link(f)
				continue
			}
		}
		r.holeFromMethod(op, m, at+" registers a value whose method for "+op+" is not found")
	}
}

// named is the group of the methods with the name of m.
func (r *reader) named(m *types.Func) string {
	return r.group("methods named "+m.Name()+" in "+r.unit, nil, set{m.Name(): true})
}

// holeFromMethod says that it is not known which method serves op. It has the name of m, the method of the interface.
func (r *reader) holeFromMethod(op string, m *types.Func, why string) {
	from := ""
	if m != nil {
		from = r.named(m)
	}
	r.emit(line{Rel: "serves", FromAmong: from, To: op, Hole: why})
}

// Connect speaks gRPC too, and it has no description of a service.
//
// In version 1, `connect.NewClient` makes a client for one operation, and generated code keeps it in a field. A server is
// one `connect.New…Handler` for each operation, in a function that gets the server. Version 2 names the operation in a
// `connect.Spec`. A client gives it to each call. A server is one `connect.Method` for each operation, whose handler is a
// method of a generated type around the server.

const (
	connect  = "connectrpc.com/connect"
	connect2 = "connectrpc.com/connect/v2"
)

// The functions of Connect that serve and that send. A broken package that has one of these words can have a link of it.
var (
	connectHandlers = []string{"NewUnaryHandler", "NewUnaryHandlerSimple", "NewClientStreamHandler", "NewClientStreamHandlerSimple",
		"NewServerStreamHandler", "NewServerStreamHandlerSimple", "NewBidiStreamHandler"}
	connectCalls = []string{"CallUnary", "CallClientStream", "CallClientStreamSimple", "CallServerStream", "CallBidiStream", "CallBidiStreamSimple"}
)

// usesConnect says whether a package can send or serve with Connect. Libraries for health and reflection do that too, so
// also those outside of the repository are read.
func usesConnect(p *packages.Package) bool {
	return p.Imports[connect] != nil || p.Imports[connect2] != nil
}

func isFunc(o types.Object, pkg string, names ...string) bool {
	f, ok := o.(*types.Func)
	return ok && f != nil && f.Pkg() != nil && f.Pkg().Path() == pkg && slices.Contains(names, f.Name())
}

// isType says whether t, or what it points to, is this type of a package.
func isType(t types.Type, pkg, name string) bool {
	if t == nil {
		return false
	}
	n := named(t)
	return n != nil && n.Obj().Name() == name && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == pkg
}

// callee gives the name of the function in a call.
func callee(e ast.Expr) *ast.Ident {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		return e
	case *ast.SelectorExpr:
		return e.Sel
	case *ast.IndexExpr:
		return callee(e.X)
	case *ast.IndexListExpr:
		return callee(e.X)
	}
	return nil
}

// fieldIn gives the value of a field in a literal of a struct, or nil.
func fieldIn(info *types.Info, l *ast.CompositeLit, name string) ast.Expr {
	if v, ok := fields(l)[name]; ok {
		return v
	}
	if st := structOf(info.TypeOf(l)); st != nil {
		for i, e := range l.Elts {
			if _, ok := e.(*ast.KeyValueExpr); !ok && i < st.NumFields() && st.Field(i).Name() == name {
				return e
			}
		}
	}
	return nil
}

func structOf(t types.Type) *types.Struct {
	if t == nil {
		return nil
	}
	if p, ok := t.Underlying().(*types.Pointer); ok { // `[]*T{{…}}`
		t = p.Elem()
	}
	st, _ := t.Underlying().(*types.Struct)
	return st
}

// operation is one that code names, or only the last part of its name, or nothing.
type operation struct{ name, last string }

// end is the end of a hole at an operation.
func (r *reader) end(o operation) string {
	if o.last == "" {
		return ""
	}
	return r.group("operations named "+o.last+" in "+r.unit, nil, set{o.last: true})
}

// held knows each value that a variable can have, if the variable can name an operation: a client of version 1, a
// `connect.Spec`, a function that gives one, or a parameter with a part of a path.
type held struct {
	values map[*types.Var][]value
	// The function of each parameter, and the functions that are used without a call. Those get values that nobody sees.
	params map[*types.Var]*types.Func
	stored map[*types.Func]bool
	hidden func(*types.Var) bool // code that is not read can give it a value
}

// value is nil if it is not known.
type value struct {
	info *types.Info
	expr ast.Expr
}

func isText(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsString != 0
}

func (h *held) give(info *types.Info, to types.Object, e ast.Expr) {
	v, ok := to.(*types.Var)
	if !ok || v == nil || e != nil && info.Types[e].IsNil() {
		return
	}
	t := v.Type()
	if f, ok := t.Underlying().(*types.Signature); ok && f.Params().Len() == 0 && f.Results().Len() == 1 {
		t = f.Results().At(0).Type()
	}
	if isType(t, connect, "Client") || isType(t, connect2, "Spec") || isText(t) && h.params[v] != nil {
		h.values[v.Origin()] = append(h.values[v.Origin()], value{info, e})
	}
}

func (r *reader) held() *held {
	h := &held{map[*types.Var][]value{}, map[*types.Var]*types.Func{}, map[*types.Func]bool{}, r.hiddenValues()}
	r.each(func(_ *packages.Package, _ ast.Node, owner types.Object) {
		if f, ok := owner.(*types.Func); ok {
			for v := range f.Signature().Params().Variables() {
				h.params[v] = f
			}
		}
	})
	r.each(func(p *packages.Package, node ast.Node, owner types.Object) {
		info := p.TypesInfo
		called := map[*ast.Ident]bool{}
		variable := func(e ast.Expr) types.Object {
			if id, ok := e.(*ast.Ident); ok && info.Defs[id] != nil {
				return info.Defs[id]
			}
			if star, ok := ast.Unparen(e).(*ast.StarExpr); ok {
				e = star.X
			}
			// A change of `x.Procedure` is one of x.
			if s, ok := ast.Unparen(e).(*ast.SelectorExpr); ok && isType(info.TypeOf(s.X), connect2, "Spec") {
				h.give(info, object(info, s.X), nil)
			}
			return object(info, e)
		}
		if e, ok := node.(ast.Expr); ok {
			h.give(info, owner, e)
		}
		ast.Inspect(node, func(x ast.Node) bool {
			switch x := x.(type) {
			case *ast.AssignStmt:
				for i, e := range x.Lhs {
					if len(x.Lhs) == len(x.Rhs) && (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) {
						h.give(info, variable(e), x.Rhs[i])
					} else {
						h.give(info, variable(e), nil)
					}
				}
			case *ast.ValueSpec:
				for i, n := range x.Names {
					if len(x.Values) == len(x.Names) {
						h.give(info, info.Defs[n], x.Values[i])
					} else if len(x.Values) > 0 {
						h.give(info, info.Defs[n], nil)
					}
				}
			case *ast.RangeStmt:
				for _, e := range []ast.Expr{x.Key, x.Value} {
					if e != nil {
						h.give(info, variable(e), nil)
					}
				}
			case *ast.UnaryExpr:
				if x.Op == token.AND { // then it can be changed from anywhere
					h.give(info, object(info, x.X), nil)
				}
			case *ast.CompositeLit:
				st := structOf(info.TypeOf(x))
				for i, e := range x.Elts {
					if kv, ok := e.(*ast.KeyValueExpr); ok {
						if k, ok := kv.Key.(*ast.Ident); ok {
							h.give(info, info.Uses[k], kv.Value)
						}
					} else if st != nil && i < st.NumFields() {
						h.give(info, st.Field(i), e)
					}
				}
			case *ast.CallExpr:
				if f := function(info, x.Fun); f != nil {
					called[callee(x.Fun)] = true
					ps := f.Origin().Signature().Params()
					for i := range ps.Len() {
						if len(x.Args) == ps.Len() && !f.Signature().Variadic() || i < ps.Len()-1 && len(x.Args) >= ps.Len()-1 && len(x.Args) != 1 {
							h.give(info, ps.At(i), x.Args[i])
						} else {
							h.give(info, ps.At(i), nil)
						}
					}
				}
			case *ast.Ident:
				if f, ok := info.Uses[x].(*types.Func); ok && !called[x] {
					h.stored[f.Origin()] = true
				}
			}
			return true
		})
	})
	return h
}

// hiddenValues says which variables a package that is not read whole can change.
func (r *reader) hiddenValues() func(*types.Var) bool {
	below := map[*types.Package]bool{}
	for p := range r.broken {
		all, _ := r.reach(p)
		for _, q := range all {
			below[q.Types] = true
		}
	}
	own := map[*types.Package]bool{}
	for p := range r.broken {
		own[p.Types] = true
	}
	return func(v *types.Var) bool { return own[v.Pkg()] || v.Exported() && below[v.Pkg()] }
}

// all gives the values of a variable, with one that is not known if there can be more.
func (h *held) all(v *types.Var) []value {
	v = v.Origin()
	vs := h.values[v]
	switch f := h.params[v]; {
	case f != nil && (f.Exported() || f.Signature().Recv() != nil || h.stored[f]), h.hidden(v), len(vs) == 0,
		f == nil && !v.IsField() && v.Kind() != types.LocalVar && v.Kind() != types.PackageVar:
		return append(slices.Clone(vs), value{})
	}
	return vs
}

// part is the text at the end of a value, and whether it is all of it.
type part struct {
	text  string
	whole bool
}

func (h *held) parts(info *types.Info, e ast.Expr, seen map[*types.Var]bool) []part {
	if e == nil {
		return []part{{}}
	}
	if t, ok := text(info, e); ok {
		return []part{{t, true}}
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.BinaryExpr:
		if x.Op != token.ADD {
			break
		}
		var all []part
		for _, b := range h.parts(info, x.Y, seen) {
			if !b.whole {
				all = append(all, b)
				continue
			}
			for _, a := range h.parts(info, x.X, seen) {
				all = append(all, part{a.text + b.text, a.whole})
			}
		}
		return all
	case *ast.Ident:
		if v, ok := info.Uses[x].(*types.Var); ok && h.params[v] != nil && !seen[v] {
			seen[v] = true
			defer delete(seen, v)
			var all []part
			for _, one := range h.all(v) {
				all = append(all, h.parts(one.info, one.expr, seen)...)
			}
			return all
		}
	}
	return []part{{}}
}

// paths gives the operations at the end of a URL or a path. What comes before them can be unknown.
func (h *held) paths(info *types.Info, e ast.Expr) []operation {
	var all []operation
	for _, p := range h.parts(info, e, map[*types.Var]bool{}) {
		s := strings.Split(p.text, "/")
		n := len(s)
		switch {
		case n < 2 || s[n-1] == "" || strings.ContainsAny(p.text, "?#"):
			all = append(all, operation{})
		case s[n-2] != "" && (n > 2 || p.whole):
			all = append(all, operation{name: s[n-2] + "/" + s[n-1]})
		default:
			all = append(all, operation{last: last(s[n-1])})
		}
	}
	return all
}

// operations gives those that a client or a `connect.Spec` can be for.
func (h *held) operations(info *types.Info, e ast.Expr, seen map[*types.Var]bool) []operation {
	of := func(o types.Object) []operation {
		v, ok := o.(*types.Var)
		if !ok {
			return []operation{{}}
		}
		if v = v.Origin(); seen[v] {
			return nil // it is one of the values that are looked at already
		}
		seen[v] = true
		var all []operation
		for _, one := range h.all(v) {
			all = append(all, h.operations(one.info, one.expr, seen)...)
		}
		return all
	}
	if e == nil {
		return []operation{{}}
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.CallExpr:
		f := function(info, x.Fun)
		switch {
		case isFunc(f, connect, "NewClient") && len(x.Args) >= 2:
			return h.paths(info, x.Args[1])
		case isFunc(f, "sync", "OnceValue") && len(x.Args) == 1:
			return h.operations(info, x.Args[0], seen)
		case f == nil && len(x.Args) == 0:
			return of(object(info, x.Fun))
		}
	case *ast.FuncLit:
		if len(x.Body.List) == 1 {
			if back, ok := x.Body.List[0].(*ast.ReturnStmt); ok && len(back.Results) == 1 {
				return h.operations(info, back.Results[0], seen)
			}
		}
	case *ast.CompositeLit:
		if isType(info.TypeOf(x), connect2, "Spec") {
			return h.paths(info, fieldIn(info, x, "Procedure"))
		}
	case *ast.Ident, *ast.SelectorExpr:
		return of(object(info, x.(ast.Expr)))
	}
	return []operation{{}}
}

// connectSends links each call of a client of Connect to the operations that it can be for.
func (r *reader) connectSends(h *held) {
	r.each(func(p *packages.Package, node ast.Node, owner types.Object) {
		info, from := p.TypesInfo, r.name(owner)
		var around []ast.Node
		calls := map[ast.Expr]bool{} // what is called where it stands
		sends := func(e ast.Expr, at token.Pos, ops []operation) {
			for _, o := range ops {
				l := line{Rel: "sends", From: from, To: o.name, At: r.at(at)}
				if o.name == "" {
					l = line{Rel: "sends", From: from, Among: r.end(o), Hole: r.at(at) + " sends with a client of Connect, and it is not known for which operation"}
				}
				r.emit(l)
				for _, x := range around {
					if _, ok := x.(*ast.FuncLit); ok {
						r.sent[x] = append(r.sent[x], l)
					}
				}
				if !calls[e] {
					r.sent[e] = append(r.sent[e], l)
				}
			}
		}
		called := map[*ast.Ident]bool{}
		ast.Inspect(node, func(x ast.Node) bool {
			if x == nil {
				around = around[:len(around)-1]
				return true
			}
			around = append(around, x)
			if c, ok := x.(*ast.CallExpr); ok {
				calls[ast.Unparen(c.Fun)] = true
			}
			switch x := x.(type) {
			case *ast.CallExpr:
				if isFunc(function(info, x.Fun), connect2, connectCalls...) && len(x.Args) >= 2 {
					called[callee(x.Fun)] = true
					sends(ast.Unparen(x.Fun), callee(x.Fun).Pos(), h.operations(info, x.Args[1], map[*types.Var]bool{}))
				}
			case *ast.SelectorExpr:
				f, _ := info.Uses[x.Sel].(*types.Func)
				switch {
				case called[x.Sel] || f == nil || !slices.Contains(connectCalls, f.Name()):
				case isFunc(f, connect, connectCalls...):
					sends(x, x.Sel.Pos(), h.operations(info, x.X, map[*types.Var]bool{}))
				case isFunc(f, connect2, connectCalls...), f.Signature().Recv() != nil && types.IsInterface(f.Signature().Recv().Type()):
					// It is stored, or the client is behind an interface of the project.
					sends(x, x.Sel.Pos(), []operation{{}})
				}
			}
			return true
		})
	})
}

// registered is an operation that a method serves, with the value that has the method.
type registered struct {
	pkg     *packages.Package
	owner   types.Object
	service *service
	server  ast.Expr
}

// connectServes finds what serves with Connect. It adds each operation that a method serves to the services that are
// read, and gives it back with the value that has the method. An operation that a function serves is a link already.
func (r *reader) connectServes(h *held) []registered {
	generated := map[*token.File]bool{}
	for _, p := range r.pkgs {
		for _, f := range p.Syntax {
			generated[r.fset.File(f.FileStart)] = ast.IsGenerated(f)
		}
	}
	var all []registered
	r.each(func(p *packages.Package, node ast.Node, owner types.Object) {
		info := p.TypesInfo
		// by is what serves the operations, or nil if that is not known.
		serves := func(at token.Pos, ops []operation, by ast.Expr) {
			var m *types.Func
			var server ast.Expr
			from := ""
			if by != nil {
				by = ast.Unparen(by)
				f := function(info, by)
				s, ok := by.(*ast.SelectorExpr)
				if f != nil && generated[r.fset.File(at)] {
					m, server = r.adapted(info, node, owner, f)
				}
				if m == nil && ok && info.Selections[s] != nil && info.Selections[s].Kind() == types.MethodVal {
					m, server = f, s.X
				}
				if f != nil {
					from = r.name(f)
				} else if _, ok := by.(*ast.FuncLit); ok {
					from = r.name(owner) // what its body names belongs to the function around it
				}
			}
			for _, o := range ops {
				switch {
				case m != nil && o.name != "":
					one := &service{ops: map[string]*types.Func{o.name: m}}
					r.descs[types.NewVar(at, p.Types, o.name, nil)] = one
					all = append(all, registered{p, owner, one, server})
				case m != nil:
					r.emit(line{Rel: "serves", FromAmong: r.named(m), Among: r.end(o), Hole: r.at(at) + " serves an operation whose name is computed"})
				case o.name == "":
					r.emit(line{Rel: "serves", From: from, Among: r.end(o), Hole: r.at(at) + " serves an operation whose name is computed"})
				case from == "":
					r.hole("serves", "", o.name, r.at(at)+" does not show which function serves "+o.name)
				default:
					r.emit(line{Rel: "serves", From: from, To: o.name, At: r.at(by.Pos())})
				}
			}
		}
		called := map[*ast.Ident]bool{}
		ast.Inspect(node, func(x ast.Node) bool {
			switch x := x.(type) {
			case *ast.CallExpr:
				if isFunc(function(info, x.Fun), connect, connectHandlers...) {
					called[callee(x.Fun)] = true
					if len(x.Args) < 2 { // both come from one call
						serves(x.Pos(), []operation{{}}, nil)
					} else {
						serves(x.Pos(), h.paths(info, x.Args[0]), x.Args[1])
					}
				}
			case *ast.Ident:
				if isFunc(info.Uses[x], connect, connectHandlers...) && !called[x] {
					r.hole("serves", "", "", r.at(x.Pos())+" passes "+x.Name+" on, so what it serves is not read")
				}
				if isFunc(info.Uses[x], connect2, "SetUnknownHandler") {
					r.hole("serves", "", "", r.at(x.Pos())+" serves each operation that nothing else serves")
				}
			case *ast.AssignStmt:
				for _, e := range x.Lhs {
					if s, ok := ast.Unparen(e).(*ast.SelectorExpr); ok && isType(info.TypeOf(s.X), connect2, "Method") {
						r.hole("serves", "", "", r.at(x.Pos())+" changes what serves an operation")
					}
				}
			case *ast.CompositeLit:
				if isType(info.TypeOf(x), connect2, "Method") {
					serves(x.Pos(), h.operations(info, fieldIn(info, x, "Spec"), map[*types.Var]bool{}), fieldIn(info, x, "Handler"))
				}
			}
			return true
		})
	})
	return all
}

// adapted looks through the generated type between Connect and a server: f calls one method of an interface, and the
// function `owner` gets a value of that interface. It gives the method and the use of that parameter.
func (r *reader) adapted(info *types.Info, node ast.Node, owner types.Object, f *types.Func) (*types.Func, ast.Expr) {
	o, ok := owner.(*types.Func)
	if !ok || f.Signature().Recv() == nil || types.IsInterface(f.Signature().Recv().Type()) {
		return nil, nil
	}
	var server *types.Var
	var m *types.Func
	for v := range o.Signature().Params().Variables() {
		if it, ok := v.Type().Underlying().(*types.Interface); ok {
			if c := r.called(f, it); c != nil {
				if m != nil {
					return nil, nil // it is not clear which one
				}
				server, m = v, c
			}
		}
	}
	var use ast.Expr
	ast.Inspect(node, func(x ast.Node) bool {
		if id, ok := x.(*ast.Ident); ok && server != nil && info.Uses[id] == server {
			use = id
		}
		return use == nil
	})
	if use == nil {
		return nil, nil
	}
	return m, use
}
