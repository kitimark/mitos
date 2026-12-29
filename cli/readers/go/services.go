package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"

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

// holeFromMethod says that it is not known which method serves op. It has the name of m, the method of the interface.
func (r *reader) holeFromMethod(op string, m *types.Func, why string) {
	from := ""
	if m != nil {
		from = r.group("methods named "+m.Name()+" in "+r.unit, nil, set{m.Name(): true})
	}
	r.emit(line{Rel: "serves", FromAmong: from, To: op, Hole: why})
}
