package main

import (
	"go/ast"
	"go/types"

	"golang.org/x/tools/go/packages"
)

// The place of the method name in the calls that send. Generated clients use the first two.
var methodArg = map[string]int{"Invoke": 1, "NewStream": 2, "NewClientStream": 3}

const grpc = "google.golang.org/grpc"

// sender gives the place of the method name in a call of f, if f sends: a function of gRPC, or one of any other code that
// has its name and its shape. That can be a type around a connection, or an interface that a connection fits.
func sender(f *types.Func) (int, bool) {
	i, ok := methodArg[f.Name()]
	if !ok || f.Pkg() != nil && f.Pkg().Path() == grpc {
		return i, ok
	}
	ps := f.Signature().Params()
	if !f.Signature().Variadic() || i >= ps.Len()-1 || !isText(ps.At(i).Type()) {
		return 0, false
	}
	return i, isType(ps.At(ps.Len()-1).Type().Underlying().(*types.Slice).Elem(), grpc, "CallOption")
}

// handsOn says that a function that sends gives its own parameter with the name to another one. Then each call of it has
// the name already.
func handsOn(info *types.Info, owner types.Object, name ast.Expr) bool {
	f, ok := owner.(*types.Func)
	if !ok {
		return false
	}
	i, ok := sender(f)
	id, isName := ast.Unparen(name).(*ast.Ident)
	return ok && isName && i < f.Signature().Params().Len() && info.Uses[id] == f.Signature().Params().At(i)
}

// What a server offers, and what is registered for it.

// service is one grpc.ServiceDesc: each operation, with the method of the server interface that it calls.
type service struct {
	handler *types.Interface
	ops     map[string]*types.Func
	streams map[string]bool // whether an operation is a stream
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
	s := &service{ops: map[string]*types.Func{}, streams: map[string]bool{}}
	fs := fields(l)
	name, ok := text(p.TypesInfo, fs["ServiceName"])
	if !ok {
		r.hole("serves", "", "", r.at(l.Pos())+" describes a service whose name is computed")
		return s
	}
	ofService := func() string { return r.operations("operations of "+name+" in "+r.unit, []string{name}, nil) }
	if pt, ok := p.TypesInfo.TypeOf(fs["HandlerType"]).(*types.Pointer); ok {
		s.handler, _ = pt.Elem().Underlying().(*types.Interface)
	}
	for list, key := range map[string]string{"Methods": "MethodName", "Streams": "StreamName"} {
		if fs[list] == nil || p.TypesInfo.Types[fs[list]].IsNil() {
			continue
		}
		ml, ok := ast.Unparen(fs[list]).(*ast.CompositeLit)
		if !ok {
			r.emit(line{Rel: "serves", Among: ofService(), Hole: r.at(fs[list].Pos()) + " describes operations in a way that is not read"})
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
			h := function(p.TypesInfo, mf["Handler"])
			r.intercepted(h)
			s.ops[op] = r.called(h, s.handler)
			s.streams[op] = list == "Streams"
			if s.ops[op] == nil {
				r.hole("serves", "", op, r.at(e.Pos())+" does not show which method serves "+op)
			}
		}
	}
	return s
}

// throughInterceptor says why the names of `intercepted` are told apart.
const throughInterceptor = "an interceptor of gRPC, which can get the handler of each service, also of another server"

// intercepted notes what leads from an interceptor to a generated handler. gRPC gives the interceptor of a server the handlers
// of that server. It is not read, so here an interceptor can get each one. Whoever registers the service has another way to
// them, which names the handler itself: for one call that is the function around the one that the interceptor gets, and for a
// stream it is the function in the description.
func (r *reader) intercepted(h *types.Func) {
	r.general[throughInterceptor][grpc+".StreamDesc.Handler"] = true
	if b, ok := r.bodies[h]; ok {
		ast.Inspect(b.decl, func(x ast.Node) bool {
			if l, ok := x.(*ast.FuncLit); ok {
				r.general[throughInterceptor][r.lits[l].name] = true
			}
			return true
		})
	}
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
