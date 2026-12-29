package main

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

// What the code of a function names, sends and can call through an interface.

// name gives a function or a variable of a package a name that every module of the repository agrees on.
func (r *reader) name(o types.Object) string {
	pkg := ""
	if o.Pkg() != nil {
		pkg = o.Pkg().Path()
		if d, ok := r.dirs[o.Pkg()]; ok {
			pkg = d
		}
		pkg += "."
	}
	f, ok := o.(*types.Func)
	if !ok {
		return pkg + o.Name()
	}
	f = f.Origin()
	recv := f.Signature().Recv()
	if recv == nil {
		return pkg + f.Name()
	}
	if n := named(recv.Type()); n != nil {
		return r.owner(n.Obj()) + "." + f.Name()
	}
	return pkg + "interface@" + r.at(f.Pos()) + "." + f.Name()
}

// owner gives the name of a type.
func (r *reader) owner(t *types.TypeName) string {
	n := r.name(t)
	if t.Parent() != nil && t.Pkg() != nil && t.Parent() != t.Pkg().Scope() {
		n += "@" + r.at(t.Pos()) // two functions can declare types with one name
	}
	return n
}

func named(t types.Type) *types.Named {
	if p, ok := types.Unalias(t).(*types.Pointer); ok {
		t = p.Elem()
	}
	n, _ := types.Unalias(t).(*types.Named)
	return n
}

// function gives the function that a call names, if it names one.
func function(info *types.Info, e ast.Expr) *types.Func {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		f, _ := info.Uses[e].(*types.Func)
		return f
	case *ast.SelectorExpr:
		f, _ := info.Uses[e.Sel].(*types.Func)
		return f
	case *ast.IndexExpr:
		return function(info, e.X)
	case *ast.IndexListExpr:
		return function(info, e.X)
	}
	return nil
}

func text(info *types.Info, e ast.Expr) (string, bool) {
	if v := info.Types[e].Value; v != nil && v.Kind() == constant.String {
		return constant.StringVal(v), true
	}
	return "", false
}

func (r *reader) wanted(name string) bool {
	return slices.ContainsFunc(r.wants, func(w string) bool {
		return name == w || strings.HasSuffix(name, "."+w) || strings.HasSuffix(name, "/"+w)
	})
}

// call prints a call as it is written. A function that is named and not called has no arguments.
func (r *reader) call(info *types.Info, from string, f *types.Func, at token.Pos, args []ast.Expr) {
	where := r.at(at)
	i := strings.LastIndexByte(where, ':')
	l := line{Unit: r.unit, Call: true, From: from, To: r.name(f), Path: where[:i], Line: r.fset.PositionFor(at, false).Line, Args: []arg{}}
	for _, a := range args {
		l.Args = append(l.Args, r.arg(info, from, a))
	}
	r.lines = append(r.lines, l)
}

func (r *reader) arg(info *types.Info, from string, e ast.Expr) arg {
	if t, ok := text(info, e); ok {
		return arg{Text: &t}
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.FuncLit:
		return arg{Name: from} // what its body names belongs to the function around it
	case *ast.CallExpr:
		if info.Types[x.Fun].IsType() && len(x.Args) == 1 { // a conversion
			return r.arg(info, from, x.Args[0])
		}
	case *ast.UnaryExpr:
		return r.arg(info, from, x.X)
	}
	if f := function(info, e); f != nil {
		return arg{Name: r.name(f)}
	}
	if v, ok := object(info, e).(*types.Var); ok && !v.IsField() && v.Pkg() != nil && v.Parent() == v.Pkg().Scope() {
		return arg{Name: r.name(v)}
	}
	return arg{}
}

// The place of the method name in the calls that send. Generated clients use the first two.
var methodArg = map[string]int{"Invoke": 1, "NewStream": 2, "NewClientStream": 3}

// code reads one declaration: what it names, and what it sends.
func (r *reader) code(p *packages.Package, node ast.Node, owner types.Object) {
	r.names(p, node, owner, r.name(owner))
	// A function without a name is a part of the one around it. It also has a name of its own, for when it is kept
	// somewhere: what calls it there does not run the rest.
	ast.Inspect(node, func(x ast.Node) bool {
		if l, ok := x.(*ast.FuncLit); ok && r.lits[l].name == "" {
			from := r.name(owner)
			r.count[from]++
			r.lits[l] = literal{p, owner, fmt.Sprintf("%s.func%d", from, r.count[from])}
		}
		return true
	})
}

// keep prints what a function without a name uses, under its own name.
func (r *reader) keep(l *ast.FuncLit) bool {
	x := r.lits[l]
	if x.name == r.name(x.owner) || r.kept[l] {
		return false
	}
	r.kept[l] = true
	r.names(x.pkg, l, x.owner, x.name)
	for _, s := range r.sent[l] {
		s.From = x.name
		r.emit(s)
	}
	return true
}

func (r *reader) names(p *packages.Package, node ast.Node, owner types.Object, from string) {
	r.emit(line{Rel: "uses", Name: from})
	called := map[*ast.Ident]bool{}
	shapes := map[*ast.Ident]bool{} // descriptions of a service that say only how a stream looks
	ast.Inspect(node, func(x ast.Node) bool {
		switch x := x.(type) {
		case *ast.Ident:
			o := p.TypesInfo.Uses[x]
			if o == nil || o == owner || shapes[x] {
				return true
			}
			switch v := o.(type) {
			case *types.Func:
				if recv := v.Signature().Recv(); recv != nil && types.IsInterface(recv.Type()) {
					r.dynamic[v.Origin()] = true
				}
				if !called[x] {
					r.stored[r.name(v)] = true
					if r.wanted(r.name(v)) {
						r.call(p.TypesInfo, from, v, x.Pos(), nil)
					}
				}
			case *types.Var:
				if v.IsField() || v.Pkg() == nil || v.Parent() != v.Pkg().Scope() {
					return true
				}
			default:
				return true
			}
			r.emit(line{Rel: "uses", From: from, To: r.name(o), At: r.at(x.Pos())})
		case *ast.CallExpr:
			f := function(p.TypesInfo, x.Fun)
			if f != nil {
				ast.Inspect(x.Fun, func(y ast.Node) bool {
					if id, ok := y.(*ast.Ident); ok && p.TypesInfo.Uses[id] == f {
						called[id] = true
					}
					return true
				})
				if r.wanted(r.name(f)) {
					r.call(p.TypesInfo, from, f, x.Pos(), x.Args)
				}
			}
			if f == nil || f.Pkg() == nil || f.Pkg().Path() != grpc {
				return true
			}
			i, ok := methodArg[f.Name()]
			if !ok || i >= len(x.Args) {
				return true
			}
			if id := streamOf(p.TypesInfo, x.Args[1]); id != nil && f.Name() != "Invoke" {
				shapes[id] = true
			}
			if op, ok := text(p.TypesInfo, x.Args[i]); ok {
				r.emit(line{Rel: "sends", From: from, To: strings.TrimPrefix(op, "/"), At: r.at(x.Pos())})
			} else if _, passesOn := methodArg[owner.Name()]; !passesOn {
				// A connection that wraps another one passes on a name that its caller has sent already.
				r.hole("sends", from, "", r.at(x.Pos())+" sends an operation whose name is computed")
			}
		}
		return true
	})
}

// streamOf gives the name `X` in `&X.Streams[0]`, if X describes a service. A client gives this to `NewStream`, and gRPC
// takes from it whether the stream goes both ways. It never calls the handler of the server that is there too. So this is
// no use of the handlers: what the call leads to is the operation, by `sends`.
func streamOf(info *types.Info, e ast.Expr) *ast.Ident {
	if u, ok := ast.Unparen(e).(*ast.UnaryExpr); ok && u.Op == token.AND {
		if i, ok := ast.Unparen(u.X).(*ast.IndexExpr); ok {
			if s, ok := ast.Unparen(i.X).(*ast.SelectorExpr); ok && s.Sel.Name == "Streams" && isDesc(info.TypeOf(s.X)) {
				return callee(s.X)
			}
		}
	}
	return nil
}

// implementations links each interface method that the code uses to the methods that it can be.
func (r *reader) implementations(v *values) {
	// The types that have a method, by its name. A large repository has thousands of types and of methods, so each set
	// of methods is made once.
	type candidate struct {
		t   *types.Named
		set *types.MethodSet
	}
	having := map[string][]candidate{}
	for _, p := range r.pkgs {
		for _, o := range p.TypesInfo.Defs {
			if t, ok := o.(*types.TypeName); ok && !t.IsAlias() {
				if n, ok := t.Type().(*types.Named); ok && !types.IsInterface(n) {
					c := candidate{n, types.NewMethodSet(types.NewPointer(n))}
					for i := range c.set.Len() {
						f := c.set.At(i).Obj()
						having[types.Id(f.Pkg(), f.Name())] = append(having[types.Id(f.Pkg(), f.Name())], c)
					}
				}
			}
		}
	}
	for n := range v.others {
		c := candidate{n, types.NewMethodSet(types.NewPointer(n))}
		for i := range c.set.Len() {
			f := c.set.At(i).Obj()
			having[types.Id(f.Pkg(), f.Name())] = append(having[types.Id(f.Pkg(), f.Name())], c)
		}
	}
	v.lib.late(func(it *types.Interface, m *types.Func) (all []*types.Func) {
		for _, c := range having[types.Id(m.Pkg(), m.Name())] {
			if impl := method(c.t, c.set, it, m); impl != nil {
				all = append(all, impl.Origin())
			}
		}
		return all
	})
	todo := slices.Collect(maps.Keys(r.dynamic))
	for len(todo) > 0 {
		m := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		it, _ := m.Signature().Recv().Type().Underlying().(*types.Interface)
		if it == nil {
			continue
		}
		for _, c := range having[types.Id(m.Pkg(), m.Name())] {
			if impl := method(c.t, c.set, it, m); impl != nil && impl.Origin() != m {
				r.emit(line{Rel: "can-be", From: r.name(m), To: r.name(impl), At: r.at(impl.Pos())})
				v.methods(m, impl)
				v.impls[m] = append(v.impls[m], impl.Origin())
				r.led[m] = r.led[m] || v.lib.here(impl.Origin())
				// A struct can have the method from an interface that is embedded in it.
				if impl = impl.Origin(); types.IsInterface(impl.Signature().Recv().Type()) && !r.dynamic[impl] {
					r.dynamic[impl] = true
					todo = append(todo, impl)
				}
			}
		}
	}
}

// method gives the method of t that a call of m can reach, or nil if t is no such interface. set has the methods of *t.
func method(t *types.Named, set *types.MethodSet, it *types.Interface, m *types.Func) *types.Func {
	sel := set.Lookup(m.Pkg(), m.Name())
	if sel == nil {
		return nil
	}
	recv := named(m.Signature().Recv().Type())
	if t.TypeParams().Len() > 0 || recv != nil && recv.TypeParams().Len() > 0 {
		// Before it is known what the parameters are, the names of the methods have to do.
		for i := range it.NumMethods() {
			if set.Lookup(it.Method(i).Pkg(), it.Method(i).Name()) == nil {
				return nil
			}
		}
	} else if !types.Implements(types.NewPointer(t), it) {
		return nil
	}
	f, _ := sel.Obj().(*types.Func)
	return f
}
