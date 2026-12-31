package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"

	"golang.org/x/tools/go/packages"
)

// registrations finds what is registered for each service, through functions that pass their parameter on.
func (r *reader) registrations(all map[types.Object]*service) {
	type param struct {
		f *types.Func
		i int
	}
	passes := map[param]map[*service]bool{}
	registers := set{} // the names of the functions in it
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
						registers[f.Name()] = true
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
		r.registerings = append(r.registerings, registering{p, s})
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
	// given is what a call of f registers its argument i for. If f is a method of an interface, it can be each one that fits.
	given := func(f *types.Func, i int) map[*service]bool {
		if !types.IsInterface(receiverType(f)) {
			return passes[param{f.Origin(), i}]
		}
		all := map[*service]bool{}
		it, _ := receiverType(f).Underlying().(*types.Interface)
		for _, c := range r.having()[types.Id(f.Pkg(), f.Name())] {
			if impl := method(c.t, c.set, it, f); impl != nil {
				maps.Copy(all, passes[param{impl.Origin(), i}])
			}
		}
		return all
	}
	for news := true; news; {
		news = false
		r.each(func(p *packages.Package, node ast.Node, owner types.Object) {
			ast.Inspect(node, func(x ast.Node) bool {
				c, ok := x.(*ast.CallExpr)
				if !ok {
					return true
				}
				// RegisterService can be kept in a variable, and then nothing names it here.
				f := function(p.TypesInfo, c.Fun)
				if (f == nil || f.Name() == "RegisterService") && len(c.Args) == 2 && isDesc(p.TypesInfo.TypeOf(c.Args[0])) {
					s := all[object(p.TypesInfo, c.Args[0])]
					if s == nil {
						if o, ok := owner.(*types.Func); !ok || o.Name() != "RegisterService" { // a wrapper passes it on
							r.hole("serves", "", "", r.at(c.Pos())+" registers a service that is not read")
						}
						return true
					}
					news = note(p, owner, s, c.Args[1]) || news
				}
				if f == nil || !registers[f.Name()] {
					return true
				}
				for i, a := range c.Args {
					for s := range given(f, i) {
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
				if !ok || calls[x] || !registers[f.Name()] {
					return true
				}
				for i := range f.Signature().Params().Len() {
					for s := range given(f, i) {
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
