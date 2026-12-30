package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/packages"
)

// code reads one declaration: what it names, and what it sends.
func (r *reader) code(p *packages.Package, node ast.Node, owner types.Object) {
	r.names(p, node, owner, r.name(owner))
	// A function without a name is a part of the one around it. It also has a name of its own, for when it is kept
	// somewhere: what calls it there does not run the rest.
	ast.Inspect(node, func(x ast.Node) bool {
		if l, ok := x.(*ast.FuncLit); ok && r.lits[l].name == "" {
			r.lits[l] = literal{p, owner, r.next(p, r.name(owner))}
		}
		return true
	})
}

// places says where each function and each variable of a package stands. The methods of an interface and the functions without a name stand inside of something
// else, and would count as a part of it.
func (r *reader) places() {
	r.each(func(p *packages.Package, node ast.Node, owner types.Object) {
		if _, inside := r.dirs[p.Types]; !inside || owner.Name() == "_" || owner.Name() == "init" && receiverless(owner) {
			return // a package can have many of these
		}
		if v, ok := owner.(*types.Var); ok {
			node = ast.NewIdent(v.Name())
			node.(*ast.Ident).NamePos = v.Pos()
		}
		r.standsAt(r.name(owner), node)
	})
}

func receiverless(o types.Object) bool {
	f, ok := o.(*types.Func)
	return ok && f.Signature().Recv() == nil
}

// standsAt prints a name with its lines.
func (r *reader) standsAt(name string, node ast.Node) {
	from, to := r.fset.Position(node.Pos()), r.fset.Position(node.End())
	l := line{Rel: "uses", Name: name}
	if file, ok := r.fromRoot(from.Filename); ok {
		l.File, l.First, l.Last, l.Of = file, from.Line, max(from.Line, to.Line), new(string)
	}
	r.emit(l)
}

// loops names the body of each loop over a function, since that function calls it. Go counts these in another way, so they
// come after all functions without a name.
func (r *reader) loops(p *packages.Package, node ast.Node, owner types.Object) {
	ast.Inspect(node, func(x ast.Node) bool {
		if l, ok := x.(*ast.RangeStmt); ok && signature(p.TypesInfo.TypeOf(l.X)) != nil && r.lits[l.Body].name == "" {
			r.lits[l.Body] = literal{p, owner, r.next(p, r.name(owner))}
		}
		return true
	})
}

// keep prints what a function without a name uses, under its own name.
func (r *reader) keep(l ast.Node) bool {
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
	r.forTests(from, node.Pos())
	called := map[*ast.Ident]bool{}
	shapes := map[*ast.Ident]bool{} // descriptions of a service that say only how a stream looks
	ast.Inspect(node, func(x ast.Node) bool {
		switch x := x.(type) {
		case *ast.RangeStmt: // a loop over a function calls it
			if f := function(p.TypesInfo, x.X); f != nil && !r.wanted(r.name(f)) {
				called[callee(x.X)] = true
			}
		case *ast.Ident:
			o := p.TypesInfo.Uses[x]
			if o == nil || shapes[x] {
				return true
			}
			// What a function without a name keeps of the one around it is a link like any other. See keep.
			if o == owner && from == r.name(o) {
				if !called[x] {
					r.stored[from] = true
				}
				if _, ok := o.(*types.Func); ok || r.withTests { // for a walk this says nothing, and for an edit it does
					r.emit(line{Rel: "uses", From: from, To: from, At: r.at(x.Pos())})
				}
				return true
			}
			to := r.name(o)
			switch v := o.(type) {
			case *types.Func:
				if n := r.instanceName(v); n != "" {
					to = n
				} else if recv := v.Signature().Recv(); recv != nil && types.IsInterface(recv.Type()) {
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
			r.emit(line{Rel: "uses", From: from, To: to, At: r.at(x.Pos())})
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
			if f == nil {
				return true
			}
			i, ok := sender(f)
			if !ok || i >= len(x.Args) {
				return true
			}
			if id := streamOf(p.TypesInfo, x.Args[1]); id != nil && f.Name() != "Invoke" {
				shapes[id] = true
			}
			r.sendings = append(r.sendings, sending{p, from, f.Name() != "Invoke", x.Pos()})
			if op, ok := text(p.TypesInfo, x.Args[i]); ok {
				r.emit(line{Rel: "sends", From: from, To: strings.TrimPrefix(op, "/"), At: r.at(x.Pos())})
			} else if !handsOn(p.TypesInfo, owner, x.Args[i]) {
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
