package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/packages"
)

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
