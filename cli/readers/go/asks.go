package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// Interfaces that code outside of the repository asks a value for: `w.(io.StringWriter)`, `case fmt.Stringer`, `errors.As(err, &t)`.
//
// The bodies of such code are left out, since they are most of the memory. But only they say what is asked for, and that can be an
// interface of another package, or one without a name. So of each body only these questions stay (see `onlyAsks`), and `readAsks` takes
// them out again before anybody else looks at the code. Where the value in a question has a type that is still known, the question is only for
// values of that type.

// ask is one question. `of` is the type of the value that is asked, or nil if it is not known.
type ask struct{ it, of *types.Interface }

// onlyAsks gives a body with nothing but the questions of another one, or nil if it has none. For each it declares a variable of the
// interface, and after that it asks the value once more.
func onlyAsks(body *ast.BlockStmt) *ast.BlockStmt {
	if body == nil {
		return nil
	}
	var inner, out []ast.Stmt
	blank := func() *ast.Ident { return &ast.Ident{NamePos: body.Pos(), Name: "_"} }
	add := func(t, x ast.Expr) {
		out = append(out, &ast.DeclStmt{Decl: &ast.GenDecl{TokPos: t.Pos(), Tok: token.VAR, Specs: []ast.Spec{&ast.ValueSpec{Names: []*ast.Ident{blank()}, Type: t}}}})
		if x != nil && short(x) {
			out = append(out, &ast.AssignStmt{Lhs: []ast.Expr{blank()}, TokPos: t.Pos(), Tok: token.ASSIGN, Rhs: []ast.Expr{x}})
		}
	}
	as := false // it has `errors.As(err, &x)`, and the type is at the variable
	var vars []ast.Expr
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.GenDecl:
			for _, s := range n.Specs {
				if s, ok := s.(*ast.ValueSpec); ok && s.Type != nil {
					vars = append(vars, s.Type)
				}
			}
			if n.Tok == token.TYPE { // a question can name it
				inner = append(inner, &ast.DeclStmt{Decl: n})
				return false
			}
		case *ast.TypeAssertExpr:
			if n.Type != nil {
				add(n.Type, n.X)
			}
		case *ast.TypeSwitchStmt:
			var x ast.Expr
			switch a := n.Assign.(type) {
			case *ast.ExprStmt:
				x = ast.Unparen(a.X).(*ast.TypeAssertExpr).X
			case *ast.AssignStmt:
				x = ast.Unparen(a.Rhs[0]).(*ast.TypeAssertExpr).X
			}
			for _, c := range n.Body.List {
				for _, t := range c.(*ast.CaseClause).List {
					if id, ok := t.(*ast.Ident); !ok || id.Name != "nil" {
						add(t, x)
					}
				}
			}
		case *ast.CallExpr:
			if t := asksByType(n); t != nil {
				add(t, nil)
			}
			id := callee(n.Fun)
			as = as || id != nil && id.Name == "As" && len(n.Args) == 2
		}
		return true
	})
	if as {
		for _, t := range vars {
			add(t, nil)
		}
	}
	if len(out) == 0 {
		return nil
	}
	return &ast.BlockStmt{Lbrace: body.Lbrace, List: append(inner, out...), Rbrace: body.Rbrace}
}

// short says that a value is a name or a field, so that nothing else of the body is needed to know its type.
func short(x ast.Expr) bool {
	for {
		switch e := ast.Unparen(x).(type) {
		case *ast.Ident:
			return true
		case *ast.SelectorExpr:
			x = e.X
		default:
			return false
		}
	}
}

// asksByType gives I in `reflect.TypeFor[I]()`, `errors.AsType[I](err)` and `(*I)(nil)`.
func asksByType(c *ast.CallExpr) ast.Expr {
	switch f := ast.Unparen(c.Fun).(type) {
	case *ast.IndexExpr:
		if id := callee(f.X); id != nil && (id.Name == "TypeFor" || id.Name == "AsType") {
			return f.Index
		}
	case *ast.StarExpr:
		if len(c.Args) == 1 {
			if id, ok := c.Args[0].(*ast.Ident); ok && id.Name == "nil" {
				return f.X
			}
		}
	}
	return nil
}

// readAsks takes the questions out of the packages whose bodies were left out.
func (r *reader) readAsks() {
	r.asks = map[*types.Package][]ask{}
	if r.work.pkgs != nil { // another module can have taken the questions out of the same package
		r.asks = r.work.asks
	}
	for _, p := range r.all {
		if _, done := r.asks[p.Types]; done || p.Types == nil || p.TypesInfo == nil {
			continue
		}
		if _, inside := r.dirs[p.Types]; inside {
			continue
		}
		r.asks[p.Types] = nil
		whole := !r.dependency(p) // it speaks gRPC, so it keeps its bodies
		add := func(t, x ast.Expr) {
			tv := p.TypesInfo.Types[t]
			if !tv.IsType() || open(tv.Type) {
				return
			}
			it, ok := tv.Type.Underlying().(*types.Interface)
			if !ok || it.NumMethods() == 0 || isMessage(it) {
				return
			}
			a := ask{it: it}
			if x != nil {
				if t := p.TypesInfo.TypeOf(x); t != nil && !open(t) {
					a.of, _ = t.Underlying().(*types.Interface)
				}
			}
			if !slices.ContainsFunc(r.asks[p.Types], func(b ask) bool {
				return types.Identical(a.it, b.it) && (b.of == nil || a.of != nil && types.Identical(a.of, b.of))
			}) {
				r.asks[p.Types] = append(r.asks[p.Types], a)
			}
		}
		for _, f := range p.Syntax {
			for _, d := range f.Decls {
				switch d := d.(type) {
				case *ast.GenDecl:
					if d.Tok == token.VAR {
						ast.Inspect(d, func(n ast.Node) bool {
							if c, ok := n.(*ast.CallExpr); ok {
								if t := asksByType(c); t != nil {
									add(t, nil)
								}
							}
							return true
						})
					}
				case *ast.FuncDecl:
					body := d.Body
					if whole {
						body = onlyAsks(body)
					}
					if body == nil {
						continue
					}
					for i, s := range body.List {
						v, ok := s.(*ast.DeclStmt)
						if !ok || v.Decl.(*ast.GenDecl).Tok != token.VAR {
							continue
						}
						var x ast.Expr
						if i+1 < len(body.List) {
							if a, ok := body.List[i+1].(*ast.AssignStmt); ok {
								x = a.Rhs[0]
							}
						}
						add(v.Decl.(*ast.GenDecl).Specs[0].(*ast.ValueSpec).Type, x)
					}
					if !whole {
						d.Body = nil
					}
				}
			}
		}
	}
}

// answers says that a value of type t can be what is asked.
func (a ask) answers(t types.Type) bool { return a.of == nil || types.Implements(t, a.of) }

// isMessage says that only messages of protobuf fit an interface. What its library does with them is not followed.
func isMessage(it *types.Interface) bool {
	return has(it, "ProtoReflect") || has(it, "ProtoMessage")
}

// behind is a value that is an interface of its own when code outside gets it, such as an `error` that is given to `errors.Is`.
type behind struct {
	by    []string
	it    *types.Interface
	who   []string
	at    token.Pos
	takes bool
}

// askedBehind leads to what such code asks the value for besides the methods of its interface. The value can be of each type that fits both.
func (l *library) askedBehind(link func(by []string, m *types.Func, at token.Pos, takes bool)) {
	type question struct {
		it  *types.Interface
		who string
	}
	having := l.v.r.having()
	known := map[question][]*types.Func{}
	of := map[string][]foreign{}
	for _, fs := range l.first {
		for _, f := range fs {
			of[f.who] = append(of[f.who], f)
		}
	}
	for _, b := range l.behind {
		for _, who := range b.who {
			q := question{b.it, who}
			ms, ok := known[q]
			if !ok {
				all := map[*types.Func]bool{}
				for _, c := range having[types.Id(b.it.Method(0).Pkg(), b.it.Method(0).Name())] {
					if method(c.t, c.set, b.it, b.it.Method(0)) == nil {
						continue
					}
					for _, f := range of[who] {
						// What it only declares, as `io` does with `io.Closer`, is not asked for.
						if !f.asked || f.of != nil && !fitsAll(c, f.of) {
							continue
						}
						for m := range f.it.Methods() {
							if who == "fmt" && has(b.it, "Error") && m.Name() != "Format" {
								continue // `fmt` prints an error with `Error`, and never unwraps it
							}
							if !has(b.it, m.Name()) {
								if impl := method(c.t, c.set, f.it, m); impl != nil && l.here(impl.Origin()) {
									all[impl.Origin()] = true
								}
							}
						}
					}
				}
				for m := range all {
					ms = append(ms, m)
				}
				known[q] = ms
			}
			for _, m := range ms {
				link(b.by, m, b.at, b.takes)
			}
		}
	}
}

func fitsAll(c candidate, it *types.Interface) bool {
	return it.NumMethods() == 0 || method(c.t, c.set, it, it.Method(0)) != nil
}

func has(it *types.Interface, name string) bool {
	for m := range it.Methods() {
		if m.Name() == name {
			return true
		}
	}
	return false
}
