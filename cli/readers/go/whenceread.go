package main

import (
	"cmp"
	"go/ast"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/packages"
)

// What `whence` has to know of the code before it can go back: who puts something into a variable, who calls a function, and what stands around both.

func newWhence(v *values) *whence {
	w := &whence{v: v, puts: map[*types.Var][]put{}, leaked: map[*types.Var]bool{}, homes: map[*types.Var]any{}, params: map[*types.Var]any{},
		loops: map[*types.Var]bool{}, callers: map[*types.Func][]*ast.CallExpr{}, infos: map[any]*types.Info{},
		within: map[any][]*ast.FuncLit{}, exits: map[any][]exit{}, stands: map[*ast.CallExpr][]step{}, walking: map[string]bool{}}
	v.r.each(func(p *packages.Package, node ast.Node, owner types.Object) {
		r := &whenceReader{whence: w, info: p.TypesInfo}
		if v, ok := owner.(*types.Var); ok {
			if e, ok := node.(ast.Expr); ok {
				w.puts[v.Origin()] = append(w.puts[v.Origin()], put{origin: origin{info: p.TypesInfo, expr: e}})
			}
		} else {
			f := owner.(*types.Func)
			r.of, r.asked = f, isAsked(f.Signature())
			w.functions = append(w.functions, funcAt{node, f})
			w.declares(p.TypesInfo, f, f.Signature())
		}
		r.read(node, nil)
	})
	slices.SortFunc(w.functions, func(a, b funcAt) int { return cmp.Compare(a.node.Pos(), b.node.Pos()) })
	return w
}

func (w *whence) declares(info *types.Info, f any, sig *types.Signature) {
	w.infos[f] = info
	for p := range sig.Params().Variables() {
		w.params[p], w.homes[p] = f, f
	}
	if sig.Recv() != nil {
		w.params[sig.Recv()], w.homes[sig.Recv()] = f, f
	}
}

// whenceReader reads one function.
type whenceReader struct {
	*whence
	info *types.Info
	of   any
	// the block that is read now
	block ast.Node
	asked bool // it, or one around it, gets a request
}

// isAsked says that a function gets a request.
func isAsked(s *types.Signature) bool {
	for p := range s.Params().Variables() {
		if n := named(p.Type()); n != nil && n.Obj().Pkg() != nil && (isType(n, "net/http", "Request") || routerPackage(n.Obj().Pkg()) && routerOf(n) == nil) {
			return true
		}
	}
	return false
}

func (r *whenceReader) variable(e ast.Expr) (v *types.Var) {
	if id, ok := e.(*ast.Ident); ok && r.info.Defs[id] != nil {
		v, _ = r.info.Defs[id].(*types.Var)
		return v
	}
	v, _ = object(r.info, e).(*types.Var)
	return v
}

func (r *whenceReader) puts_(e ast.Expr, o origin, stmt ast.Node, steps []step) {
	e = ast.Unparen(e)
	p := put{origin: o, from: stmt.Pos(), to: stmt.End(), steps: steps, of: r.of}
	if o.info == nil {
		p.info = r.info
	}
	switch x := e.(type) {
	case *ast.StarExpr: // it can be any variable of this type
		if v := r.variable(x.X); v != nil {
			r.leaked[v.Origin()] = true
		}
		return
	case *ast.IndexExpr:
		e = ast.Unparen(x.X)
		if isMap(typeIn(r.info, x.X)) && o.expr != nil && o.part == 0 {
			p.adds, p.expr = true, &ast.KeyValueExpr{Key: x.Index, Value: o.expr}
		} else {
			p.origin = origin{info: r.info, unknown: true}
		}
	}
	if s, ok := e.(*ast.SelectorExpr); ok && r.info.Selections[s] != nil {
		p.base = s.X
		if len(r.info.Selections[s].Index()) > 1 {
			p.base = nil
		}
	}
	if v := r.variable(e); v != nil {
		v = v.Origin()
		if !v.IsField() && r.homes[v] == nil && v.Parent() != nil && v.Pkg() != nil && v.Parent() != v.Pkg().Scope() {
			r.homes[v] = r.of
		}
		r.puts[v] = append(r.puts[v], p)
	}
}

// read goes through a part of the function that stands inside of these steps.
func (r *whenceReader) read(node ast.Node, steps []step) {
	if node == nil {
		return
	}
	ast.Inspect(node, func(x ast.Node) bool {
		into := func(n ast.Node, s step) {
			if n != nil {
				s.node, s.info = n, r.info
				before := r.block
				r.block = n
				r.read(n, append(slices.Clone(steps), s))
				r.block = before
			}
		}
		switch x := x.(type) {
		case *ast.FuncLit:
			if x == node {
				return true
			}
			r.within[r.of] = append(r.within[r.of], x)
			if sig, ok := typeIn(r.info, x).(*types.Signature); ok {
				r.declares(r.info, x, sig)
				r.functions = append(r.functions, funcAt{x, x})
				(&whenceReader{r.whence, r.info, x, x, r.asked || isAsked(sig)}).read(x.Body, nil)
			}
			return false
		case *ast.IfStmt:
			r.readAll(steps, x.Init, x.Cond)
			into(x.Body, step{cond: x.Cond})
			if leaves(x.Body.List) {
				r.exits[r.of] = append(r.exits[r.of], exit{info: r.info, cond: x.Cond, of: x, block: r.block})
			} else if x.Else != nil && leavesFrom(x.Else) {
				r.exits[r.of] = append(r.exits[r.of], exit{info: r.info, cond: x.Cond, not: true, of: x, block: r.block})
			}
			if x.Else != nil {
				into(x.Else, step{cond: x.Cond, not: true})
			}
			return false
		case *ast.SwitchStmt:
			r.readAll(steps, x.Init, x.Tag)
			for _, c := range x.Body.List {
				into(c, step{of: x})
			}
			return false
		case *ast.TypeSwitchStmt:
			r.readAll(steps, x.Init, x.Assign)
			for _, c := range x.Body.List {
				into(c, step{of: x})
			}
			return false
		case *ast.SelectStmt:
			for _, c := range x.Body.List {
				into(c, step{of: x})
			}
			return false
		case *ast.ForStmt:
			r.readAll(steps, x.Init)
			s := step{of: x, loops: true}
			into(x.Body, s)
			if x.Post != nil {
				into(x.Post, s)
			}
			r.readAll(steps, x.Cond)
			return false
		case *ast.RangeStmt:
			r.readAll(steps, x.X)
			for _, e := range []ast.Expr{x.Key, x.Value} {
				if e != nil {
					if v := r.variable(e); v != nil {
						r.loops[v.Origin()], r.homes[v.Origin()] = true, r.of
					}
				}
			}
			into(x.Body, step{of: x, loops: true})
			return false
		default:
			r.note(x, steps)
		}
		return true
	})
}

func (r *whenceReader) readAll(steps []step, nodes ...ast.Node) {
	for _, n := range nodes {
		switch n := n.(type) {
		case ast.Stmt:
			if n != nil {
				r.read(n, steps)
			}
		case ast.Expr:
			if n != nil {
				r.read(n, steps)
			}
		}
	}
}

func (r *whenceReader) note(x ast.Node, steps []step) {
	info := r.info
	switch x := x.(type) {
	case *ast.IncDecStmt:
		r.puts_(x.X, lost, x, steps)
	case *ast.AssignStmt:
		for i, e := range x.Lhs {
			switch {
			case x.Tok == token.ADD_ASSIGN:
				r.puts_(e, origin{info: info, expr: &ast.BinaryExpr{X: e, Op: token.ADD, Y: x.Rhs[0]}}, x, steps)
			case x.Tok != token.ASSIGN && x.Tok != token.DEFINE:
				r.puts_(e, lost, x, steps)
			case len(x.Lhs) != len(x.Rhs):
				r.puts_(e, origin{info: info, expr: x.Rhs[0], part: i + 1}, x, steps)
			default:
				r.puts_(e, origin{info: info, expr: x.Rhs[i]}, x, steps)
			}
		}
	case *ast.ValueSpec:
		for i, n := range x.Names {
			v, ok := info.Defs[n].(*types.Var)
			switch {
			case !ok:
			case len(x.Values) == 0:
				r.puts_(n, origin{zero: v.Type(), at: v}, x, steps)
			case len(x.Values) != len(x.Names):
				r.puts_(n, origin{info: info, expr: x.Values[0], part: i + 1}, x, steps)
			default:
				r.puts_(n, origin{info: info, expr: x.Values[i]}, x, steps)
			}
		}
	case *ast.UnaryExpr:
		if v, ok := object(info, x.X).(*types.Var); ok && x.Op == token.AND && isExact(v.Type()) {
			r.leaked[v.Origin()] = true
		}
	case *ast.CallExpr:
		if len(steps) > 0 {
			r.stands[x] = steps
		}
		r.call(x)
	}
}

// exit is an `if` that leaves the block around it.
type exit struct {
	info  *types.Info
	cond  ast.Expr
	not   bool
	of    *ast.IfStmt
	block ast.Node
}

func (r *whenceReader) call(x *ast.CallExpr) {
	f := function(r.info, x.Fun)
	if id, ok := ast.Unparen(x.Fun).(*ast.Ident); ok && r.info.Types[x.Fun].IsBuiltin() && slices.Contains([]string{"copy", "delete", "clear"}, id.Name) && len(x.Args) > 0 {
		if v, ok := object(r.info, x.Args[0]).(*types.Var); ok {
			r.leaked[v.Origin()] = true
		}
	}
	for _, a := range x.Args { // `json.Unmarshal(text, &config)`
		if u, ok := ast.Unparen(a).(*ast.UnaryExpr); ok && u.Op == token.AND && (f == nil || r.v.outer(f)) {
			if v, ok := object(r.info, u.X).(*types.Var); ok {
				r.leaked[v.Origin()] = true
			}
		}
	}
	if f != nil {
		r.callers[f.Origin()] = append(r.callers[f.Origin()], x)
		if s, ok := ast.Unparen(x.Fun).(*ast.SelectorExpr); ok && f.Name() == "ServeHTTP" && len(x.Args) == 2 {
			if !r.asked { // it made the request itself
				r.drives = append(r.drives, origin{info: r.info, expr: s.X})
			}
		}
	}
}
