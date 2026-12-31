package main

import (
	"cmp"
	"go/ast"
	"go/token"
	"go/types"
	"regexp"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

// What `whence` has to know of the code before it can go back: who puts something into a variable, who calls a function, and what stands around both.

func newWhence(v *values) *whence {
	w := &whence{v: v, puts: map[*types.Var][]put{}, leaked: map[*types.Var]bool{}, without: map[*types.Var]bool{}, nested: map[*types.Var]bool{}, mixed: map[*types.Var]bool{}, homes: map[*types.Var]any{}, params: map[*types.Var]any{},
		loops: map[*types.Var]*loop{}, ranges: map[*ast.RangeStmt]*loop{}, callers: map[any][]caller{}, returns: map[any][]result{}, infos: map[any]*types.Info{}, serving: map[any][]origin{},
		within: map[any][]*ast.FuncLit{}, exits: map[any][]exit{}, stands: map[*ast.CallExpr][]step{}, entered: map[string]*frame{}, walking: map[string]bool{}}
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
	for _, s := range v.sites { // a call of a function that a variable has
		if s.call != nil {
			known := false
			for _, f := range s.fun {
				for g := range f.has {
					c := caller{origin: origin{info: s.info, expr: s.call}, guess: true}
					known = known || g.lit != nil || g.fn != nil && !v.outer(g.fn)
					if g.lit != nil {
						w.callers[g.lit] = append(w.callers[g.lit], c)
					} else if g.fn != nil && !g.expr {
						w.callers[g.fn] = append(w.callers[g.fn], c)
					}
				}
			}
			if !known {
				w.blind = append(w.blind, origin{info: s.info, expr: s.call})
			}
		}
	}
	for m, impls := range v.impls {
		for _, c := range w.callers[m] {
			c.guess = true
			for _, f := range impls {
				w.callers[f] = append(w.callers[f], c)
			}
		}
	}
	slices.SortFunc(w.functions, func(a, b funcAt) int { return cmp.Compare(a.node.Pos(), b.node.Pos()) })
	w.changedElsewhere()
	w.handsOn()
	return w
}

// handsOn is for a function that gives the request and a handler to another one, which calls it: `m.check(w, r, next)`.
func (w *whence) handsOn() {
	for news := true; news; {
		news = false
		for of, calls := range w.callers {
			f, ok := of.(*types.Func)
			if !ok || len(w.serving[of]) == 0 || !isAsked(f.Signature()) {
				continue
			}
			for _, s := range w.serving[of] {
				p, ok := object(s.info, s.expr).(*types.Var)
				if !ok || w.params[p] != of {
					continue
				}
				for _, c := range calls {
					o := w.bind(of, c)[p]
					by := w.owner(c.expr.Pos())
					if o.expr == nil || by == nil || slices.ContainsFunc(w.serving[by], func(s origin) bool { return s.expr == o.expr }) {
						continue
					}
					w.serving[by], news = append(w.serving[by], o), true
				}
			}
		}
	}
}

// changedElsewhere finds the lists and maps that another function or another name of them changes: `fill(routes)`, `maps.Copy(routes, more)`, `x := routes; x[0] = r`.
// What a library sorts keeps its rows, and loses their places.
func (w *whence) changedElsewhere() {
	other := map[*types.Var][]*types.Var{} // for each list, those that are the same one under another name
	link := func(to *types.Var, info *types.Info, e ast.Expr) {
		if v := listIn(info, e); v != nil {
			other[to] = append(other[to], v)
		}
	}
	var changed, sorted []*types.Var
	for v, puts := range w.puts {
		if !isList(v.Type()) {
			continue
		}
		for _, p := range puts {
			if p.expr != nil && p.part == 0 && !p.adds {
				link(v, p.info, p.expr)
			}
		}
	}
	lists := func(args []ast.Expr, info *types.Info, to *[]*types.Var) {
		for _, a := range args {
			if v := listIn(info, a); v != nil {
				*to = append(*to, v)
			}
		}
	}
	for of, calls := range w.callers {
		f, named := of.(*types.Func)
		if named && w.v.outer(f) {
			for _, c := range calls {
				if args := c.expr.(*ast.CallExpr).Args; sorts(f) {
					lists(args, c.info, &sorted)
				} else if !w.keeps(f) {
					lists(args, c.info, &changed)
				}
			}
			continue
		}
		if !w.hasList(of) {
			continue
		}
		for _, c := range calls {
			for p, o := range w.bind(of, c) {
				if o.expr != nil && isList(p.Type()) {
					link(p.Origin(), c.info, o.expr)
				}
			}
		}
	}
	for _, c := range w.blind { // a function that a variable has
		lists(c.expr.(*ast.CallExpr).Args, c.info, &changed)
	}
	spread := func(marks map[*types.Var]bool, todo []*types.Var) {
		for v := range marks {
			todo = append(todo, other[v]...)
		}
		for len(todo) > 0 {
			v := todo[len(todo)-1]
			if todo = todo[:len(todo)-1]; !marks[v] {
				marks[v] = true
				todo = append(todo, other[v]...)
			}
		}
	}
	for v, puts := range w.puts {
		if isList(v.Type()) && slices.ContainsFunc(puts, func(p put) bool { return p.adds || p.unknown && p.in == nil }) {
			changed = append(changed, other[v]...)
		}
	}
	spread(w.leaked, changed)
	spread(w.mixed, sorted)
}

// hasList says that a function gets a list or a map.
func (w *whence) hasList(of any) bool {
	var sig *types.Signature
	switch f := of.(type) {
	case *types.Func:
		sig = f.Signature()
	case *ast.FuncLit:
		if info := w.infos[of]; info != nil { // nil in code that is not read
			sig = signature(typeIn(info, f))
		}
	}
	if sig == nil {
		return false
	}
	for p := range sig.Params().Variables() {
		if isList(p.Type()) {
			return true
		}
	}
	return sig.Recv() != nil && isList(sig.Recv().Type())
}

// listIn gives the variable that has this list. An array is none, because each name has a copy.
func listIn(info *types.Info, e ast.Expr) *types.Var {
	for {
		if e = ast.Unparen(e); info.Types[e].IsType() {
			return nil
		}
		if s, ok := e.(*ast.SliceExpr); ok {
			e = s.X
		} else if c, ok := e.(*ast.CallExpr); ok && info.Types[c.Fun].IsType() && len(c.Args) == 1 { // `sort.StringSlice(ps)`
			e = c.Args[0]
		} else {
			break
		}
	}
	v, ok := object(info, e).(*types.Var)
	if !ok || !isList(v.Type()) {
		return nil
	}
	if _, array := v.Type().Underlying().(*types.Array); array {
		return nil
	}
	return v.Origin()
}

func sorts(f *types.Func) bool {
	return f.Pkg() != nil && (f.Pkg().Path() == "sort" || f.Pkg().Path() == "slices" && (strings.HasPrefix(f.Name(), "Sort") && f.Name() != "Sorted" || f.Name() == "Reverse"))
}

// keeps says that a function of a library changes nothing in a list that it gets.
func (w *whence) keeps(f *types.Func) bool {
	if f.Pkg() == nil || says(f) || routerPackage(f.Pkg()) {
		return true
	}
	switch f.Pkg().Path() {
	case "strings", "net/http", "path", "path/filepath", "context":
		return true
	case "slices", "maps":
		return !regexp.MustCompile(`^(Copy|Delete|Insert|Compact|Replace|Grow|Clip)`).MatchString(f.Name())
	}
	return false
}

// passes notes that a call of a router runs a function with a part of that router, as in `r.Route("/users", func(r chi.Router) { … })`.
func (w *whence) passes(info *types.Info, c *ast.CallExpr, f ast.Expr) {
	e := ast.Unparen(f)
	of := any(nil)
	if l, ok := e.(*ast.FuncLit); ok {
		of = l
	} else if g := function(info, e); g != nil {
		of = g.Origin()
	} else {
		w.bound = map[*types.Var]origin{}
		if o := w.quiet(origin{info: info, expr: e}); o.expr != nil {
			if l, ok := o.expr.(*ast.FuncLit); ok {
				of = l
			}
		}
	}
	if of != nil {
		w.callers[of] = append(w.callers[of], caller{origin: origin{info: info, expr: c}, passed: e})
	}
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

// result is a statement that returns.
type result struct {
	info  *types.Info
	stmt  *ast.ReturnStmt
	steps []step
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
			l := &loop{r.info, x, r.of}
			r.ranges[x] = l
			for _, e := range []ast.Expr{x.Key, x.Value} {
				if e != nil {
					if v := r.variable(e); v != nil {
						r.loops[v.Origin()], r.homes[v.Origin()] = l, r.of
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
	case *ast.ReturnStmt:
		r.returns[r.of] = append(r.returns[r.of], result{info, x, steps})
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
	case *ast.CompositeLit:
		r.literal(x)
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

// literal notes the fields that a struct gets.
func (r *whenceReader) literal(x *ast.CompositeLit) {
	st := structOf(typeIn(r.info, x))
	if st == nil {
		return
	}
	set := func(v types.Object, e ast.Expr) {
		if v, ok := v.(*types.Var); ok {
			r.puts[v.Origin()] = append(r.puts[v.Origin()], put{origin: origin{info: r.info, expr: e}, in: x, of: r.of})
		}
	}
	keyed := len(x.Elts) == 0
	for i, e := range x.Elts {
		if kv, ok := e.(*ast.KeyValueExpr); ok {
			keyed = true
			if k, ok := kv.Key.(*ast.Ident); ok {
				set(r.info.Uses[k], kv.Value)
			}
		} else if i < st.NumFields() {
			set(st.Field(i), e)
		}
	}
	if keyed && len(x.Elts) < st.NumFields() {
		has := fields(x)
		for f := range st.Fields() {
			if has[f.Name()] == nil {
				r.without[f.Origin()] = true
			}
		}
	}
}

func (r *whenceReader) call(x *ast.CallExpr) {
	f := function(r.info, x.Fun)
	if id, ok := ast.Unparen(x.Fun).(*ast.Ident); ok && r.info.Types[x.Fun].IsBuiltin() && slices.Contains([]string{"copy", "delete", "clear"}, id.Name) && len(x.Args) > 0 {
		if v, ok := object(r.info, x.Args[0]).(*types.Var); ok {
			r.leaked[v.Origin()] = true
		}
	}
	for _, a := range x.Args { // `json.Unmarshal(text, &config)`
		if p, ok := typeIn(r.info, a).Underlying().(*types.Pointer); ok && (f == nil || r.v.outer(f)) && !says(f) {
			r.filled(p.Elem())
		}
		if u, ok := ast.Unparen(a).(*ast.UnaryExpr); ok && u.Op == token.AND && (f == nil || r.v.outer(f)) {
			if v, ok := object(r.info, u.X).(*types.Var); ok {
				r.leaked[v.Origin()] = true
			}
		}
	}
	if s := signature(typeIn(r.info, x.Fun)); f == nil && s != nil && isAsked(s) && object(r.info, x.Fun) != nil { // `next(w, r)`
		r.serving[r.of] = append(r.serving[r.of], origin{info: r.info, expr: x.Fun})
	}
	if f != nil {
		r.callers[f.Origin()] = append(r.callers[f.Origin()], caller{origin: origin{info: r.info, expr: x}})
		if s, ok := ast.Unparen(x.Fun).(*ast.SelectorExpr); ok && f.Name() == "ServeHTTP" && len(x.Args) == 2 {
			o := origin{info: r.info, expr: s.X}
			if r.serving[r.of] = append(r.serving[r.of], o); !r.asked { // it made the request itself
				r.drives = append(r.drives, o)
			}
		}
	}
}

// says is for functions that only write down what they get.
func says(f *types.Func) bool {
	return f != nil && f.Pkg() != nil && slices.Contains([]string{"fmt", "log", "log/slog", "errors"}, f.Pkg().Path())
}

// filled notes that code which is not read can set each field of a struct.
func (w *whence) filled(t types.Type) {
	n := named(t)
	if n == nil || n.Obj().Pkg() == nil || !w.v.read[n.Obj().Pkg()] || structOf(t) == nil {
		return
	}
	for f := range structOf(t).Fields() {
		if f = f.Origin(); w.leaked[f] {
			continue
		} else if isExact(f.Type()) {
			w.leaked[f] = true
		} else if structOf(f.Type()) != nil && !w.nested[f] {
			w.nested[f] = true
			w.filled(f.Type())
		}
	}
}
