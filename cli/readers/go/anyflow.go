package main

import (
	"go/ast"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/types/typeutil"
)

// Which types an `any` can have where code of the repository gives it to a library: `func log(x any) { fmt.Println(x) }`.
//
// The place where a value became `any` has its links already. So who comes to `log` from there needs no more, and `log` only `takes` the methods of
// what its callers hand over, for a question that starts at it. If the value comes out of a field or a variable of a package, whoever put it there can be
// anywhere, and then the link is `uses`.
//
// Each variable is one place for all that it ever has, and so is a list or a map of `any`. A value goes on by an assignment, an argument, a result and a
// method of an interface. What comes back from a library is not followed, and neither is an argument of a call through a value.

type anyFlow struct {
	r     *reader
	next  map[*types.Var]map[*types.Var]bool // where a value goes on to
	prev  map[*types.Var]map[*types.Var]bool
	types map[*types.Var]*typeutil.Map
	ends  map[*types.Var]map[anyEnd]bool // what gets the value in the end
	sites []anySite
	owner map[*types.Var]string // the function that has this parameter
}

// anyEnd is a library that gets the value.
type anyEnd struct {
	who    string
	finder string // the package that finds methods by their names, if it is one
}

// anySite is a place where a value goes on to another variable, or to a library.
type anySite struct {
	by   []string
	at   token.Pos
	vars []*types.Var
	is   []types.Type // types that are known there
	to   *types.Var
	end  anyEnd
}

// loosely says that a type is `any`, or a list, a map, a channel or a pointer of it.
func loosely(t types.Type) bool {
	if t == nil {
		return false
	}
	if _, ok := types.Unalias(t).(*types.TypeParam); ok {
		return false
	}
	it, ok := t.Underlying().(*types.Interface)
	return ok && it.NumMethods() == 0 || ofAny(t)
}

func (a *anyFlow) put(s anySite) {
	if len(s.vars) == 0 && len(s.is) == 0 {
		return
	}
	if s.to != nil {
		for _, x := range s.vars {
			if x == s.to {
				continue
			}
			for _, e := range []struct {
				m    map[*types.Var]map[*types.Var]bool
				a, b *types.Var
			}{{a.next, x, s.to}, {a.prev, s.to, x}} {
				if e.m[e.a] == nil {
					e.m[e.a] = map[*types.Var]bool{}
				}
				e.m[e.a][e.b] = true
			}
		}
		for _, t := range s.is {
			a.has(s.to).Set(t, true)
		}
	}
	a.sites = append(a.sites, s)
}

func (a *anyFlow) has(v *types.Var) *typeutil.Map {
	if a.types[v] == nil {
		a.types[v] = &typeutil.Map{}
	}
	return a.types[v]
}

// read reads one declaration.
func (a *anyFlow) read(p *packages.Package, node ast.Node, owner types.Object) {
	info := p.TypesInfo
	var from func(e ast.Expr) ([]*types.Var, []types.Type)
	results := func(c *ast.CallExpr) *types.Tuple {
		f := function(info, c.Fun)
		if f == nil || a.r.dirs[f.Pkg()] == "" {
			return nil
		}
		return f.Origin().Signature().Results()
	}
	// from gives the variables that a value can come from, and the types that it has if it becomes `any` here.
	from = func(e ast.Expr) (vs []*types.Var, ts []types.Type) {
		e = ast.Unparen(e)
		t := info.TypeOf(e)
		if t == nil {
			return nil, nil
		}
		add := func(e ast.Expr) {
			v, t := from(e)
			vs, ts = append(vs, v...), append(ts, t...)
		}
		if _, tuple := t.(*types.Tuple); !tuple && !loosely(t) {
			if b, ok := t.Underlying().(*types.Basic); ok && types.Unalias(t) == t && named(t) == nil || ok && b.Kind() == types.UntypedNil {
				return nil, nil
			}
			return nil, []types.Type{t}
		}
		switch e := e.(type) {
		case *ast.Ident, *ast.SelectorExpr:
			if v, ok := object(info, e).(*types.Var); ok {
				return []*types.Var{v.Origin()}, nil
			}
		case *ast.IndexExpr:
			add(e.X)
		case *ast.SliceExpr:
			add(e.X)
		case *ast.StarExpr:
			add(e.X)
		case *ast.UnaryExpr:
			add(e.X)
		case *ast.TypeAssertExpr:
			add(e.X)
		case *ast.CompositeLit:
			for _, x := range e.Elts {
				if kv, ok := x.(*ast.KeyValueExpr); ok {
					add(kv.Key)
					x = kv.Value
				}
				add(x)
			}
		case *ast.CallExpr:
			if rs := results(e); rs != nil && rs.Len() > 0 {
				return []*types.Var{rs.At(0)}, nil
			}
			for _, x := range e.Args { // `append`, a conversion, or a library that gives back what it got
				if loosely(info.TypeOf(x)) || info.Types[e.Fun].IsType() || callee(e.Fun) != nil && callee(e.Fun).Name == "append" {
					add(x)
				}
			}
		}
		return vs, ts
	}
	type level struct {
		node ast.Node
		by   []string
		sig  *types.Signature
	}
	first := level{node, []string{a.r.name(owner)}, nil}
	if f, ok := owner.(*types.Func); ok {
		first.sig = f.Signature()
	}
	levels := []level{first}
	put := func(e ast.Expr, to *types.Var, end anyEnd) {
		if to != nil {
			if to = to.Origin(); !loosely(to.Type()) {
				return
			}
		}
		vs, ts := from(e)
		a.put(anySite{levels[len(levels)-1].by, e.Pos(), vs, ts, to, end})
	}
	// into gives the variable that an expression on the left side is a part of.
	var into func(e ast.Expr) *types.Var
	into = func(e ast.Expr) *types.Var {
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			if v, ok := info.Defs[x].(*types.Var); ok {
				return v
			}
			v, _ := info.Uses[x].(*types.Var)
			return v
		case *ast.SelectorExpr:
			v, _ := info.Uses[x.Sel].(*types.Var)
			return v
		case *ast.IndexExpr:
			return into(x.X)
		case *ast.StarExpr:
			return into(x.X)
		}
		return nil
	}
	assign := func(lhs, rhs []ast.Expr) {
		if len(lhs) == len(rhs) {
			for i, l := range lhs {
				put(rhs[i], into(l), anyEnd{})
			}
		} else if len(rhs) == 1 {
			c, ok := ast.Unparen(rhs[0]).(*ast.CallExpr)
			if !ok {
				put(rhs[0], into(lhs[0]), anyEnd{}) // `v, ok := m[k]`
				if x, ok := ast.Unparen(rhs[0]).(*ast.IndexExpr); ok {
					put(x.X, into(lhs[0]), anyEnd{})
				}
			} else if rs := results(c); rs != nil {
				for i := range min(rs.Len(), len(lhs)) {
					if v := into(lhs[i]); v != nil && loosely(rs.At(i).Type()) && loosely(v.Type()) {
						a.put(anySite{levels[len(levels)-1].by, c.Pos(), []*types.Var{rs.At(i)}, nil, v.Origin(), anyEnd{}})
					}
				}
			}
		}
	}
	if e, ok := node.(ast.Expr); ok {
		if v, ok := owner.(*types.Var); ok {
			put(e, v, anyEnd{})
		}
	}
	var stack []ast.Node
	ast.Inspect(node, func(x ast.Node) bool {
		if x == nil {
			if len(levels) > 1 && levels[len(levels)-1].node == stack[len(stack)-1] {
				levels = levels[:len(levels)-1]
			}
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, x)
		switch x := x.(type) {
		case *ast.FuncLit:
			sig, _ := info.TypeOf(x).(*types.Signature)
			by := append(append([]string{}, levels[len(levels)-1].by...), a.r.lits[x].name)
			levels = append(levels, level{x, by, sig})
		case *ast.AssignStmt:
			assign(x.Lhs, x.Rhs)
		case *ast.ValueSpec:
			var lhs []ast.Expr
			for _, n := range x.Names {
				lhs = append(lhs, n)
			}
			if len(x.Values) > 0 {
				assign(lhs, x.Values)
			}
		case *ast.RangeStmt:
			for _, l := range []ast.Expr{x.Key, x.Value} {
				if l != nil && loosely(info.TypeOf(x.X)) {
					put(x.X, into(l), anyEnd{})
				}
			}
		case *ast.ReturnStmt:
			if sig := levels[len(levels)-1].sig; sig != nil && len(x.Results) == sig.Results().Len() {
				for i, e := range x.Results {
					put(e, sig.Results().At(i), anyEnd{})
				}
			}
		case *ast.CompositeLit:
			st := structOf(info.TypeOf(x))
			for i, e := range x.Elts {
				if kv, ok := e.(*ast.KeyValueExpr); ok {
					if k, ok := kv.Key.(*ast.Ident); ok && st != nil {
						if f, ok := info.Uses[k].(*types.Var); ok {
							put(kv.Value, f, anyEnd{})
						}
					}
				} else if st != nil && i < st.NumFields() {
					put(e, st.Field(i), anyEnd{})
				}
			}
		case *ast.CallExpr:
			f := function(info, x.Fun)
			if f == nil || f.Pkg() == nil {
				break
			}
			ps := f.Origin().Signature().Params()
			_, inside := a.r.dirs[f.Pkg()]
			for i, e := range x.Args {
				if ps.Len() == 0 {
					break
				}
				to := ps.At(min(i, ps.Len()-1))
				if !loosely(to.Type()) {
					continue
				}
				if inside {
					put(e, to, anyEnd{})
					continue
				}
				end := anyEnd{who: f.Pkg().Path()}
				if p := f.Pkg().Path(); finders[p] != nil && findsIn(f) {
					end.finder = p
				}
				put(e, nil, end)
			}
		}
		return true
	})
}

// flowsOfAny finds what each `any` that a library gets can be.
func (l *library) flowsOfAny(link func(by []string, m *types.Func, at token.Pos, takes bool)) {
	r := l.v.r
	a := &anyFlow{r: r, next: map[*types.Var]map[*types.Var]bool{}, prev: map[*types.Var]map[*types.Var]bool{}, types: map[*types.Var]*typeutil.Map{},
		ends: map[*types.Var]map[anyEnd]bool{}, owner: map[*types.Var]string{}}
	r.each(func(p *packages.Package, node ast.Node, owner types.Object) {
		if _, inside := r.dirs[p.Types]; inside {
			if f, ok := owner.(*types.Func); ok {
				for v := range f.Signature().Params().Variables() {
					a.owner[v] = r.name(f)
				}
			}
			a.read(p, node, owner)
		}
	})
	a.methods()
	// A type goes on to each place after its own, and an end to each place before it.
	var todo []*types.Var
	for v := range a.types {
		todo = append(todo, v)
	}
	for len(todo) > 0 {
		v := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		for w := range a.next[v] {
			news := false
			for _, t := range a.has(v).Keys() {
				if a.has(w).At(t) == nil {
					a.has(w).Set(t, true)
					news = true
				}
			}
			if news {
				todo = append(todo, w)
			}
		}
	}
	for _, s := range a.sites {
		if s.to == nil {
			for _, v := range s.vars {
				if a.ends[v] == nil {
					a.ends[v] = map[anyEnd]bool{}
				}
				a.ends[v][s.end] = true
				todo = append(todo, v)
			}
		}
	}
	for len(todo) > 0 {
		v := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		for w := range a.prev[v] {
			news := false
			for e := range a.ends[v] {
				if a.ends[w] == nil {
					a.ends[w] = map[anyEnd]bool{}
				}
				news = news || !a.ends[w][e]
				a.ends[w][e] = true
			}
			if news {
				todo = append(todo, w)
			}
		}
	}
	who := map[string]string{}
	for _, p := range r.all {
		if p.Types != nil {
			who[p.PkgPath] = l.v.who(p.Types)
		}
	}
	type question struct {
		v *types.Var
		e anyEnd
	}
	known := map[question][]*types.Func{}
	methods := func(ts []types.Type, e anyEnd) (all []*types.Func) {
		seen := map[*types.Func]bool{}
		for _, t := range ts {
			ms := l.asAny(t, who[e.who])
			if e.finder != "" {
				ms = append(ms[:len(ms):len(ms)], l.finds(t, finders[e.finder])...)
			}
			for _, m := range ms {
				if !seen[m] {
					seen[m] = true
					all = append(all, m)
				}
			}
		}
		return all
	}
	for _, s := range a.sites {
		ends := map[anyEnd]bool{s.end: true}
		if s.to != nil {
			ends = a.ends[s.to]
		}
		if len(ends) == 0 {
			continue
		}
		handed, kept := a.roots(s.vars)
		for e := range ends {
			if e.finder != "" { // the place where it became `any` knows nothing of a template
				for _, m := range methods(s.is, e) {
					link(s.by, m, s.at, false)
				}
			}
			for i, vs := range [][]*types.Var{handed, kept} {
				for _, v := range vs {
					q := question{v, e}
					ms, ok := known[q]
					if !ok {
						ms = methods(a.has(v).Keys(), e)
						known[q] = ms
					}
					for _, m := range ms {
						link(s.by, m, s.at, i == 0)
					}
				}
			}
		}
	}
}

// roots goes back from local variables to parameters, and to what is kept elsewhere. What comes from a result has its links in that function.
func (a *anyFlow) roots(vs []*types.Var) (handed, kept []*types.Var) {
	seen := map[*types.Var]bool{}
	for todo := vs; len(todo) > 0; {
		v := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		if seen[v] {
			continue
		}
		seen[v] = true
		switch {
		case v.IsField() || v.Kind() == types.PackageVar:
			kept = append(kept, v)
		case a.owner[v] != "":
			handed = append(handed, v)
		case v.Kind() == types.LocalVar:
			for w := range a.prev[v] {
				todo = append(todo[:len(todo):len(todo)], w)
			}
		}
	}
	return handed, kept
}

// methods joins the parameters and results of a method of an interface with those of each method that it can be.
func (a *anyFlow) methods() {
	having := a.r.having()
	for m := range a.r.dynamic {
		it, ok := receiverType(m).Underlying().(*types.Interface)
		if !ok {
			continue
		}
		loose := false
		for _, l := range []*types.Tuple{m.Signature().Params(), m.Signature().Results()} {
			for v := range l.Variables() {
				loose = loose || loosely(v.Type())
			}
		}
		if !loose {
			continue
		}
		for p := range m.Signature().Params().Variables() {
			if a.owner[p] == "" {
				a.owner[p] = a.r.name(m)
			}
		}
		for _, c := range having[types.Id(m.Pkg(), m.Name())] {
			impl := method(c.t, c.set, it, m)
			if impl == nil {
				continue
			}
			f := impl.Origin().Signature()
			join := func(from, to *types.Tuple) {
				for i := range min(from.Len(), to.Len()) {
					if loosely(from.At(i).Type()) && loosely(to.At(i).Type()) {
						a.put(anySite{by: []string{a.r.name(m)}, at: m.Pos(), vars: []*types.Var{from.At(i)}, to: to.At(i)})
					}
				}
			}
			join(m.Signature().Params(), f.Params())
			join(f.Results(), m.Signature().Results())
		}
	}
}
