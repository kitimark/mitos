package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

// held knows each value that a variable can have, if the variable can name an operation: a client of version 1, a
// `connect.Spec`, a function that gives one, or a parameter with a part of a path.
type held struct {
	values map[*types.Var][]value
	// The function of each parameter, and the functions that are used without a call. Those get values that nobody sees.
	params map[*types.Var]*types.Func
	stored map[*types.Func]bool
	hidden func(*types.Var) bool // code that is not read can give it a value
}

// value is nil if it is not known.
type value struct {
	info *types.Info
	expr ast.Expr
}

func (h *held) give(info *types.Info, to types.Object, e ast.Expr) {
	v, ok := to.(*types.Var)
	if !ok || v == nil || e != nil && info.Types[e].IsNil() {
		return
	}
	t := v.Type()
	if f, ok := t.Underlying().(*types.Signature); ok && f.Params().Len() == 0 && f.Results().Len() == 1 {
		t = f.Results().At(0).Type()
	}
	if isType(t, connect, "Client") || isType(t, connect2, "Spec") || isText(t) && h.params[v] != nil {
		h.values[v.Origin()] = append(h.values[v.Origin()], value{info, e})
	}
}

func (r *reader) held() *held {
	h := &held{map[*types.Var][]value{}, map[*types.Var]*types.Func{}, map[*types.Func]bool{}, r.hiddenValues()}
	r.each(func(_ *packages.Package, _ ast.Node, owner types.Object) {
		if f, ok := owner.(*types.Func); ok {
			for v := range f.Signature().Params().Variables() {
				h.params[v] = f
			}
		}
	})
	r.each(func(p *packages.Package, node ast.Node, owner types.Object) {
		info := p.TypesInfo
		called := map[*ast.Ident]bool{}
		variable := func(e ast.Expr) types.Object {
			if id, ok := e.(*ast.Ident); ok && info.Defs[id] != nil {
				return info.Defs[id]
			}
			if star, ok := ast.Unparen(e).(*ast.StarExpr); ok {
				e = star.X
			}
			// A change of `x.Procedure` is one of x.
			if s, ok := ast.Unparen(e).(*ast.SelectorExpr); ok && isType(info.TypeOf(s.X), connect2, "Spec") {
				h.give(info, object(info, s.X), nil)
			}
			return object(info, e)
		}
		if e, ok := node.(ast.Expr); ok {
			h.give(info, owner, e)
		}
		ast.Inspect(node, func(x ast.Node) bool {
			switch x := x.(type) {
			case *ast.AssignStmt:
				for i, e := range x.Lhs {
					if len(x.Lhs) == len(x.Rhs) && (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) {
						h.give(info, variable(e), x.Rhs[i])
					} else {
						h.give(info, variable(e), nil)
					}
				}
			case *ast.ValueSpec:
				for i, n := range x.Names {
					if len(x.Values) == len(x.Names) {
						h.give(info, info.Defs[n], x.Values[i])
					} else if len(x.Values) > 0 {
						h.give(info, info.Defs[n], nil)
					}
				}
			case *ast.RangeStmt:
				for _, e := range []ast.Expr{x.Key, x.Value} {
					if e != nil {
						h.give(info, variable(e), nil)
					}
				}
			case *ast.UnaryExpr:
				if x.Op == token.AND { // then it can be changed from anywhere
					h.give(info, object(info, x.X), nil)
				}
			case *ast.CompositeLit:
				st := structOf(info.TypeOf(x))
				for i, e := range x.Elts {
					if kv, ok := e.(*ast.KeyValueExpr); ok {
						if k, ok := kv.Key.(*ast.Ident); ok {
							h.give(info, info.Uses[k], kv.Value)
						}
					} else if st != nil && i < st.NumFields() {
						h.give(info, st.Field(i), e)
					}
				}
			case *ast.CallExpr:
				if f := function(info, x.Fun); f != nil {
					called[callee(x.Fun)] = true
					ps := f.Origin().Signature().Params()
					for i := range ps.Len() {
						if len(x.Args) == ps.Len() && !f.Signature().Variadic() || i < ps.Len()-1 && len(x.Args) >= ps.Len()-1 && len(x.Args) != 1 {
							h.give(info, ps.At(i), x.Args[i])
						} else {
							h.give(info, ps.At(i), nil)
						}
					}
				}
			case *ast.Ident:
				if f, ok := info.Uses[x].(*types.Func); ok && !called[x] {
					h.stored[f.Origin()] = true
				}
			}
			return true
		})
	})
	return h
}

// hiddenValues says which variables a package that is not read whole can change.
func (r *reader) hiddenValues() func(*types.Var) bool {
	below := map[*types.Package]bool{}
	for p := range r.broken {
		all, _ := r.reach(p)
		for _, q := range all {
			below[q.Types] = true
		}
	}
	own := map[*types.Package]bool{}
	for p := range r.broken {
		own[p.Types] = true
	}
	return func(v *types.Var) bool { return own[v.Pkg()] || v.Exported() && below[v.Pkg()] }
}

// all gives the values of a variable, with one that is not known if there can be more.
func (h *held) all(v *types.Var) []value {
	v = v.Origin()
	vs := h.values[v]
	switch f := h.params[v]; {
	case f != nil && (f.Exported() || f.Signature().Recv() != nil || h.stored[f]), h.hidden(v), len(vs) == 0,
		f == nil && !v.IsField() && v.Kind() != types.LocalVar && v.Kind() != types.PackageVar:
		return append(slices.Clone(vs), value{})
	}
	return vs
}

// part is the text at the end of a value, and whether it is all of it.
type part struct {
	text  string
	whole bool
}

func (h *held) parts(info *types.Info, e ast.Expr, seen map[*types.Var]bool) []part {
	if e == nil {
		return []part{{}}
	}
	if t, ok := text(info, e); ok {
		return []part{{t, true}}
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.BinaryExpr:
		if x.Op != token.ADD {
			break
		}
		var all []part
		for _, b := range h.parts(info, x.Y, seen) {
			if !b.whole {
				all = append(all, b)
				continue
			}
			for _, a := range h.parts(info, x.X, seen) {
				all = append(all, part{a.text + b.text, a.whole})
			}
		}
		return all
	case *ast.Ident:
		if v, ok := info.Uses[x].(*types.Var); ok && h.params[v] != nil && !seen[v] {
			seen[v] = true
			defer delete(seen, v)
			var all []part
			for _, one := range h.all(v) {
				all = append(all, h.parts(one.info, one.expr, seen)...)
			}
			return all
		}
	}
	return []part{{}}
}

// paths gives the operations at the end of a URL or a path. What comes before them can be unknown.
func (h *held) paths(info *types.Info, e ast.Expr) []operation {
	var all []operation
	for _, p := range h.parts(info, e, map[*types.Var]bool{}) {
		s := strings.Split(p.text, "/")
		n := len(s)
		switch {
		case n < 2 || s[n-1] == "" || strings.ContainsAny(p.text, "?#"):
			all = append(all, operation{})
		case s[n-2] != "" && (n > 2 || p.whole):
			all = append(all, operation{name: s[n-2] + "/" + s[n-1]})
		default:
			all = append(all, operation{last: last(s[n-1])})
		}
	}
	return all
}

// operations gives those that a client or a `connect.Spec` can be for.
func (h *held) operations(info *types.Info, e ast.Expr, seen map[*types.Var]bool) []operation {
	of := func(o types.Object) []operation {
		v, ok := o.(*types.Var)
		if !ok {
			return []operation{{}}
		}
		if v = v.Origin(); seen[v] {
			return nil // it is one of the values that are looked at already
		}
		seen[v] = true
		var all []operation
		for _, one := range h.all(v) {
			all = append(all, h.operations(one.info, one.expr, seen)...)
		}
		return all
	}
	if e == nil {
		return []operation{{}}
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.CallExpr:
		f := function(info, x.Fun)
		switch {
		case isFunc(f, connect, "NewClient") && len(x.Args) >= 2:
			return h.paths(info, x.Args[1])
		case isFunc(f, "sync", "OnceValue") && len(x.Args) == 1:
			return h.operations(info, x.Args[0], seen)
		case f == nil && len(x.Args) == 0:
			return of(object(info, x.Fun))
		}
	case *ast.FuncLit:
		if len(x.Body.List) == 1 {
			if back, ok := x.Body.List[0].(*ast.ReturnStmt); ok && len(back.Results) == 1 {
				return h.operations(info, back.Results[0], seen)
			}
		}
	case *ast.CompositeLit:
		if isType(info.TypeOf(x), connect2, "Spec") {
			return h.paths(info, fieldIn(info, x, "Procedure"))
		}
	case *ast.Ident, *ast.SelectorExpr:
		return of(object(info, x.(ast.Expr)))
	}
	return []operation{{}}
}
