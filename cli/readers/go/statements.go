package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// declaration reads all that one declaration does with functions. `around` has the function or variable that it belongs to.
func (v *values) declaration(info *types.Info, node ast.Node, owner string, sig *types.Signature) {
	v.info = info
	type level struct {
		node ast.Node
		by   []string
		sig  *types.Signature
	}
	levels := []level{{node, []string{owner}, sig}}
	v.around = levels[0].by
	var stack []ast.Node
	ast.Inspect(node, func(x ast.Node) bool {
		if x == nil {
			top := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			if len(levels) > 1 && levels[len(levels)-1].node == top {
				levels = levels[:len(levels)-1]
				v.around = levels[len(levels)-1].by
			}
			return true
		}
		stack = append(stack, x)
		switch x := x.(type) {
		case *ast.FuncLit:
			s := v.literal(x)
			by := levels[len(levels)-1].by
			if s.name != owner {
				by = append(slices.Clone(by), s.name)
			}
			levels = append(levels, level{x, by, s.sig})
			v.about[s] = by
			v.around = by
		case *ast.BlockStmt:
			if s := v.lits[x]; s != nil { // see ranges
				top := levels[len(levels)-1]
				by := append(slices.Clone(top.by), s.name)
				levels = append(levels, level{x, by, top.sig}) // a return in it is one of the function around it
				v.about[s] = by
				v.around = by
			}
		case *ast.AssignStmt:
			v.assignment(x.Lhs, x.Rhs)
		case *ast.ValueSpec:
			var lhs []ast.Expr
			for _, n := range x.Names {
				lhs = append(lhs, n)
			}
			v.assignment(lhs, x.Values)
		case *ast.ReturnStmt:
			rs := levels[len(levels)-1].sig
			if rs == nil {
				break
			}
			if tuple, ok := v.typeOf(first(x.Results)).(*types.Tuple); ok {
				vals := v.many(x.Results[0], tuple.Len())
				for i := range min(tuple.Len(), rs.Results().Len()) {
					v.into(rs.Results().At(i), one(vals[i]), tuple.At(i).Type(), x.Pos())
				}
				break
			}
			for i, e := range x.Results {
				if i < rs.Results().Len() {
					v.into(rs.Results().At(i), v.of(e), v.typeOf(e), e.Pos())
				}
			}
		case *ast.SendStmt:
			if c, ok := v.typeOf(x.Chan).Underlying().(*types.Chan); ok {
				v.assignTo(v.of(x.Chan), c.Elem(), x.Value)
			}
		case *ast.CallExpr:
			v.call(x)
		case *ast.CompositeLit:
			v.composite(x)
		case *ast.SelectorExpr:
			if sel := v.info.Selections[x]; sel != nil && sel.Kind() == types.MethodVal {
				v.receiver(sel.Obj().(*types.Func), x)
			}
		case *ast.TypeAssertExpr:
			if x.Type != nil {
				v.shape(v.typeOf(x.Type))
			}
		case *ast.TypeSwitchStmt:
			for _, c := range x.Body.List {
				c := c.(*ast.CaseClause)
				for _, t := range c.List {
					v.shape(v.typeOf(t))
				}
				if o, ok := v.info.Implicits[c].(*types.Var); ok && len(c.List) == 1 && v.holds(o.Type()) {
					v.both(v.variable(o), v.hub("any", o.Type(), true), c.Pos())
				}
			}
		case *ast.RangeStmt:
			v.ranges(x)
		case *ast.Ident:
			if o, ok := v.info.Defs[x].(*types.Var); ok && o.Kind() == types.LocalVar && v.holds(o.Type()) {
				v.within[o] = fmt.Sprintf("%s(variable %s)", v.around[len(v.around)-1], o.Name())
			}
			if i, ok := v.info.Instances[x]; ok {
				v.instance(v.info.Uses[x], i.TypeArgs, x.Pos())
			}
		}
		return true
	})
}

func (v *values) into(o *types.Var, vals []*spot, src types.Type, at token.Pos) {
	if o.IsField() && o.Pkg() != nil && !v.read[o.Pkg()] {
		v.lib.becomes(o.Type(), src, o.Pkg(), at)
	}
	var s *spot
	if v.holds(o.Type()) {
		s = v.variable(o)
	}
	v.flows(s, o.Type(), vals, src, at)
}

func (v *values) assignTo(places []*spot, t types.Type, e ast.Expr) {
	if len(places) == 0 {
		v.flow(nil, t, e)
	}
	for _, p := range places {
		v.flow(p, t, e)
	}
}

func (v *values) assignment(lhs, rhs []ast.Expr) {
	switch {
	case len(rhs) == len(lhs):
		for i, l := range lhs {
			if s, ok := ast.Unparen(l).(*ast.SelectorExpr); ok && isNew(object(v.info, s)) {
				v.fillsPool(v.poolOf(s.X), rhs[i])
			}
			if x, ok := ast.Unparen(l).(*ast.IndexExpr); ok { // a key can be a function in an interface
				if m, ok := v.typeOf(x.X).Underlying().(*types.Map); ok {
					v.flow(nil, m.Key(), x.Index)
				}
			}
			v.assign(l, v.of(rhs[i]), v.typeOf(rhs[i]), rhs[i].Pos())
		}
	case len(rhs) == 1:
		vals := v.many(rhs[0], len(lhs))
		tuple, _ := v.typeOf(rhs[0]).(*types.Tuple)
		for i, l := range lhs {
			if tuple != nil && i < tuple.Len() {
				v.assign(l, one(vals[i]), tuple.At(i).Type(), rhs[0].Pos())
			} else if tuple == nil && i == 0 {
				v.assign(l, one(vals[0]), v.typeOf(rhs[0]), rhs[0].Pos())
			}
		}
	}
}

func (v *values) composite(l *ast.CompositeLit) {
	t := v.typeOf(l)
	if p, ok := t.Underlying().(*types.Pointer); ok {
		t = p.Elem()
	}
	st, ok := t.Underlying().(*types.Struct)
	if !ok {
		if !v.holds(t) { // the elements can go into an interface, or be of another struct type
			for _, e := range l.Elts {
				if kv, ok := e.(*ast.KeyValueExpr); ok {
					v.flow(nil, v.elem(l, true), kv.Key)
					e = kv.Value
				}
				v.flow(nil, v.elem(l, false), e)
			}
		}
		return
	}
	for i, e := range l.Elts {
		var f *types.Var
		if kv, ok := e.(*ast.KeyValueExpr); ok {
			if k, ok := kv.Key.(*ast.Ident); ok {
				f, _ = v.info.Uses[k].(*types.Var)
			}
			e = kv.Value
		} else if i < st.NumFields() {
			f = st.Field(i)
		}
		if f != nil {
			if isNew(f) {
				v.fillsPool(v.poolLits[l], e)
			}
			v.into(f, v.of(e), v.typeOf(e), e.Pos())
		}
	}
}

func (v *values) ranges(x *ast.RangeStmt) {
	t := v.typeOf(x.X)
	if sig := signature(t); sig != nil {
		// The loop calls it with its body as the argument.
		body := single(&spot{name: v.r.lits[x.Body].name, lit: x.Body})
		v.lits[x.Body] = body
		if sig.Params().Len() == 1 {
			body.sig = signature(sig.Params().At(0).Type())
		}
		arg := place("")
		v.written[arg] = true
		v.add(arg, body, x.Pos())
		k := &call{args: []*spot{arg}, vals: [][]*spot{{body}}, by: v.around, at: x.Pos(), done: map[*spot]bool{}}
		v.given = append(v.given, k)
		for _, s := range v.of(x.X) {
			v.called(s, k)
		}
		v.run(x.X)
		v.sites = append(v.sites, &site{info: v.info, by: v.around, fun: v.of(x.X), at: x.Pos()})
		for i, e := range []ast.Expr{x.Key, x.Value} {
			if e != nil && body.sig != nil && i < body.sig.Params().Len() {
				if p := body.sig.Params().At(i); v.holds(p.Type()) {
					for _, s := range v.of(x.X) { // code outside of the repository can take it out of what it was given
						v.add(v.variable(p), s, x.Pos())
					}
					v.assign(e, one(v.variable(p)), p.Type(), x.Pos())
				} else {
					v.assign(e, nil, p.Type(), x.Pos()) // it can become an interface there
				}
			}
		}
		return
	}
	vals := v.of(x.X)
	key, elem := types.Type(nil), types.Type(nil)
	u := t.Underlying()
	if p, ok := u.(*types.Pointer); ok {
		u = p.Elem().Underlying()
	}
	switch u := u.(type) {
	case *types.Map:
		key, elem = u.Key(), u.Elem()
	case *types.Chan:
		key = u.Elem()
	case interface{ Elem() types.Type }:
		elem = u.Elem()
	}
	if x.Key != nil && key != nil {
		v.assign(x.Key, vals, key, x.Pos())
	}
	if x.Value != nil && elem != nil {
		v.assign(x.Value, vals, elem, x.Pos())
	}
}
