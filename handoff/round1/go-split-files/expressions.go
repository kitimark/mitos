package main

import (
	"go/ast"
	"go/token"
	"go/types"
)

// of gives what an expression can be, as places and functions. What holds no function is nothing.
func (v *values) of(e ast.Expr) []*spot {
	e = ast.Unparen(e)
	if !v.holds(v.typeOf(e)) {
		return nil
	}
	switch e := e.(type) {
	case *ast.Ident:
		o := v.info.Uses[e]
		if o == nil {
			o = v.info.Defs[e]
		}
		switch o := o.(type) {
		case *types.Func:
			return []*spot{v.function(o, false)}
		case *types.Var:
			return []*spot{v.variable(o)}
		}
	case *ast.SelectorExpr:
		sel := v.info.Selections[e]
		if sel == nil { // a name of a package
			return v.of(e.Sel)
		}
		switch o := sel.Obj().(type) {
		case *types.Var:
			return []*spot{v.variable(o)}
		case *types.Func:
			if sel.Kind() == types.MethodVal {
				v.receiver(o, e)
				if len(v.r.sent[e]) > 0 {
					return []*spot{v.client(o, e)}
				}
			}
			return []*spot{v.function(o, sel.Kind() == types.MethodExpr)}
		}
	case *ast.IndexExpr:
		return v.of(e.X)
	case *ast.IndexListExpr:
		return v.of(e.X)
	case *ast.SliceExpr:
		return v.of(e.X)
	case *ast.StarExpr:
		return v.of(e.X)
	case *ast.UnaryExpr:
		return v.of(e.X)
	case *ast.TypeAssertExpr:
		if e.Type != nil {
			return []*spot{v.hub("any", v.typeOf(e.Type), true)}
		}
	case *ast.FuncLit:
		return []*spot{v.literal(e)}
	case *ast.CompositeLit:
		if s := v.made[e]; s != nil {
			return []*spot{s}
		}
		s := place("")
		v.made[e] = s
		for _, x := range e.Elts {
			if kv, ok := x.(*ast.KeyValueExpr); ok {
				v.flow(s, v.elem(e, true), kv.Key)
				x = kv.Value
			}
			v.flow(s, v.elem(e, false), x)
		}
		return []*spot{s}
	case *ast.CallExpr:
		if rs := v.call(e); len(rs) > 0 && rs[0] != nil {
			return rs[:1]
		}
	}
	return nil
}

func (v *values) elem(l *ast.CompositeLit, key bool) types.Type {
	t := v.typeOf(l).Underlying()
	if p, ok := t.(*types.Pointer); ok {
		t = p.Elem().Underlying()
	}
	switch t := t.(type) {
	case *types.Map:
		if key {
			return t.Key()
		}
		return t.Elem()
	case interface{ Elem() types.Type }:
		if !key {
			return t.Elem()
		}
	}
	return nil
}

// receiver passes the value on which a method is called, if it is a function itself.
func (v *values) receiver(f *types.Func, e *ast.SelectorExpr) {
	if recv := f.Origin().Signature().Recv(); recv != nil && v.holds(recv.Type()) && !types.IsInterface(recv.Type()) {
		v.flow(v.variable(recv), recv.Type(), e.X)
		if v.outer(f) {
			v.run(e.X)
		}
	}
}

// flow says that the value of an expression goes into a place for values of type t.
func (v *values) flow(to *spot, t types.Type, e ast.Expr) {
	v.flows(to, t, v.of(e), v.typeOf(e), e.Pos())
}

func (v *values) flows(to *spot, t types.Type, vals []*spot, src types.Type, at token.Pos) {
	if t == nil || src == nil {
		return
	}
	v.lib.becomes(t, src, nil, at)
	_, param := types.Unalias(t).(*types.TypeParam)
	if types.IsInterface(t) && !param {
		if !v.holds(src) {
			return
		}
		to = v.hub("any", src, false)
	}
	if !v.holds(src) {
		v.align(t, src, at)
		return
	}
	for _, s := range vals {
		v.pass(to, s, src, at)
	}
}

// assign says that the value of an expression is put where another expression points to.
func (v *values) assign(to ast.Expr, vals []*spot, src types.Type, at token.Pos) {
	t := v.typeOf(to)
	if id, ok := to.(*ast.Ident); ok && id.Name == "_" {
		return
	}
	places := v.of(to)
	if len(places) == 0 {
		v.flows(nil, t, vals, src, at)
	}
	for _, p := range places {
		v.flows(p, t, vals, src, at)
	}
}

// run says that the code around here calls what an expression can be.
func (v *values) run(e ast.Expr) {
	for _, s := range v.of(e) {
		v.uses = append(v.uses, use{v.around, s, e.Pos()})
	}
}

func (v *values) hole(at token.Pos, why string) {
	s := single(&spot{unknown: v.r.at(at) + " " + why})
	v.uses = append(v.uses, use{v.around, s, at})
}

func (v *values) convert(c *ast.CallExpr, t types.Type) []*spot {
	if len(c.Args) != 1 {
		return nil
	}
	src := v.typeOf(c.Args[0])
	if b, ok := src.Underlying().(*types.Basic); ok && b.Kind() == types.UnsafePointer && v.holds(t) {
		v.results[c] = []*spot{single(&spot{unknown: v.r.at(c.Pos()) + " makes a function of an unsafe pointer"})}
		return v.results[c]
	}
	if b, ok := src.Underlying().(*types.Basic); ok && b.Kind() == types.UnsafePointer {
		if p, ok := t.Underlying().(*types.Pointer); ok {
			if st, ok := p.Elem().Underlying().(*types.Struct); ok {
				for f := range st.Fields() {
					if v.holds(f.Type()) {
						v.add(v.variable(f), single(&spot{unknown: v.r.at(c.Pos()) + " makes a struct of an unsafe pointer"}), c.Pos())
					}
				}
			}
		}
	}
	v.results[c] = v.of(c.Args[0])
	v.flow(nil, t, c.Args[0])
	return v.results[c]
}

func (v *values) builtin(c *ast.CallExpr, fun ast.Expr) []*spot {
	name := ""
	switch f := fun.(type) {
	case *ast.Ident:
		name = f.Name
	case *ast.SelectorExpr:
		name = f.Sel.Name
	}
	if len(c.Args) == 0 || name == "copy" && len(c.Args) != 2 {
		return nil // it does not compile
	}
	switch name {
	case "append":
		t := v.typeOf(c)
		s := place("")
		v.results[c] = []*spot{s}
		v.flow(s, t, c.Args[0])
		var elem types.Type
		if l, ok := t.Underlying().(interface{ Elem() types.Type }); ok {
			elem = l.Elem()
		}
		for _, a := range c.Args[1:] {
			if c.Ellipsis.IsValid() {
				v.flow(s, t, a)
			} else {
				v.flow(s, elem, a)
			}
		}
	case "copy":
		v.assign(c.Args[0], v.of(c.Args[1]), v.typeOf(c.Args[1]), c.Pos())
	}
	return v.results[c]
}

// many gives each value of an expression that has more than one.
func (v *values) many(e ast.Expr, n int) []*spot {
	out := make([]*spot, n)
	if c, ok := ast.Unparen(e).(*ast.CallExpr); ok {
		copy(out, v.call(c))
	} else if n > 0 { // `v, ok := m[k]`
		s := place("")
		if tuple, ok := v.typeOf(e).(*types.Tuple); ok {
			for _, x := range v.ofFirst(e) {
				v.pass(s, x, tuple.At(0).Type(), e.Pos())
			}
		}
		out[0] = s
	}
	return out
}

// ofFirst is `of` for an expression whose type is a pair, as in `f, ok := m[k]`.
func (v *values) ofFirst(e ast.Expr) []*spot {
	switch e := ast.Unparen(e).(type) {
	case *ast.IndexExpr:
		return v.of(e.X)
	case *ast.UnaryExpr:
		return v.of(e.X)
	case *ast.TypeAssertExpr:
		if t := v.typeOf(e.Type); v.holds(t) {
			return []*spot{v.hub("any", t, true)}
		}
	}
	return nil
}
