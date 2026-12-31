package main

import (
	"go/ast"
	"go/constant"
	"go/types"
	"slices"
)

func named(t types.Type) *types.Named {
	if p, ok := types.Unalias(t).(*types.Pointer); ok {
		t = p.Elem()
	}
	n, _ := types.Unalias(t).(*types.Named)
	return n
}

// function gives the function that a call names, if it names one.
func function(info *types.Info, e ast.Expr) *types.Func {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		f, _ := info.Uses[e].(*types.Func)
		return f
	case *ast.SelectorExpr:
		f, _ := info.Uses[e.Sel].(*types.Func)
		return f
	case *ast.IndexExpr:
		return function(info, e.X)
	case *ast.IndexListExpr:
		return function(info, e.X)
	}
	return nil
}

func text(info *types.Info, e ast.Expr) (string, bool) {
	if v := info.Types[e].Value; v != nil && v.Kind() == constant.String {
		return constant.StringVal(v), true
	}
	return "", false
}

// method gives the method of t that a call of m can reach, or nil if t is no such interface. set has the methods of *t.
func method(t types.Type, set *types.MethodSet, it *types.Interface, m *types.Func) *types.Func {
	sel := set.Lookup(m.Pkg(), m.Name())
	if sel == nil {
		return nil
	}
	recv, n := named(receiverType(m)), named(t)
	if n != nil && n.TypeParams().Len() > 0 || recv != nil && recv.TypeParams().Len() > 0 && (recv.TypeArgs().Len() == 0 || open(recv)) || vague(it) {
		// Before it is known what the parameters are, each can be any type.
		for i := range it.NumMethods() {
			if s := set.Lookup(it.Method(i).Pkg(), it.Method(i).Name()); s == nil || !fits(s.Obj().Type(), it.Method(i).Type()) {
				return nil
			}
		}
	} else if !types.Implements(types.NewPointer(t), it) && (it.IsMethodSet() || !types.Implements(t, it)) {
		return nil // a constraint such as `interface{ ~int; Get() }` has T and not *T
	}
	f, _ := sel.Obj().(*types.Func)
	return f
}

// vague says that the types of a constraint depend on a type parameter, as in `interface{ *T; Set() }`.
func vague(it *types.Interface) bool {
	for t := range it.EmbeddedTypes() {
		switch t := t.(type) {
		case *types.Union:
			for x := range t.Terms() {
				if open(x.Type()) {
					return true
				}
			}
		default:
			if open(t) {
				return true
			}
		}
	}
	return false
}

func fields(l *ast.CompositeLit) map[string]ast.Expr {
	m := map[string]ast.Expr{}
	for _, e := range l.Elts {
		if kv, ok := e.(*ast.KeyValueExpr); ok {
			if k, ok := kv.Key.(*ast.Ident); ok {
				m[k.Name] = kv.Value
			}
		}
	}
	return m
}

func isFunc(o types.Object, pkg string, names ...string) bool {
	f, ok := o.(*types.Func)
	return ok && f != nil && f.Pkg() != nil && f.Pkg().Path() == pkg && slices.Contains(names, f.Name())
}

// isType says whether t, or what it points to, is this type of a package.
func isType(t types.Type, pkg, name string) bool {
	if t == nil {
		return false
	}
	n := named(t)
	return n != nil && n.Obj().Name() == name && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == pkg
}

// callee gives the name of the function in a call.
func callee(e ast.Expr) *ast.Ident {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		return e
	case *ast.SelectorExpr:
		return e.Sel
	case *ast.IndexExpr:
		return callee(e.X)
	case *ast.IndexListExpr:
		return callee(e.X)
	}
	return nil
}

// fieldIn gives the value of a field in a literal of a struct, or nil.
func fieldIn(info *types.Info, l *ast.CompositeLit, name string) ast.Expr {
	if v, ok := fields(l)[name]; ok {
		return v
	}
	if st := structOf(info.TypeOf(l)); st != nil {
		for i, e := range l.Elts {
			if _, ok := e.(*ast.KeyValueExpr); !ok && i < st.NumFields() && st.Field(i).Name() == name {
				return e
			}
		}
	}
	return nil
}

func structOf(t types.Type) *types.Struct {
	if t == nil {
		return nil
	}
	if p, ok := t.Underlying().(*types.Pointer); ok { // `[]*T{{…}}`
		t = p.Elem()
	}
	st, _ := t.Underlying().(*types.Struct)
	return st
}

func isText(t types.Type) bool {
	if t == nil { // of code that does not compile
		return false
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsString != 0
}

// signature gives the type of a function that is called. That of a type parameter is in its constraint.
func signature(t types.Type) *types.Signature {
	if t == nil {
		return nil
	}
	u := t.Underlying()
	if i, ok := u.(*types.Interface); ok {
		for e := range i.EmbeddedTypes() {
			if x, ok := e.(*types.Union); ok && x.Len() > 0 {
				e = x.Term(0).Type()
			}
			if s := signature(e); s != nil {
				return s
			}
		}
	}
	s, _ := u.(*types.Signature)
	return s
}

func receiverType(f *types.Func) types.Type {
	if recv := f.Signature().Recv(); recv != nil {
		return recv.Type()
	}
	return types.Typ[types.Invalid]
}

func first(es []ast.Expr) ast.Expr {
	if len(es) == 0 {
		return nil
	}
	return es[0]
}

// scope gives the package that the name of a method belongs to, which matters only if it is not exported.
func scope(f *types.Func) string {
	if f.Exported() || f.Pkg() == nil {
		return ""
	}
	return f.Pkg().Path()
}
