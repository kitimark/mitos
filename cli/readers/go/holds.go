package main

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/types/typeutil"
)

func holder(t types.Type) bool { // a slice, a map, a channel or a pointer, so that two variables can share it
	switch t := t.Underlying().(type) {
	case *types.Array:
		return holder(t.Elem())
	case *types.Slice, *types.Map, *types.Chan, *types.Pointer:
		return true
	case *types.Interface:
		return true // a type parameter
	}
	return false
}

// holds says that a value of the type is a function, or a slice, map, channel or pointer that leads to some.
func (v *values) holds(t types.Type) bool {
	if t == nil {
		return false
	}
	if b, ok := v.holding.At(t).(bool); ok {
		return b
	}
	v.holding.Set(t, false)
	is := false
	if p, ok := types.Unalias(t).(*types.TypeParam); ok {
		is = v.full[p]
	} else {
		switch t := t.Underlying().(type) {
		case *types.Signature:
			is = true
		case *types.Slice:
			is = v.holds(t.Elem())
		case *types.Array:
			is = v.holds(t.Elem())
		case *types.Pointer:
			is = v.holds(t.Elem())
		case *types.Chan:
			is = v.holds(t.Elem())
		case *types.Map:
			is = v.holds(t.Elem()) || v.holds(t.Key())
		}
	}
	v.holding.Set(t, is)
	return is
}

// instances finds the type parameters that stand for a function in some use of the generic code.
func (v *values) instances() {
	is := map[*types.TypeParam][]types.Type{}
	seen := map[*types.Named]bool{}
	for _, p := range v.r.pkgs {
		for id, i := range p.TypesInfo.Instances {
			var params *types.TypeParamList
			if n, ok := types.Unalias(i.Type).(*types.Named); ok {
				n = n.Origin()
				params = n.TypeParams()
				if !seen[n] { // each method has type parameters of its own
					seen[n] = true
					for m := range n.Methods() {
						for i, p := range slices.Collect(m.Signature().RecvTypeParams().TypeParams()) {
							is[p] = append(is[p], params.At(i))
						}
					}
				}
			} else if f, ok := p.TypesInfo.Uses[id].(*types.Func); ok {
				params = f.Origin().Signature().TypeParams()
			}
			for j := range min(params.Len(), i.TypeArgs.Len()) {
				is[params.At(j)] = append(is[params.At(j)], i.TypeArgs.At(j))
			}
		}
	}
	for news := true; news; {
		news = false
		v.holding = typeutil.Map{}
		for p, as := range is {
			if !v.full[p] && slices.ContainsFunc(as, v.holds) {
				v.full[p], news = true, true
			}
		}
	}
	v.holding = typeutil.Map{}
}

// core gives the type of the functions that a value leads to.
func core(t types.Type) types.Type {
	for range 20 {
		if p, ok := types.Unalias(t).(*types.TypeParam); ok {
			return p
		}
		switch u := t.Underlying().(type) {
		case *types.Slice:
			t = u.Elem()
		case *types.Array:
			t = u.Elem()
		case *types.Pointer:
			t = u.Elem()
		case *types.Chan:
			t = u.Elem()
		case *types.Map:
			t = u.Elem()
		default:
			return u
		}
	}
	return t
}

// open says that a type depends on a type parameter, so that it can be any type here.
func open(t types.Type) bool {
	switch t := types.Unalias(t).(type) {
	case *types.TypeParam:
		return true
	case *types.Named:
		for a := range t.TypeArgs().Types() {
			if open(a) {
				return true
			}
		}
	case *types.Slice:
		return open(t.Elem())
	case *types.Array:
		return open(t.Elem())
	case *types.Pointer:
		return open(t.Elem())
	case *types.Chan:
		return open(t.Elem())
	case *types.Map:
		return open(t.Elem()) || open(t.Key())
	case *types.Struct:
		for f := range t.Fields() {
			if open(f.Type()) {
				return true
			}
		}
	case *types.Interface:
		for m := range t.ExplicitMethods() {
			if open(m.Type()) {
				return true
			}
		}
	case *types.Signature:
		for p := range t.Params().Variables() {
			if open(p.Type()) {
				return true
			}
		}
		for p := range t.Results().Variables() {
			if open(p.Type()) {
				return true
			}
		}
	}
	return false
}

// fits says that two types can be the same one, whatever their type parameters are.
func fits(a, b types.Type) bool {
	a, b = types.Unalias(a), types.Unalias(b)
	if _, ok := a.(*types.TypeParam); ok {
		return true
	}
	if _, ok := b.(*types.TypeParam); ok {
		return true
	}
	all := func(a, b *types.Tuple) bool {
		for i := range min(a.Len(), b.Len()) {
			if !fits(a.At(i).Type(), b.At(i).Type()) {
				return false
			}
		}
		return a.Len() == b.Len()
	}
	switch a := a.(type) {
	case *types.Named:
		b, ok := b.(*types.Named)
		if !ok || a.Obj() != b.Obj() {
			return false
		}
		for i := range min(a.TypeArgs().Len(), b.TypeArgs().Len()) {
			if !fits(a.TypeArgs().At(i), b.TypeArgs().At(i)) {
				return false
			}
		}
		return true
	case *types.Signature:
		b, ok := b.(*types.Signature)
		return ok && a.Variadic() == b.Variadic() && all(a.Params(), b.Params()) && all(a.Results(), b.Results())
	case *types.Map:
		b, ok := b.(*types.Map)
		return ok && fits(a.Key(), b.Key()) && fits(a.Elem(), b.Elem())
	case *types.Slice:
		b, ok := b.(*types.Slice)
		return ok && fits(a.Elem(), b.Elem())
	case *types.Pointer:
		b, ok := b.(*types.Pointer)
		return ok && fits(a.Elem(), b.Elem())
	case *types.Chan:
		b, ok := b.(*types.Chan)
		return ok && fits(a.Elem(), b.Elem())
	case *types.Array:
		b, ok := b.(*types.Array)
		return ok && a.Len() == b.Len() && fits(a.Elem(), b.Elem())
	case *types.Struct, *types.Interface: // one that is written out and has a type parameter is too rare to look into
		return types.Identical(a, b) || open(a) || open(b)
	}
	return types.Identical(a, b)
}

func (v *values) typeName(t types.Type) string {
	if s, ok := types.Unalias(t).(*types.Signature); ok { // two types that differ in the names of their parameters are one
		bare := func(l *types.Tuple) *types.Tuple {
			var vs []*types.Var
			for p := range l.Variables() {
				vs = append(vs, types.NewParam(token.NoPos, nil, "", p.Type()))
			}
			return types.NewTuple(vs...)
		}
		t = types.NewSignatureType(nil, nil, nil, bare(s.Params()), bare(s.Results()), s.Variadic())
	}
	return types.TypeString(t, func(p *types.Package) string {
		if d, ok := v.r.dirs[p]; ok {
			return d
		}
		return p.Path()
	})
}
