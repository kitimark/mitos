package main

import (
	"go/token"
	"go/types"
)

func (v *values) pass(to, s *spot, t types.Type, at token.Pos) {
	v.add(to, s, at)
	if holder(t) {
		v.add(s, to, at)
	}
}

// foreign joins the parameters and results of a function with what the code of `who` was given. `callee` says that the
// function is part of that code.
func (v *values) foreign(who string, f *spot, sig *types.Signature, callee bool) {
	for i := range sig.Params().Len() {
		if p := sig.Params().At(i); v.holds(p.Type()) {
			if callee {
				v.add(v.hub(who, core(p.Type()), false), v.param(f, i), p.Pos())
			}
			if !callee || holder(p.Type()) {
				v.add(v.param(f, i), v.hub(who, core(p.Type()), true), p.Pos())
			}
		}
	}
	for i := range sig.Results().Len() {
		if p := sig.Results().At(i); v.holds(p.Type()) {
			if !callee || holder(p.Type()) {
				v.add(v.hub(who, core(p.Type()), false), v.variable(p), p.Pos())
			}
			if callee {
				v.add(v.variable(p), v.hub(who, core(p.Type()), true), p.Pos())
			}
		}
	}
}

// align joins the fields of two struct types when a value of one becomes a value of the other.
func (v *values) align(a, b types.Type, at token.Pos) {
	if a == nil || b == nil || a == b || v.aligned[[2]types.Type{a, b}] {
		return
	}
	if x, y := named(a), named(b); x != nil && y != nil && x.Obj() == y.Obj() {
		return
	}
	v.aligned[[2]types.Type{a, b}] = true
	switch x := a.Underlying().(type) {
	case *types.Struct:
		if y, ok := b.Underlying().(*types.Struct); ok && x != y && x.NumFields() == y.NumFields() {
			for i := range x.NumFields() {
				f, g := x.Field(i), y.Field(i)
				if v.holds(f.Type()) && v.holds(g.Type()) {
					v.both(v.variable(f), v.variable(g), at)
				} else {
					v.align(f.Type(), g.Type(), at)
				}
			}
		}
	case interface{ Elem() types.Type }: // a pointer, a slice, an array, a map or a channel
		if y, ok := b.Underlying().(interface{ Elem() types.Type }); ok {
			v.align(x.Elem(), y.Elem(), at)
		}
	}
}
