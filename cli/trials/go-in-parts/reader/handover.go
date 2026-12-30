package main

import (
	"go/token"
	"go/types"
)

// becomes says that a value of type src is put where one of type t is expected. `giving` is the package outside of the
// repository that gets it, if one does.
func (l *library) becomes(t, src types.Type, giving *types.Package, at token.Pos) {
	it, ok := t.Underlying().(*types.Interface)
	if _, param := types.Unalias(t).(*types.TypeParam); !ok || param || len(l.v.around) == 0 {
		return
	}
	if _, ok := types.Unalias(src).(*types.Basic); ok {
		return // it has no methods
	}
	if l.messages[l.v.r.fset.PositionFor(at, false).Filename] {
		return
	}
	if len(l.hidden) > 0 {
		for _, p := range l.parts(src) {
			if l.hides(p, 0) {
				l.lose(l.v.around)
				break
			}
		}
	}
	if it.NumMethods() == 0 {
		who := ""
		if giving != nil {
			who = l.v.who(giving)
		}
		if s, ok := src.Underlying().(*types.Interface); ok && s.NumMethods() == 0 {
			if giving != nil {
				l.v.raw.any(l.v, src, who, at, true, false)
			}
			return
		}
		l.v.raw.any(l.v, src, who, at, giving != nil && ofAny(src), true)
		return
	}
	if giving == nil {
		// An interface of this repository is called here, and what is an interface already became one before.
		n := named(t)
		if types.IsInterface(src) || n != nil && !l.away(n) || n == nil && l.v.read[pathOf(it.Method(0).Pkg())] {
			return
		}
		if n != nil {
			giving = n.Obj().Pkg()
		}
	}
	set := types.NewMethodSet(src)
	for m := range it.Methods() {
		if s := set.Lookup(m.Pkg(), m.Name()); s != nil {
			l.v.embedded(s)
			if f := l.v.promoted(s); f != nil && l.v.outer(s.Obj().(*types.Func)) { // nobody reads the method, and it calls this
				l.v.uses = append(l.v.uses, use{l.v.around, l.v.variable(f), at})
			}
			if m := s.Obj().(*types.Func).Origin(); l.here(m) {
				l.v.raw.use(l.v, m, src, at)
			}
		}
	}
	who := l.v.who(giving)
	if giving == nil {
		who = "fmt" // of an error
	}
	l.v.raw.give(l.v, src, who, at)
}

func (l *library) lose(by []string) {
	for _, b := range by {
		l.lost[b] = true
	}
}
