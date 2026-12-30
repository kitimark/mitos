package main

import (
	"go/token"
	"go/types"
	"slices"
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
	if open(src) {
		l.wait(t, src, giving, at)
	}
	if len(l.hidden) > 0 {
		for _, p := range l.parts(src) {
			if l.hides(p, 0) {
				l.lose(l.v.around)
				break
			}
		}
	}
	if s, ok := src.Underlying().(*types.Interface); ok && giving != nil && s.NumMethods() > 0 && !isMessage(s) {
		who := []string{l.v.who(giving)}
		if n := named(t); n != nil && l.away(n) {
			who = append(who, l.v.who(n.Obj().Pkg()))
		}
		l.behind = append(l.behind, behind{l.v.around, s, who, at, l.takes})
	}
	if it.NumMethods() == 0 {
		who := ""
		if giving != nil {
			who = l.v.who(giving)
		}
		if s, ok := src.Underlying().(*types.Interface); ok && s.NumMethods() == 0 {
			if giving != nil {
				l.unknown = append(l.unknown, given{l.v.around, who, at})
			}
			return
		}
		if giving != nil && ofAny(src) {
			l.unknown = append(l.unknown, given{l.v.around, who, at})
		}
		l.loose[src] = true
		if giving != nil && giving.Path() == "reflect" {
			l.reflected[src] = true
		}
		for _, m := range l.asAny(src, who) {
			l.use(m, src, at)
		}
		return
	}
	if giving == nil {
		// An interface of this repository is called here, and what is an interface already became one before.
		n := named(t)
		if types.IsInterface(src) || n != nil && !l.away(n) || n == nil && l.v.read[it.Method(0).Pkg()] {
			return
		}
		if n != nil {
			giving = n.Obj().Pkg()
		}
	}
	set := types.NewMethodSet(src)
	name := ""
	if n := named(t); n != nil && n.Obj().Pkg() != nil {
		name = n.Obj().Pkg().Path() + "." + n.Obj().Name()
	}
	for m := range it.Methods() {
		if s := set.Lookup(m.Pkg(), m.Name()); s != nil {
			if f := s.Obj().(*types.Func).Origin(); name != "" && l.here(f) {
				if l.gotten[name] == nil {
					l.gotten[name] = map[*types.Func]bool{}
				}
				l.gotten[name][f] = true
			}
			l.v.embedded(s)
			if f := l.v.promoted(s); f != nil && l.v.outer(s.Obj().(*types.Func)) { // nobody reads the method, and it calls this
				l.v.uses = append(l.v.uses, use{l.v.around, l.v.variable(f), at})
			}
			l.use(s.Obj().(*types.Func).Origin(), src, at)
		}
	}
	who := l.v.who(giving)
	for _, f := range l.fits(src) {
		if f.who == who || giving == nil && f.who == "fmt" { // of an error
			l.use(f.m, src, at)
		}
	}
}

func (l *library) lose(by []string) {
	for _, b := range by {
		l.lost[b] = true
	}
}

// use says that code outside can call a method of a value that the code around here gives away.
func (l *library) use(m *types.Func, src types.Type, at token.Pos) {
	if !l.here(m) {
		return
	}
	if it, ok := receiverType(m).Underlying().(*types.Interface); ok {
		if s, ok := src.Underlying().(*types.Interface); ok {
			it = s // it can embed the interface of the method, and fewer types fit it
		}
		l.interfaces = append(l.interfaces, handed{l.v.around, it, m, at, named(receiverType(m)) == named(src), l.takes})
		return
	}
	l.link(l.v.around, m, at, l.takes)
}

func (l *library) link(by []string, m *types.Func, at token.Pos, takes bool) {
	if l.message(m) {
		return
	}
	if takes { // each caller has the link too
		for _, b := range by {
			l.v.r.emit(line{Rel: "takes", From: b, To: l.v.r.name(m), At: l.v.r.at(at)})
		}
		return
	}
	s := l.spots[m]
	if s == nil {
		s = single(&spot{name: l.v.r.name(m), fn: m, byLibrary: true})
		l.spots[m] = s
	}
	l.v.uses = append(l.v.uses, use{by, s, at})
}

// late links what needs all of the code. `fit` gives each method that a method of an interface can be.
func (l *library) late(fit func(*types.Interface, *types.Func) []*types.Func) {
	link := func(by []string, m *types.Func, at token.Pos, takes bool) {
		if types.IsInterface(receiverType(m)) {
			l.v.r.dynamic[m] = true
		}
		l.link(by, m, at, takes)
	}
	// callable gives what a call of m can be, if the value fits `it`.
	var callable func(it *types.Interface, m *types.Func, own bool, seen map[*types.Func]bool) []*types.Func
	callable = func(it *types.Interface, m *types.Func, own bool, seen map[*types.Func]bool) (all []*types.Func) {
		ms := fit(it, m)
		if own && !slices.ContainsFunc(ms, l.message) {
			return []*types.Func{m} // `can-be` leads on from there
		}
		for _, f := range ms {
			if i, ok := receiverType(f).Underlying().(*types.Interface); !ok {
				all = append(all, f)
			} else if !seen[f] { // a struct has it from an interface that it embeds
				seen[f] = true
				all = append(all, callable(i, f, true, seen)...)
			}
		}
		return all
	}
	type question struct {
		it  *types.Interface
		m   *types.Func
		own bool
	}
	asked := map[question][]*types.Func{}
	for _, h := range l.interfaces {
		q := question{h.it, h.m, h.own}
		ms, ok := asked[q]
		if !ok {
			ms = callable(h.it, h.m, h.own, map[*types.Func]bool{})
			asked[q] = ms
		}
		for _, m := range ms {
			link(h.by, m, h.at, h.takes)
		}
		if !h.own || len(ms) != 1 || ms[0] != h.m {
			l.lose(h.by) // a type of a broken package can fit too
		}
	}
	l.askedBehind(link)
	l.found(link)
	l.kept(link)
	l.flowsOfAny(link)
	if len(l.remade) > 0 {
		again := map[*types.Func]bool{}
		for t := range l.reflected {
			for _, m := range l.asAny(types.NewPointer(t), "") {
				again[m] = true
			}
		}
		for _, g := range l.remade {
			for m := range again {
				link(g.by, m, g.at, false)
			}
		}
	}
	of := map[string]map[*types.Func]bool{}
	for _, g := range l.unknown {
		l.lose(g.by) // a broken package can make another type an `any`
		if of[g.who] == nil {
			of[g.who] = map[*types.Func]bool{}
			if !slices.Contains(formats, g.who) { // these have their links where the value became `any`, and so has who asks for the same
				for t := range l.loose {
					for _, f := range l.fits(t) {
						if f.who == g.who && !f.plain {
							of[g.who][f.m] = true
						}
					}
				}
			}
		}
		for m := range of[g.who] {
			link(g.by, m, g.at, false)
		}
	}
}

// lostHoles says where links of this file can be missing because of packages that do not compile. The name of a method that
// a library calls does not have to be in the text of the code that gives the value away.
func (l *library) lostHoles(why string) {
	r := l.v.r
	theirs, words := set{"Error": true, "Unwrap": true, "Is": true, "As": true}, set{}
	for _, fs := range l.first {
		for _, f := range fs {
			for m := range f.it.Methods() {
				theirs[m.Name()] = true
			}
		}
	}
	for _, p := range r.pkgs {
		for _, o := range p.TypesInfo.Defs {
			if f, ok := o.(*types.Func); ok && f.Signature().Recv() != nil && theirs[f.Name()] {
				words[f.Name()] = true
			}
		}
	}
	for _, p := range l.v.broken {
		for w := range spelled(p) {
			if theirs[w] {
				words[w] = true
			}
		}
	}
	to := r.group("methods that a library can call in "+r.unit, nil, words)
	hole := func(rel, from string) {
		r.emit(line{Rel: rel, FromAmong: from, Among: to, Hole: why + ". So a method that only a library calls can be missing"})
	}
	var own, under []string
	known := true
	for _, p := range l.v.broken {
		own = append(own, r.folder(p)...)
		all, whole := r.reach(p)
		known = known && whole
		for _, q := range all {
			under = append(under, r.folder(q)...)
		}
	}
	if !known {
		under = nil
	}
	hole("uses", r.group("packages that do not compile in "+r.unit, own, nil))
	// The interface can be one that nothing else calls or gives away.
	hole("can-be", r.group("interfaces that a library can call for a broken package in "+r.unit, under, words))
	if len(l.lost) > 0 {
		names, in := set{}, []string{}
		for n := range l.lost {
			names[last(n)] = true
			in = append(in, folderOf(n))
		}
		hole("uses", r.group("code that gives a value to a library in "+r.unit, in, names))
	}
}
