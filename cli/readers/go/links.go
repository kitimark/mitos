package main

import (
	"cmp"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// links prints each place that some code runs, and what it can be.
func (v *values) links() {
	takes := v.onlyCalled()
	seen := map[*spot]bool{}
	var todo []*spot
	// through gives each function and named place that is put into one, over those that have no name.
	through := func(s *spot, each func(*spot, token.Pos)) {
		old := map[*spot]bool{s: true}
		var walk func(*spot, token.Pos)
		walk = func(s *spot, at token.Pos) {
			// The way that comes first gives the place, so it has to be the same one in each run.
			slices.SortFunc(s.in, func(a, b from) int {
				if v.r.before(a.at, b.at) {
					return -1
				} else if v.r.before(b.at, a.at) {
					return 1
				}
				return strings.Compare(a.s.name, b.s.name)
			})
			for _, f := range s.in {
				if old[f.s] || v.empty(f.s) {
					continue
				}
				old[f.s] = true
				p := at
				if !p.IsValid() {
					p = f.at
				}
				if f.s.name != "" || f.s.unknown != "" {
					each(f.s, p)
				} else {
					walk(f.s, p)
				}
			}
		}
		walk(s, token.NoPos)
	}
	var parts []string                                                        // code whose uses are to be printed
	from := map[string]map[string]bool{"uses": {}, "can-be": {}, "takes": {}} // where a link of code that does not compile can be missing
	print := func(rel, by string, to *spot, at token.Pos) {
		if takes[to] && rel == "uses" {
			rel = "takes"
		}
		if to == v.lost {
			from[rel][by] = true
			return
		}
		if to.unknown != "" {
			v.r.emit(line{Rel: rel, From: by, Hole: to.unknown, Among: cmp.Or(to.among, storable)})
			return
		}
		if by != to.name {
			where := ""
			if at.IsValid() {
				where = v.r.at(at)
			}
			v.r.emit(line{Rel: rel, From: by, To: to.name, At: where})
		}
		for _, l := range to.sent {
			l.From = to.name
			v.r.emit(l)
		}
		if to.sent != nil {
			v.r.emit(line{Rel: "uses", From: to.name, To: v.r.name(to.fn), At: v.r.at(at)})
		}
		if to.lit != nil && v.r.keep(to.lit) {
			parts = append(parts, to.name)
		}
		if to.fn == nil && to.lit == nil && !seen[to] {
			seen[to] = true
			todo = append(todo, to)
		}
	}
	for s := range v.outside {
		seen[s] = true
		todo = append(todo, s)
	}
	for _, l := range v.routed {
		if v.r.keep(l) {
			parts = append(parts, v.r.lits[l].name)
		}
	}
	runs := map[string][]use{}
	for _, u := range v.uses {
		if u.s.byLibrary && types.IsInterface(receiverType(u.s.fn)) && !v.r.led[u.s.fn] && v.lost == nil {
			continue
		}
		if !v.empty(u.s) {
			for i, by := range u.by {
				if i == 0 && runs[by] == nil {
					parts = append(parts, by)
				}
				runs[by] = append(runs[by], u)
			}
		}
	}
	if v.lost != nil {
		// What is not seen to be used can be used by the code that does not compile.
		for l, x := range v.r.lits {
			if v.r.keep(l) {
				parts = append(parts, x.name)
			}
		}
		for _, s := range v.clients {
			print("uses", s.name, s, token.NoPos)
		}
		for _, s := range v.places() {
			if !seen[s] {
				seen[s] = true
				todo = append(todo, s)
			}
		}
	}
	v.aroundCalls(func(f *spot) {
		if f.lit != nil && v.r.keep(f.lit) {
			parts = append(parts, f.name)
		}
	})
	for len(parts)+len(todo) > 0 {
		if n := len(parts); n > 0 {
			by := parts[n-1]
			parts = parts[:n-1]
			for _, u := range runs[by] {
				rel := "uses"
				if v.rest[u.s] == by && v.lost == nil || takes[u.s] && u.s.name == "" {
					rel = "takes"
				}
				if u.s.name != "" || u.s.unknown != "" {
					print(rel, by, u.s, u.at)
				} else {
					through(u.s, func(s *spot, _ token.Pos) { print(rel, by, s, u.at) })
				}
			}
			continue
		}
		s := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		through(s, func(f *spot, at token.Pos) { print("can-be", s.name, f, at) })
	}
	for o, s := range v.vars { // a mock can keep what it is given, and a way goes through its parameter then
		if s.name != "" {
			v.r.forTests(s.name, o.Pos())
		}
	}
	v.calls()
	if v.lost != nil {
		v.lostHoles(from)
	}
}
