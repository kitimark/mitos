package main

import (
	"slices"
)

// onlyCalled gives the parameters that nothing keeps: their function calls them, or hands them on to such a parameter. Then
// each caller that hands a function over is known, and it gets a link to it here. So who comes to the function from a
// caller does not need the way through the parameter, which has what every other caller hands over. Only a question that
// starts at the function does, and `takes` leads from it to the parameter.
//
// The function can also call them in a function without a name, if that one stays inside (see `stays`), or if it is only handed to
// such a parameter itself: `func run(f func()) { do(func() { f() }) }`. Then `do` takes `run(f)` too (see `alsoTakes`).
//
// A function without a name has such parameters as well. That is an iterator which is given back: each loop over it has its own body.
//
// Whatever is not sure is not one of them, and stays under `uses`.
func (v *values) onlyCalled() map[*spot]bool {
	is := map[*spot]bool{}
	uses := map[*spot][]use{}
	for _, u := range v.uses {
		uses[u.s] = append(uses[u.s], u)
	}
	for _, c := range v.given {
		for _, vals := range c.vals {
			for _, s := range vals {
				uses[s] = append(uses[s], use{c.by, s, c.at})
			}
		}
	}
	own := map[*spot][]string{} // the names of the functions around the code that has the parameter
	for p, f := range v.params {
		// Where nothing names the function, it can be called by a value, or by code that does not compile.
		if !v.r.stored[f.name] && v.lost == nil {
			is[p], own[p] = true, []string{f.name}
		}
	}
	for _, l := range v.lits {
		if l.sig == nil || v.lost != nil || len(v.about[l]) == 0 {
			continue
		}
		for p := range l.sig.Params().Variables() {
			if s := v.vars[p.Origin()]; s != nil && s.name == "" && v.holds(p.Type()) {
				is[s], own[s] = true, v.about[l]
			}
		}
	}
	// inner visits a place and what it goes on to without a name, up to such parameters. It gives the first ends that are something else.
	inner := func(s *spot, visit func(*spot) bool) bool {
		seen := map[*spot]bool{s: true}
		todo := []*spot{s}
		for len(todo) > 0 {
			s := todo[len(todo)-1]
			todo = todo[:len(todo)-1]
			if !visit(s) {
				return false
			}
			for _, o := range s.out {
				if is[o] || seen[o] {
					continue
				}
				if o.name != "" || o.unknown != "" {
					return false
				}
				seen[o] = true
				todo = append(todo, o)
			}
		}
		return true
	}
	// stays says that only the functions in `by` run what is in a spot, or `sync` and `errgroup` for them, or a function that gets it as
	// such a parameter. So whoever comes to it has come through the one with the name, or starts at one of these, and each has its own link to the
	// parameter.
	stays := func(s *spot, by []string) bool {
		return inner(s, func(s *spot) bool {
			return !v.told[s] && !slices.ContainsFunc(uses[s], func(u use) bool {
				return slices.ContainsFunc(u.by, func(b string) bool { return !slices.Contains(by, b) })
			})
		})
	}
	inside := map[string]bool{}
	ok := func(p *spot) bool {
		for _, i := range p.in {
			// A caller, or the method of an interface that this one can be.
			if !v.written[i.s] && !is[i.s] {
				return false
			}
		}
		by := own[p]
		return inner(p, func(s *spot) bool {
			return !slices.ContainsFunc(uses[s], func(u use) bool {
				return len(u.by) < len(by) || !slices.Equal(u.by[:len(by)], by) || slices.ContainsFunc(u.by[len(by):], func(l string) bool { return !inside[l] })
			})
		})
	}
	for news := true; news; {
		news = false
		for _, l := range v.lits {
			inside[l.name] = stays(l, v.about[l])
		}
		for p := range is {
			if !ok(p) {
				delete(is, p)
				news = true
			}
		}
	}
	// Next to code that does not compile the link is there too, although nothing rests on it: what is found has no gap then.
	for _, c := range v.given {
		for f := range c.done {
			if f.fn == nil && f.lit == nil {
				continue
			}
			vals := c.vals
			if f.expr && len(vals) > 0 { // the receiver is written as the first argument
				vals = vals[1:]
			}
			for i := range min(f.sig.Params().Len(), len(vals)) {
				if v.holds(f.sig.Params().At(i).Type()) && (is[v.param(f, i)] || v.lost != nil && f.fn != nil) {
					for _, s := range vals[i] {
						v.uses = append(v.uses, use{c.by, s, c.at})
					}
				}
			}
		}
	}
	// used has the parameters that the code of a function without a name runs.
	used := map[string][]*spot{}
	for p := range is {
		inner(p, func(s *spot) bool {
			for _, u := range uses[s] {
				for _, b := range u.by {
					if !slices.Contains(used[b], p) {
						used[b] = append(used[b], p)
					}
				}
			}
			return true
		})
	}
	for p := range is {
		if !v.empty(p) {
			v.alsoTakes(p, own[p], is, used)
		}
	}
	return is
}

// alsoTakes says who else takes what is in a parameter, since a question can start there and nothing of `uses` leads on:
//
//   - Who asks about a method of an interface asks about each one that it can be.
//   - A function in the parameter can run what its own function got: `do` runs `func() { f() }` of `run`, and with that what the callers of `run` hand over.
//   - A place that keeps a function without a name leads to it, and not to what its callers hand over.
func (v *values) alsoTakes(p *spot, own []string, is map[*spot]bool, used map[string][]*spot) {
	takes := func(from string, q *spot) {
		if q.name != "" {
			if q.name != from {
				v.r.emit(line{Rel: "takes", From: from, To: q.name})
			}
			return
		}
		for f := range q.has {
			if f.name != "" && f.name != from {
				v.r.emit(line{Rel: "takes", From: from, To: f.name})
			}
		}
	}
	below := map[*spot]bool{p: true}
	for todo := []*spot{p}; len(todo) > 0; {
		q := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		for f := range q.has {
			if f.lit == nil {
				continue
			}
			for _, r := range used[f.name] {
				if !below[r] {
					below[r] = true
					todo = append(todo, r)
				}
			}
		}
	}
	who := slices.Clone(own)
	if p.name != "" {
		who = append(who, p.name)
	}
	seen := map[*spot]bool{p: true}
	var up func(*spot)
	up = func(s *spot) {
		for _, i := range s.in {
			if m := v.params[i.s]; m != nil && !seen[i.s] {
				seen[i.s] = true
				v.r.emit(line{Rel: "takes", From: m.name, To: p.name, At: v.r.at(i.at)})
				who = append(who, m.name)
				up(i.s)
			}
		}
	}
	if p.name != "" {
		up(p)
	}
	for q := range below {
		if q != p {
			for _, w := range who {
				takes(w, q)
			}
		}
	}
	if p.name == "" {
		for _, w := range v.keepers(own[len(own)-1]) {
			for q := range below {
				takes(w, q)
			}
		}
	}
}

// keepers gives the places with a name that a function without one can be in.
func (v *values) keepers(name string) (all []string) {
	for _, l := range v.lits {
		if l.name != name {
			continue
		}
		seen := map[*spot]bool{l: true}
		for todo := []*spot{l}; len(todo) > 0; {
			s := todo[len(todo)-1]
			todo = todo[:len(todo)-1]
			if s != l && s.name != "" {
				all = append(all, s.name)
			}
			for _, o := range s.out {
				if !seen[o] {
					seen[o] = true
					todo = append(todo, o)
				}
			}
		}
	}
	return all
}
