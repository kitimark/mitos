package main

import (
	"go/ast"
	"slices"
)

// loop is a loop over a function. Its body is a function too, and the one that is looped over calls it.
type loop struct {
	body *spot
	by   []string
	at   *ast.RangeStmt
}

// onlyCalled gives the parameters that nothing keeps: their function calls them, or hands them on to such a parameter. Then
// each caller that hands a function over is known, and it gets a link to it here. So who comes to the function from a
// caller does not need the way through the parameter, which has what every other caller hands over. Only a question that
// starts at the function does, and `takes` leads from it to the parameter.
//
// The function can also call them in a function without a name, if that one stays inside (see `stays`).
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
	// stays says that only the functions in `by` run what is in a spot, or `sync` and `errgroup` for them. So whoever comes to
	// it has come through the one with the name, or starts at one of these, and each has its own link to the parameter.
	stays := func(s *spot, by []string) bool {
		seen := map[*spot]bool{s: true}
		todo := []*spot{s}
		for len(todo) > 0 {
			s := todo[len(todo)-1]
			todo = todo[:len(todo)-1]
			if v.told[s] || slices.ContainsFunc(uses[s], func(u use) bool {
				return slices.ContainsFunc(u.by, func(b string) bool { return !slices.Contains(by, b) })
			}) {
				return false
			}
			for _, o := range s.out {
				if o.name != "" || o.unknown != "" {
					return false
				}
				if !seen[o] {
					seen[o] = true
					todo = append(todo, o)
				}
			}
		}
		return true
	}
	inside := map[string]bool{}
	for _, l := range v.lits {
		inside[l.name] = stays(l, v.about[l])
	}
	var kept []loop
	for _, l := range v.loops {
		if !stays(l.body, l.by) {
			kept = append(kept, l)
		}
	}
	for p, f := range v.params {
		// Where nothing names the function, it can be called by a value, or by code that does not compile.
		if !v.r.stored[f.name] && v.lost == nil {
			is[p] = true
		}
	}
	ok := func(p *spot) bool {
		for _, i := range p.in {
			// A caller, or the method of an interface that this one can be.
			if !v.written[i.s] && !is[i.s] {
				return false
			}
		}
		owner := v.params[p].name
		seen := map[*spot]bool{p: true}
		todo := []*spot{p}
		for len(todo) > 0 {
			s := todo[len(todo)-1]
			todo = todo[:len(todo)-1]
			for _, u := range uses[s] {
				if u.by[0] != owner || slices.ContainsFunc(u.by[1:], func(l string) bool { return !inside[l] }) ||
					slices.ContainsFunc(kept, func(l loop) bool { return l.at.Pos() <= u.at && u.at < l.at.End() }) {
					return false
				}
			}
			for _, o := range s.out {
				if o.name != "" || o.unknown != "" {
					if !is[o] {
						return false
					}
				} else if !seen[o] {
					seen[o] = true
					todo = append(todo, o)
				}
			}
		}
		return true
	}
	for news := true; news; {
		news = false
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
			if f.fn == nil {
				continue
			}
			vals := c.vals
			if f.expr && len(vals) > 0 { // the receiver is written as the first argument
				vals = vals[1:]
			}
			for i := range min(f.sig.Params().Len(), len(vals)) {
				if v.holds(f.sig.Params().At(i).Type()) && (is[v.param(f, i)] || v.lost != nil) {
					for _, s := range vals[i] {
						v.uses = append(v.uses, use{c.by, s, c.at})
					}
				}
			}
		}
	}
	// Who asks about a method of an interface asks about each one that it can be.
	for p := range is {
		if v.empty(p) {
			continue
		}
		seen := map[*spot]bool{p: true}
		var up func(*spot)
		up = func(s *spot) {
			for _, i := range s.in {
				if m := v.params[i.s]; m != nil && !seen[i.s] {
					seen[i.s] = true
					v.r.emit(line{Rel: "takes", From: m.name, To: p.name, At: v.r.at(i.at)})
					up(i.s)
				}
			}
		}
		up(p)
	}
	return is
}
