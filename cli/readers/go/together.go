package main

import (
	"fmt"
	"go/token"
)

// together names each result and each variable of a function that can hold more than one function: `pick(result)`, `main(variable m)`. What is in one place
// has one type, so these functions change together. Nothing leads to such a name, and a way through the place has its own links (see `links`).
func (v *values) together() {
	for o, s := range v.vars {
		name := v.within[o]
		if s.name != "" || name == "" {
			continue
		}
		has := map[*spot]token.Pos{}
		seen := map[*spot]bool{s: true}
		todo := []*spot{s}
		for len(todo) > 0 {
			s := todo[len(todo)-1]
			todo = todo[:len(todo)-1]
			for _, f := range s.in {
				if f.s.unknown != "" || v.empty(f.s) {
					continue
				}
				if f.s.name == "" {
					if !seen[f.s] {
						seen[f.s] = true
						todo = append(todo, f.s)
					}
				} else if at, ok := has[f.s]; !ok || v.r.before(f.at, at) {
					has[f.s] = f.at
				}
			}
		}
		functions := 0
		for f := range has {
			if f.fn != nil || f.lit != nil {
				functions++
			}
		}
		if len(has) < 2 || functions == 0 {
			continue
		}
		for f, at := range has {
			if !at.IsValid() {
				at = o.Pos()
			}
			v.r.emit(line{Rel: "can-be", From: name, To: f.name, At: v.r.at(at)})
		}
	}
}

// resultsOf notes the names of what a function gives back.
func (v *values) resultsOf(f *spot) {
	if f.fn != nil && v.outer(f.fn) || f.sig == nil {
		return
	}
	for i := range f.sig.Results().Len() {
		n := "result"
		if f.sig.Results().Len() > 1 {
			n = fmt.Sprintf("result %d", i+1)
		}
		v.within[f.sig.Results().At(i)] = f.name + "(" + n + ")"
	}
}
