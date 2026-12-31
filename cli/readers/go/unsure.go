package main

import (
	"slices"
	"strings"
)

// incomplete is what an answer calls the places where a file or a package is missing or has an error.
const incomplete = "a file or a package is missing or has an error"

// unsure says what a file or a package that is missing or has an error can use: each name that it can lead to, also one that no text here has, such as `start()` of a file that
// is not there. Then an answer says no more than what Go resolved, and it lists these places. A walk has the holes of `brokenHoles` too, and those open it. These do not.
func (r *reader) unsure() {
	whys := []string{}
	open := func(why, name string, under []string) {
		if !r.withTests {
			why += ". What it uses is not known"
		}
		whys = append(whys, why)
		to := r.group("all that "+name+" can lead to", under, nil)
		for _, rel := range []string{"uses", "can-be"} {
			r.emit(line{Rel: rel, Among: to, Hole: why})
		}
	}
	if r.testless != "" {
		var under []string
		for _, p := range r.all {
			under = append(under, r.folder(p)...)
		}
		open(r.testless, "the tests of "+r.unit, under)
	}
	counts, mine := r.brokenHere()
	for _, p := range counts {
		if !mine[p] {
			continue
		}
		var under []string
		if all, known := r.reach(p); known {
			for _, q := range all {
				under = append(under, r.folder(q)...)
			}
		}
		open(r.broken[p].why, p.ID+" in "+r.unit, under)
	}
	r.resolved(whys)
}

// resolved says who found what is here, and what these reasons are.
func (r *reader) resolved(whys []string) {
	if len(whys) == 0 {
		return
	}
	r.lines = append(r.lines, line{Resolves: "Go"})
	holes := []string{}
	for _, l := range r.lines {
		if l.Hole != "" && !l.Call && slices.ContainsFunc(whys, func(w string) bool { return strings.HasPrefix(l.Hole, w) }) {
			holes = append(holes, l.Hole)
		}
	}
	slices.Sort(holes)
	r.lines = append(r.lines, line{Unless: incomplete, Holes: slices.Compact(holes), Direct: true, Only: !r.withTests})
}
