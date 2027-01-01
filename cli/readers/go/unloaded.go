package main

import (
	"path/filepath"
	"slices"
	"strings"
)

// unloaded reads a module that Go does not load whole. It says where links can be missing, if some can.
func (r *reader) unloaded(o *repository, p repair, dir string, why string) {
	imports, known := o.imports(dir)
	p.known = p.known && known
	near := o.reachable(p, imports)
	gone := "" // what is still not found
	if p.name != "" {
		if err := r.module(dir, o.config(p, filepath.Join(r.root, dir)), func(string) bool { return false }); err == nil {
			for q := range r.broken {
				if missing(q) && (gone == "" || q.PkgPath < gone) {
					gone = q.PkgPath
				}
			}
			if gone == "" {
				r.bound(near)
				return
			}
			if !strings.Contains(why, gone+" is not found") {
				why += ". So " + gone + " is not found"
			}
		}
	}
	r.lines = slices.DeleteFunc(r.lines, func(l line) bool { return l.Hole != "" || l.Group != "" || l.Direct || l.Resolves != "" })
	clear(r.out)
	for i, l := range r.lines {
		if !l.Call {
			r.out[r.key(l)] = i
		}
	}
	for _, rel := range relations {
		r.hole(rel, "", "", why)
	}
	for _, w := range r.wants {
		r.lostCall(w, why)
	}
	r.bound(near)
	if r.withTests {
		r.resolved([]string{why})
	} else { // the hole opens a walk, and also one that it does not touch says no more than what Go resolved
		r.lines = append(r.lines, line{Resolves: "Go"})
	}
}

// bound keeps the holes of a module inside of what it can lead to. A link that its code brings about is between two such
// names, but an operation is no name of code, and a group with that end stays as it is.
func (r *reader) bound(near []string) {
	if near == nil {
		return
	}
	operations, used := set{}, false
	for _, l := range r.lines {
		if l.Rel == "sends" || l.Rel == "serves" {
			operations[l.Among] = true
		} else if l.Rel == "forwards" {
			operations[l.FromAmong], operations[l.Among] = true, true
		}
	}
	all := "what " + r.unit + " can lead to"
	for i := range r.lines {
		l := &r.lines[i]
		if l.Group != "" && l.Under == nil && !operations[l.Group] {
			l.Under = near
		}
		if l.Hole == "" || l.Call || l.Rel == "forwards" { // it leads from an operation to another one
			continue
		}
		if l.From == "" && l.FromAmong == "" {
			l.FromAmong, used = all, true
		}
		if l.To == "" && l.Among == "" && l.Rel != "sends" && l.Rel != "serves" {
			l.Among, used = all, true
		}
	}
	if used {
		r.group(all, near, nil)
	}
}
