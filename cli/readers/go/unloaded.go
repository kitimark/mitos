package main

import (
	"path/filepath"
	"slices"
	"strings"
)

// unloaded reads a module that Go does not load whole. It says where links can be missing, if some can.
func (r *reader) unloaded(o *repository, p repair, dir string, why string, ask func(folder string)) {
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
	r.lines = slices.DeleteFunc(r.lines, func(l line) bool { return l.Hole != "" || l.Group != "" })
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
		r.written(dir, near, ask)
	}
}

// written says that a direct use in a module that is not loaded has a word of its text. A walk can also go on through a function without a name, so it is not for that.
func (r *reader) written(dir string, near []string, ask func(folder string)) {
	w := r.wordsOf(dir, ask)
	if w == nil {
		return
	}
	text := r.group("what the text of "+r.unit+" names", near, w.text)
	methods := r.group("methods that types of "+r.unit+" can have", near, w.methods)
	serving := r.group("methods that "+r.unit+" can register", near, w.serving)
	for i := range r.lines { // without what is added here
		l := &r.lines[i]
		if l.Hole == "" || l.Call {
			continue
		}
		switch l.Rel {
		case "uses", "takes":
			l.Among = text
		case "can-be":
			places := *l
			places.FromAmong, places.Among = unwritten, methods
			l.FromAmong, l.Among = methods, methods
			r.lines = append(r.lines, places)
		case "serves":
			l.FromAmong = serving
		}
	}
}

// unwritten are the places for a function that no code writes the name of, such as the parameter `run(f)`. Who writes `run` can put something there.
const unwritten = "places for a function that have no name of their own"

// placeWords gives the last parts of the names of such places.
func placeWords(all []line, to set) {
	for _, l := range all {
		for _, n := range []string{l.From, l.To} {
			if strings.Contains(n, "(") {
				to[last(n)] = true
			}
		}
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
