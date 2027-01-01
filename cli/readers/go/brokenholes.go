package main

import (
	"maps"
	"slices"
)

// brokenHoles says for each package that is not read whole where its links can be missing.
func (r *reader) brokenHoles() {
	if len(r.broken) == 0 {
		return
	}
	counts, mine := r.brokenHere()
	own, ofInterface, wantedIn := once(ownMethods), once(interfaceMethods), once(r.wantedIn)
	methodsServed := set{} // the methods of all services
	for _, s := range r.descs {
		for _, m := range s.ops {
			if m != nil {
				methodsServed[m.Name()] = true
			}
		}
	}
	for _, p := range counts {
		b := r.broken[p]
		all, known := r.reach(p)
		words := spelled(p)
		id := p.ID + " in " + r.unit
		var under []string
		if known {
			under = []string{"error"} // `error.Error` is of no package
			for _, q := range all {
				under = append(under, r.folder(q)...)
			}
		}
		hole := func(rel, from, to string) { r.emit(line{Rel: rel, FromAmong: from, Among: to, Hole: b.why}) }
		// What a type of this package can have as a method: one that is written here, or of a type that is.
		var its set
		if words != nil && (known || !b.embeds) {
			its = maps.Clone(words)
			// A type gets the methods of a type that it embeds, and it writes the name of that one.
			for _, q := range all {
				for t, ms := range own(q) {
					for _, m := range ms {
						if words[t] {
							its[m] = true
						}
					}
				}
			}
		}
		if mine[p] {
			r.lostCalls(b, words, all, known, wantedIn)
			from := r.group("package "+id, r.folder(p), nil)
			uses := r.group("what "+id+" can use", under, words)
			hole("uses", from, uses)
			if hasAny(words, "C") {
				hole("uses", from, from) // cgo makes functions with other names
			}
			if hasAny(words, slices.Collect(maps.Keys(methodArg))...) || hasAny(words, connectCalls...) {
				hole("sends", from, "")
			}
			if r.routes || hasAny(words, "Handle", "HandleFunc") { // it can have a route, or put a router of another package below a path
				hole("serves", "", r.httpOperations())
			}
			if r.gateway || hasAny(words, "MustPattern") {
				hole("forwards", r.httpOperations(), "")
			}
			// It can call a method of an interface, and then any type that fits is called.
			calls := words
			if words != nil && known {
				calls = r.ofInterfaces(all, words, ofInterface)
			}
			if calls == nil || len(calls) > 0 {
				hole("can-be", r.group("interfaces that "+id+" can use", under, calls), r.group("methods that "+id+" can call", nil, calls))
			}
			// The type that is called can have the method from an interface that is embedded in it, and that leads on.
			inner := calls
			if b.types && calls != nil {
				if inner = its; its != nil {
					inner = maps.Clone(calls)
					maps.Copy(inner, its)
				}
			}
			if folders, names := r.embeddedInterfaces(); len(folders) > 0 {
				if inner != nil {
					maps.DeleteFunc(names, func(m string, _ bool) bool { return !inner[m] })
				}
				if len(names) > 0 {
					hole("can-be", r.group("embedded interfaces that "+id+" can use", folders, names), r.group("methods that "+id+" can call through them", nil, names))
				}
			}
			r.brokenRegistrations(id, words, its, methodsServed, hole)
		}
		if b.types {
			// A type of it can fit an interface of any package, and can be what is registered in any package.
			from, to := r.group("methods that types of "+id+" can have", nil, its), r.group("methods of types of "+id, slices.Clone(under), its)
			hole("can-be", from, to)
			ops := set{}
			for _, s := range r.descs {
				for op, m := range s.ops {
					if m == nil || its == nil || its[m.Name()] {
						ops[last(op)] = true
					}
				}
			}
			if len(ops) > 0 {
				hole("serves", to, r.operations("operations that types of "+id+" can serve", nil, ops))
			}
		}
	}
}

// brokenRegistrations is for the calls in a broken package that register a server. The server can be of any package.
func (r *reader) brokenRegistrations(id string, words, its, served set, hole func(rel, from, to string)) {
	if describesService(words) {
		// The service can be one that is not read.
		all := its
		if its != nil {
			all = maps.Clone(its)
			maps.Copy(all, served)
		}
		from := r.group("methods that "+id+" can register", nil, all)
		hole("serves", from, "")
		hole("can-be", from, from)
		return
	}
	names, ops := set{}, set{}
	for f, ss := range r.passes {
		if words[f] {
			for s := range ss {
				for op, m := range s.ops {
					if m != nil {
						names[m.Name()], ops[last(op)] = true, true
					}
				}
			}
		}
	}
	if len(names) > 0 {
		from := r.group("methods that "+id+" can register", nil, names)
		hole("serves", from, r.operations("operations that "+id+" can register", nil, ops))
		hole("can-be", from, from)
	}
}
