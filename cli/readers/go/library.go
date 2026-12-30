package main

import (
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"
)

// Methods that only code outside of the repository calls: `ServeHTTP` of a handler, `Less` of a list that is sorted,
// `Error` of what is printed.
//
// Such code is not read, so nobody sees the call. But it can only call what it was given. So the function that gives it a
// value, or that makes an interface value of it, gets a link to the methods that can be called on it:
//
//   - A value goes to a parameter, a field or a variable of such code that is an interface: the methods of that interface,
//     and of each interface that the value fits and that this module declares, as with `http.Flusher`, or asks for in its code (see
//     `readAsks`).
//   - A value of a type of this repository becomes an interface that is declared outside: the same.
//   - A value becomes `any`: the methods of the interfaces in `formats`, which `fmt`, `encoding/json` and others look for.
//     They look at the exported fields too, so the types of these count. If a value of type `any` is given to other code,
//     each type that became `any` somewhere can be in it, with the interfaces of the module of that code.
//   - `reflect` makes a value and gives it out as `any`: the same, for each type that `reflect` got somewhere.
//
// If the type of the value is a type parameter, see `generics`.
//
// A value that is an interface already leads to the method of the interface, and `can-be` leads on. Such code can ask it for more, as
// `errors.Is` does with an `error`: then the methods of each type that fits both (see `askedBehind`).
//
// What `any` leads to is a choice. With each interface of each library that a type fits, half of the operations of Argo CD
// reach five times as much as without this file, and with `formats` 1.4 times.
//
// Left out, and nothing says so in the output:
//
//   - A library that hands the value on to another one, which then asks for an interface that is not in `formats`.
//   - Methods in files that protoc made, and calls from there. Each message can be given to the library of protobuf, so one
//     message would lead to all of them.
//
// If a package does not compile, see `lostHoles`.

// formats are the packages whose interfaces are looked for in any value, by code that prints, encodes or stores it.
var formats = []string{"fmt", "encoding", "encoding/json", "encoding/xml", "encoding/gob", "database/sql", "database/sql/driver", "log/slog"}

type library struct {
	v *values
	// Interfaces of code outside of the repository, by their first method. Most types have a method of few of them.
	first    map[string][]foreign
	fit      map[types.Type][]fitting
	inside   map[types.Type][]types.Type
	any      map[types.Type]map[string][]*types.Func // what can be called on a type that became `any`, for each module
	loose    map[types.Type]bool                     // types that became `any` in this repository
	spots    map[*types.Func]*spot
	ptrs     map[types.Type]types.Type
	messages map[string]bool         // files that protoc made
	hidden   map[*types.Package]bool // packages with a type that can have methods that are not seen
	lost     map[string]bool         // the code that gives away a value of such a type
	// These need to know more than one place in the code: what fits an interface, and what became `any`.
	interfaces []handed
	unknown    []given
	generics   *generics
	// `reflect` knows these types, and makes other values of them. The places where such a value becomes `any` are in `remade`.
	reflected map[types.Type]bool
	remade    []given
	behind    []behind // see askedBehind
	named     []byName
	// These hold while `settle` works.
	forEach, takes bool
}

type foreign struct {
	who string
	ask
	asked bool // its code asks for it, and does not have to declare it
	plain bool // it is asked for, and `formats` have the same interface
}

type fitting struct {
	who   string
	m     *types.Func
	plain bool
}

type handed struct {
	by  []string
	it  *types.Interface
	m   *types.Func
	at  token.Pos
	own bool // the method is of `it` itself
	// The link is `takes`.
	takes bool
}

type given struct {
	by  []string
	who string
	at  token.Pos
}

func newLibrary(v *values) *library {
	l := &library{v: v, first: map[string][]foreign{}, fit: map[types.Type][]fitting{}, inside: map[types.Type][]types.Type{},
		any: map[types.Type]map[string][]*types.Func{}, loose: map[types.Type]bool{}, spots: map[*types.Func]*spot{}, ptrs: map[types.Type]types.Type{}, messages: map[string]bool{}, hidden: map[*types.Package]bool{}, lost: map[string]bool{}, generics: newGenerics(v.r.pkgs), reflected: map[types.Type]bool{}}
	for _, p := range v.broken {
		if p.Types != nil && v.r.broken[p].types {
			l.hidden[p.Types] = true
		}
	}
	add := func(who string, it *types.Interface) {
		if it.NumMethods() > 0 {
			l.first[it.Method(0).Id()] = append(l.first[it.Method(0).Id()], foreign{who: who, ask: ask{it: it}})
		}
	}
	for _, p := range v.r.pkgs {
		for _, f := range p.Syntax {
			for _, c := range f.Comments {
				if c.Pos() < f.Package && strings.Contains(c.Text(), "Code generated by protoc-gen-") {
					l.messages[v.r.fset.PositionFor(f.Package, false).Filename] = true
				}
			}
		}
	}
	err := types.Universe.Lookup("error").Type()
	add("fmt", err.Underlying().(*types.Interface))
	// The package errors looks for these, and does not declare them.
	unwrap := func(name string, params, results []types.Type) {
		tuple := func(ts []types.Type) *types.Tuple {
			var vs []*types.Var
			for _, t := range ts {
				vs = append(vs, types.NewParam(token.NoPos, nil, "", t))
			}
			return types.NewTuple(vs...)
		}
		m := types.NewFunc(token.NoPos, nil, name, types.NewSignatureType(nil, nil, nil, tuple(params), tuple(results), false))
		add("fmt", types.NewInterfaceType([]*types.Func{m}, []types.Type{err}).Complete())
	}
	unwrap("Unwrap", nil, []types.Type{err})
	unwrap("Unwrap", nil, []types.Type{types.NewSlice(err)})
	unwrap("Is", []types.Type{err}, []types.Type{types.Typ[types.Bool]})
	unwrap("As", []types.Type{types.Universe.Lookup("any").Type()}, []types.Type{types.Typ[types.Bool]})
	for _, p := range v.r.all {
		if v.read[p.Types] {
			continue
		}
		for _, a := range v.r.asks[p.Types] {
			id := a.it.Method(0).Id()
			l.first[id] = append(l.first[id], foreign{who: v.who(p.Types), ask: a, asked: true})
		}
		for _, n := range p.Types.Scope().Names() {
			if t, ok := p.Types.Scope().Lookup(n).(*types.TypeName); ok { // `json.Marshaler` is another name for a type of a package inside
				if n, ok := types.Unalias(t.Type()).(*types.Named); ok && n.TypeParams().Len() == 0 {
					if it, ok := n.Underlying().(*types.Interface); ok {
						add(v.who(p.Types), it)
					}
				}
			}
		}
	}
	for _, fs := range l.first {
		for i := range fs {
			fs[i].plain = fs[i].asked && slices.ContainsFunc(fs, func(f foreign) bool {
				return slices.Contains(formats, f.who) && f.of == nil && types.Identical(f.it, fs[i].it)
			})
		}
	}
	return l
}

// away says that a type is declared outside of the repository. No method of it is read.
func (l *library) away(n *types.Named) bool { return n.Obj().Pkg() == nil || !l.v.read[n.Obj().Pkg()] }

// here says that a method is read, or is of an interface that something here can fit.
func (l *library) here(f *types.Func) bool {
	return !l.v.outer(f) || types.IsInterface(receiverType(f))
}

// fits gives the methods of a type that an interface of code outside has.
func (l *library) fits(t types.Type) []fitting {
	if fs, ok := l.fit[t]; ok {
		return fs
	}
	l.fit[t] = nil
	if n := named(t); n != nil && l.away(n) && !types.IsInterface(n) {
		return nil
	}
	set := types.NewMethodSet(t)
	var out []fitting
	for s := range set.Methods() {
		for _, x := range l.first[s.Obj().Id()] {
			if !x.answers(t) || !types.Implements(t, x.it) {
				continue
			}
			for m := range x.it.Methods() {
				// Go says that a type made from one that is not there fits every interface. The type has a hole.
				sel := set.Lookup(m.Pkg(), m.Name())
				if sel == nil {
					continue
				}
				if f := sel.Obj().(*types.Func).Origin(); l.here(f) {
					out = append(out, fitting{x.who, f, x.plain})
				}
			}
		}
	}
	l.fit[t] = out
	return out
}

// parts gives the types whose methods can be called on a value of type t: its own, and those of its exported fields and
// elements. What a field holds as an interface became one somewhere else.
func (l *library) parts(t types.Type) []types.Type {
	if ts, ok := l.inside[t]; ok {
		return ts
	}
	seen := map[types.Type]bool{}
	var all []types.Type
	var walk func(types.Type)
	// in is for what is in a value. Such code can get a pointer to it, or makes it with one: `json.Unmarshal` fills a list or a map.
	in := func(t types.Type) {
		walk(t)
		if _, ok := types.Unalias(t).(*types.Named); ok && !types.IsInterface(t) {
			if l.ptrs[t] == nil {
				l.ptrs[t] = types.NewPointer(t)
			}
			walk(l.ptrs[t])
		}
	}
	walk = func(t types.Type) {
		if seen[t] || len(seen) > 0 && types.IsInterface(t) {
			return
		}
		seen[t] = true
		n := named(t)
		if n != nil {
			all = append(all, t)
			// A type outside cannot have a field of a type that is declared here, but a generic one can.
			if l.away(n) && n.TypeArgs().Len() == 0 {
				return
			}
		}
		switch u := t.Underlying().(type) {
		case *types.Struct:
			if n == nil {
				all = append(all, t)
			}
			for f := range u.Fields() {
				if f.Exported() || f.Embedded() {
					in(f.Type())
				}
			}
		case *types.Map:
			in(u.Key())
			in(u.Elem())
		case *types.Pointer:
			walk(u.Elem())
		case interface{ Elem() types.Type }:
			in(u.Elem())
		}
	}
	walk(t)
	l.inside[t] = all
	return all
}

// ofAny says that a value is a list or a map of `any`.
func ofAny(t types.Type) bool {
	for range 5 {
		e, ok := t.Underlying().(interface{ Elem() types.Type })
		if !ok {
			return false
		}
		t = e.Elem()
		if it, ok := t.Underlying().(*types.Interface); ok {
			return it.NumMethods() == 0
		}
	}
	return false
}

// hides says that a type, or one that it embeds, can have methods that are not seen.
func (l *library) hides(t types.Type, depth int) bool {
	n := named(t)
	if n != nil {
		if l.hidden[n.Obj().Pkg()] {
			return true
		}
		t = n
	}
	if s, ok := t.Underlying().(*types.Struct); ok && depth < 20 {
		for f := range s.Fields() {
			if f.Embedded() && l.hides(f.Type(), depth+1) {
				return true
			}
		}
	}
	return false
}

// asAny gives the methods that can be called on a value that became `any`, by code that formats it and by the module `who`.
func (l *library) asAny(src types.Type, who string) []*types.Func {
	if ms, ok := l.any[src][who]; ok {
		return ms
	}
	out := map[*types.Func]bool{}
	for _, p := range l.parts(src) {
		for _, f := range l.fits(p) {
			if f.who == who || slices.Contains(formats, f.who) {
				out[f.m] = true
			}
		}
	}
	if types.IsInterface(src) {
		for _, f := range l.fits(src) {
			if f.who == who || slices.Contains(formats, f.who) {
				out[f.m] = true
			}
		}
	}
	if l.any[src] == nil {
		l.any[src] = map[string][]*types.Func{}
	}
	l.any[src][who] = slices.Collect(maps.Keys(out))
	return l.any[src][who]
}

// message says that protoc made a method.
func (l *library) message(m *types.Func) bool {
	return l.messages[l.v.r.fset.PositionFor(m.Pos(), false).Filename]
}
