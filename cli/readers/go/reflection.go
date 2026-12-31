package main

import (
	"go/ast"
	"go/token"
	"go/types"
)

// Methods that are found by their name at run time: `v.MethodByName("Do")`, `{{.Do}}` in a template, and what a server of `net/rpc` offers.
//
// Code that looks for a method like this can call each exported one of the value. Two packages of Go do it, and for them the reader leads from
// who gives the value to these methods. A method with a constant name leads to the methods with this name.
//
// If the value is an `any` there, `flowsOfAny` finds its types. What it does not find, nothing says in the output. A hole there can end at each
// method that is kept anywhere: with 3 of them, 97% of the questions about who reaches something were open in Prometheus.

// byName is a place that gives a value to such code.
type byName struct {
	by   []string
	src  types.Type // nil if it is not known
	name string     // empty for each one
	fits func(*types.Signature) bool
	at   token.Pos
}

// callers of methods by name, with what they can call.
var finders = map[string]func(*types.Signature) bool{
	"text/template": shows,
	"html/template": shows,
	"net/rpc":       served,
}

func isError(t types.Type) bool {
	return types.Identical(t, types.Universe.Lookup("error").Type())
}

// shows says that a template can show what a method gives back.
func shows(s *types.Signature) bool {
	return s.Results().Len() == 1 || s.Results().Len() == 2 && isError(s.Results().At(1).Type())
}

// served says that `net/rpc` can call a method.
func served(s *types.Signature) bool {
	return s.Params().Len() == 2 && s.Results().Len() == 1 && isError(s.Results().At(0).Type())
}

// reflects reads a call of `reflect` or of a finder.
func (v *values) reflects(f *types.Func, c *ast.CallExpr) {
	if f.Pkg() == nil {
		return
	}
	add := func(src types.Type, name string, fits func(*types.Signature) bool, why string) {
		if src == nil || src.Underlying() == nil {
			return
		}
		if it, ok := src.Underlying().(*types.Interface); ok && it.NumMethods() == 0 {
			if src = nil; name == "" {
				if why != "" {
					v.hole(c.Pos(), why)
				}
				return
			}
		}
		v.lib.named = append(v.lib.named, byName{v.around, src, name, fits, c.Pos()})
	}
	any := func(*types.Signature) bool { return true }
	switch path := f.Pkg().Path(); {
	case path == "reflect" && (f.Name() == "Call" || f.Name() == "CallSlice"):
		if s, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok { // `v.MethodByName("Do").Call(…)` has its links below
			if of, ok := ast.Unparen(s.X).(*ast.CallExpr); ok && len(of.Args) == 1 && isFunc(function(v.info, of.Fun), "reflect", "MethodByName") {
				if _, known := text(v.info, of.Args[0]); known {
					return
				}
			}
		}
		v.hole(c.Pos(), "calls a function through reflection")
	case path == "reflect" && (f.Name() == "MethodByName" || f.Name() == "Method") && f.Signature().Recv() != nil && len(c.Args) == 1:
		name, known := text(v.info, c.Args[0])
		src := types.Universe.Lookup("any").Type()
		if s, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok { // `reflect.ValueOf(x).Method…`
			if of, ok := ast.Unparen(s.X).(*ast.CallExpr); ok && len(of.Args) == 1 && isFunc(function(v.info, of.Fun), "reflect", "ValueOf", "TypeOf") {
				src = v.typeOf(of.Args[0])
			}
		}
		if !known {
			name = ""
		}
		add(src, name, any, "finds a method by a name that is computed")
	case path == "reflect" && f.Name() == "Set" && f.Signature().Recv() != nil:
		v.remote.set = true
	case path == "reflect" && f.Name() == "ValueOf" && len(c.Args) == 1 && v.holds(v.typeOf(c.Args[0])):
		for _, s := range v.of(c.Args[0]) {
			v.remote.places = append(v.remote.places, pointed{s, v.typeOf(c.Args[0]), c.Pos()})
		}
	case path == "reflect" && f.Name() == "MakeFunc" && len(c.Args) == 2:
		v.remote.made = append(v.remote.made, v.of(c.Args[1])...)
	case path == "reflect" && f.Name() == "Interface":
		v.lib.remade = append(v.lib.remade, given{by: v.around, at: c.Pos()})
	case finders[path] != nil && findsIn(f) && len(c.Args) > 0:
		add(v.typeOf(c.Args[len(c.Args)-1]), "", finders[path], "")
	}
}

// found leads to the methods that are found by their name.
func (l *library) found(link func(by []string, m *types.Func, at token.Pos, takes bool)) {
	for _, b := range l.named {
		srcs := []types.Type{b.src}
		if b.src == nil {
			srcs = srcs[:0]
			for t := range l.loose {
				srcs = append(srcs, t)
			}
		}
		for _, m := range l.byNames(srcs, b.name, b.fits) {
			link(b.by, m, b.at, false)
		}
	}
}

// finds gives the methods of a type that a finder can call.
func (l *library) finds(t types.Type, fits func(*types.Signature) bool) []*types.Func {
	return l.byNames([]types.Type{t}, "", fits)
}

// byNames gives the exported methods of these types with a name, or all of them and those of what they give back.
func (l *library) byNames(srcs []types.Type, name string, fits func(*types.Signature) bool) (all []*types.Func) {
	seen := map[types.Type]bool{}
	done := map[*types.Func]bool{}
	for len(srcs) > 0 {
		t := srcs[len(srcs)-1]
		srcs = srcs[:len(srcs)-1]
		if t == nil || seen[t] {
			continue
		}
		seen[t] = true
		for _, p := range append(l.parts(t), t) {
			for s := range types.NewMethodSet(p).Methods() {
				m, ok := s.Obj().(*types.Func)
				if !ok || !m.Exported() || name != "" && m.Name() != name || !fits(m.Signature()) {
					continue
				}
				if m = m.Origin(); done[m] || !l.here(m) {
					continue
				}
				done[m] = true
				all = append(all, m)
				if name == "" { // a template goes on with what comes back
					for r := range m.Signature().Results().Variables() {
						srcs = append(srcs, r.Type())
					}
				}
			}
		}
	}
	return all
}

// findsIn says that a function of a finder gets the value whose methods are found.
func findsIn(f *types.Func) bool {
	return f.Name() == "Execute" || f.Name() == "ExecuteTemplate" || f.Name() == "Register" || f.Name() == "RegisterName"
}

// remote is what `reflect` does with functions as values.
type remote struct {
	set    bool      // some code calls `reflect.Value.Set`
	places []pointed // what `reflect.ValueOf` got
	made   []*spot   // functions that `reflect.MakeFunc` got
}

type pointed struct {
	s  *spot
	t  types.Type
	at token.Pos
}

// setByReflection puts what became an `any` into each place that `reflect.Value.Set` can fill: a variable whose pointer `reflect.ValueOf` got, and the
// fields of a type that it got. A function of `reflect.MakeFunc` has no type of its own, so it can be in each of these, and in what is taken out of an
// `any`.
func (v *values) setByReflection() {
	places := v.remote.places
	if !v.remote.set {
		places = nil
	} else {
		for t := range v.lib.reflected {
			for _, p := range v.lib.parts(t) {
				if st := structOf(p); st != nil {
					for f := range st.Fields() {
						if f.Exported() && v.holds(f.Type()) {
							places = append(places, pointed{v.variable(f), f.Type(), f.Pos()})
						}
					}
				}
			}
		}
	}
	for _, p := range places {
		if t := core(p.t); !open(t) {
			v.add(p.s, v.hub("any", t, true), p.at)
		}
		for _, m := range v.remote.made {
			v.add(p.s, m, p.at)
		}
	}
	if h := v.hubs["any"]; h != nil {
		for _, m := range v.remote.made {
			for _, d := range h.all {
				v.add(d.s, m, token.NoPos)
			}
		}
	}
}
