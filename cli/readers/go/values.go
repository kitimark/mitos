package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/types/typeutil"
)

// Which functions a value can be: a function that is kept in one place and called in another.
//
// The method is Andersen's analysis, for the values that hold a function and for nothing else.
//
//  1. Each variable that can hold a function is a place: a field, a variable of a package, a parameter, a result, a local one.
//     All values that it ever has are one set, whatever the order and whatever the struct. A slice, a map, a channel or a
//     pointer is the same place as what is in it.
//  2. Each assignment, argument, return and so on lets all that is in one place go on to another one.
//  3. A call of a value calls each function in that place. Its arguments go to the parameters of each, and their results come
//     back. This can put functions into more places, so it goes on until nothing is new (`solve`).
//
// A field, a variable of a package and a parameter have a name in the output, and so has a function without a name that is
// kept: `New.func1`. `can-be` leads from a place to what is put there. Results and local variables are left out, and what
// they pass on is linked at once. A function leads to its own parameter by `takes` if it only calls it (see `onlyCalled`).
//
// Two kinds of places stand for code that cannot be followed:
//
//   - `any.(T)`: what becomes an interface value with the type T, and all that an assertion `x.(T)` can give.
//   - `given/<module>.(T)`: the functions of type T that code outside of the repository was given. They can come back from it,
//     and it calls them with others of these.
//
// A call through reflection and a pointer from `unsafe` are holes. If a package does not compile, there are holes for each
// place that it can fill (see `lose`).
//
// Left out, and nothing says so in the output:
//
//   - When code outside of the repository calls what it was given. The function that hands it over has the link.
//   - A function that is given to one module and comes back from another one.
//   - A function that is an argument of a call which an extension reads. The extension speaks for it.

// spot is a function or a place for functions.
type spot struct {
	name string // none for a result and a local variable
	// Only a function has these.
	fn        *types.Func
	expr      bool // written as T.Method, so that the first argument is the receiver
	lit       *ast.FuncLit
	sig       *types.Signature
	unknown   string // why nobody knows what it is
	in        []from
	out       []*spot
	has       map[*spot]bool // the functions that it can be
	calls     []*call
	byLibrary bool   // a method that code outside of the repository can call
	sent      []line // a method of a client of Connect that is kept: what it sends
	strange   bool   // code that does not compile can call it
	given     string // code outside of the repository, by its package or module, that can call it
}

type from struct {
	s  *spot
	at token.Pos
}

// call is a call of a value. An argument or a result that holds no function is nil.
type call struct {
	args, results []*spot
	site          *site     // where a value is called
	by            []string  // the functions around it, if each argument is in `vals`
	vals          [][]*spot // what is written for each argument
	at            token.Pos
	done          map[*spot]bool
}

// use says that the functions around a place run what is in a spot.
type use struct {
	by []string
	s  *spot
	at token.Pos
}

// site is a call whose function is not named there: it is in a variable, or behind an interface.
type site struct {
	info *types.Info
	by   []string
	fun  []*spot
	call *ast.CallExpr // nil for a loop over a function, and for one that code outside of the repository gets
	sig  *types.Signature
	at   token.Pos
}

type values struct {
	sites   []*site
	clients map[ast.Expr]*spot
	impls   map[*types.Func][]*types.Func // for a method of an interface, those that it can be
	r       *reader
	info    *types.Info
	read    map[*types.Package]bool
	modules map[*types.Package]string
	vars    map[*types.Var]*spot
	names   map[*types.Var]string
	scanned map[*types.Package]bool
	funcs   map[*types.Func]*spot
	exprs   map[*types.Func]*spot
	lits    map[*ast.FuncLit]*spot
	results map[*ast.CallExpr][]*spot
	hubs    map[string]*hub
	holding typeutil.Map
	aligned map[[2]types.Type]bool
	edges   map[[2]*spot]bool
	broken  []*packages.Package // those that do not compile and matter here
	lib     *library
	todo    [][2]*spot // a function that is news for a spot
	uses    []use
	within  *ast.FuncLit // the innermost one around the place that is read now
	around  []string     // the names of the functions around the place that is read now
	outside map[*spot]bool
	others  map[*types.Named]bool // types of functions outside of the repository whose values are kept in an interface
	made    map[*ast.CompositeLit]*spot
	lost    *spot                     // what code that does not compile can put into a place, if there is such code
	full    map[*types.TypeParam]bool // type parameters that are a function somewhere
	params  map[*spot]*spot           // the named function or the method that a parameter belongs to
	written map[*spot]bool            // places of what a call hands over
	given   []*call                   // each call that hands something over
}

// hub has one spot for each type.
type hub struct {
	closed, in, out typeutil.Map
	all             []door
}

type door struct {
	t          types.Type
	s          *spot
	open, take bool
}

// typeOf gives the type of an expression, or the type that says that it is not known.
func (v *values) typeOf(e ast.Expr) types.Type {
	if t := v.info.TypeOf(e); t != nil {
		return t
	}
	return types.Typ[types.Invalid]
}

func (v *values) add(to, s *spot, at token.Pos) {
	if to == nil || s == nil || to == s || to.has[to] || v.edges[[2]*spot{to, s}] {
		return
	}
	v.edges[[2]*spot{to, s}] = true
	to.in = append(to.in, from{s, at})
	s.out = append(s.out, to)
	for f := range s.has {
		v.todo = append(v.todo, [2]*spot{to, f})
	}
}

// both joins two names of one slice, map, channel or pointer: what is put into one is in the other.
func (v *values) both(a, b *spot, at token.Pos) {
	v.add(a, b, at)
	v.add(b, a, at)
}

func single(s *spot) *spot {
	s.has = map[*spot]bool{s: true}
	return s
}

func place(name string) *spot { return &spot{name: name, has: map[*spot]bool{}} }

// solve lets each function go on to all places that it can reach, and joins calls with what they call.
func (v *values) solve() {
	for len(v.todo) > 0 {
		to, f := v.todo[len(v.todo)-1][0], v.todo[len(v.todo)-1][1]
		v.todo = v.todo[:len(v.todo)-1]
		if to.has[f] {
			continue
		}
		to.has[f] = true
		for _, o := range to.out {
			v.todo = append(v.todo, [2]*spot{o, f})
		}
		for _, c := range to.calls {
			v.join(c, f)
		}
		if to.given != "" {
			v.give(to.given, f)
		}
		if to.strange {
			v.loseParams(f)
		}
	}
}

func (v *values) called(s *spot, c *call) {
	s.calls = append(s.calls, c)
	for f := range s.has {
		v.join(c, f)
	}
}

func holder(t types.Type) bool { // a slice, a map, a channel or a pointer, so that two variables can share it
	switch t := t.Underlying().(type) {
	case *types.Array:
		return holder(t.Elem())
	case *types.Slice, *types.Map, *types.Chan, *types.Pointer:
		return true
	case *types.Interface:
		return true // a type parameter
	}
	return false
}

func (v *values) pass(to, s *spot, t types.Type, at token.Pos) {
	v.add(to, s, at)
	if holder(t) {
		v.add(s, to, at)
	}
}

// join passes the arguments of a call to one function that it can call, and the results back.
func (v *values) join(c *call, f *spot) {
	if c.done[f] {
		return
	}
	if f == v.lost { // nobody knows what it gives back, or what it does with its arguments
		c.done[f] = true
		for _, s := range c.results {
			v.add(s, v.lost, c.at)
		}
		for _, s := range c.args {
			if s != nil && !s.strange {
				s.strange = true
				for f := range s.has {
					v.loseParams(f)
				}
			}
		}
		return
	}
	if f.sig == nil {
		return
	}
	c.done[f] = true
	args := c.args
	if f.expr {
		if len(args) == 0 {
			return
		}
		if recv := f.sig.Recv(); recv != nil && args[0] != nil {
			v.pass(v.variable(recv), args[0], recv.Type(), c.at)
		}
		args = args[1:]
	}
	if c.site != nil && f.fn != nil && v.r.wanted(v.r.name(f.fn)) {
		// An extension gets this call with its arguments, as one that names the function. See `call`.
		for _, a := range args {
			if a != nil {
				v.uses = append(v.uses, use{c.site.by, a, c.at})
			}
		}
		args = nil
	}
	params, results := f.sig.Params(), f.sig.Results()
	for i := range min(params.Len(), len(args)) {
		if p := params.At(i); args[i] != nil && v.holds(p.Type()) {
			v.pass(v.param(f, i), args[i], p.Type(), c.at)
		}
	}
	for i := range min(results.Len(), len(c.results)) {
		if p := results.At(i); c.results[i] != nil && v.holds(p.Type()) {
			v.pass(c.results[i], v.variable(p), p.Type(), c.at)
		}
	}
}

// give says that code of `who` can call a function of the repository, with functions that it was given.
func (v *values) give(who string, f *spot) {
	if f.sig == nil || f.fn != nil && v.outer(f.fn) {
		return
	}
	v.foreign(who, f, f.sig, false)
}

// foreign joins the parameters and results of a function with what the code of `who` was given. `callee` says that the
// function is part of that code.
func (v *values) foreign(who string, f *spot, sig *types.Signature, callee bool) {
	for i := range sig.Params().Len() {
		if p := sig.Params().At(i); v.holds(p.Type()) {
			if callee {
				v.add(v.hub(who, core(p.Type()), false), v.param(f, i), p.Pos())
			}
			if !callee || holder(p.Type()) {
				v.add(v.param(f, i), v.hub(who, core(p.Type()), true), p.Pos())
			}
		}
	}
	for i := range sig.Results().Len() {
		if p := sig.Results().At(i); v.holds(p.Type()) {
			if !callee || holder(p.Type()) {
				v.add(v.hub(who, core(p.Type()), false), v.variable(p), p.Pos())
			}
			if callee {
				v.add(v.variable(p), v.hub(who, core(p.Type()), true), p.Pos())
			}
		}
	}
}

// outer says that the body of a function is not read.
func (v *values) outer(f *types.Func) bool { return f.Pkg() == nil || !v.read[f.Pkg()] }

// who names the code that a package is part of: a package of Go itself, or a module.
func (v *values) who(p *types.Package) string {
	if p == nil {
		return "builtin"
	}
	if m := v.modules[p]; m != "" {
		return m
	}
	return p.Path()
}

// holds says that a value of the type is a function, or a slice, map, channel or pointer that leads to some.
func (v *values) holds(t types.Type) bool {
	if t == nil {
		return false
	}
	if b, ok := v.holding.At(t).(bool); ok {
		return b
	}
	v.holding.Set(t, false)
	is := false
	if p, ok := types.Unalias(t).(*types.TypeParam); ok {
		is = v.full[p]
	} else {
		switch t := t.Underlying().(type) {
		case *types.Signature:
			is = true
		case *types.Slice:
			is = v.holds(t.Elem())
		case *types.Array:
			is = v.holds(t.Elem())
		case *types.Pointer:
			is = v.holds(t.Elem())
		case *types.Chan:
			is = v.holds(t.Elem())
		case *types.Map:
			is = v.holds(t.Elem()) || v.holds(t.Key())
		}
	}
	v.holding.Set(t, is)
	return is
}

// instances finds the type parameters that stand for a function in some use of the generic code.
func (v *values) instances() {
	is := map[*types.TypeParam][]types.Type{}
	seen := map[*types.Named]bool{}
	for _, p := range v.r.pkgs {
		for id, i := range p.TypesInfo.Instances {
			var params *types.TypeParamList
			if n, ok := types.Unalias(i.Type).(*types.Named); ok {
				n = n.Origin()
				params = n.TypeParams()
				if !seen[n] { // each method has type parameters of its own
					seen[n] = true
					for m := range n.Methods() {
						for i, p := range slices.Collect(m.Signature().RecvTypeParams().TypeParams()) {
							is[p] = append(is[p], params.At(i))
						}
					}
				}
			} else if f, ok := p.TypesInfo.Uses[id].(*types.Func); ok {
				params = f.Origin().Signature().TypeParams()
			}
			for j := range min(params.Len(), i.TypeArgs.Len()) {
				is[params.At(j)] = append(is[params.At(j)], i.TypeArgs.At(j))
			}
		}
	}
	for news := true; news; {
		news = false
		v.holding = typeutil.Map{}
		for p, as := range is {
			if !v.full[p] && slices.ContainsFunc(as, v.holds) {
				v.full[p], news = true, true
			}
		}
	}
	v.holding = typeutil.Map{}
}

// core gives the type of the functions that a value leads to.
func core(t types.Type) types.Type {
	for range 20 {
		if p, ok := types.Unalias(t).(*types.TypeParam); ok {
			return p
		}
		switch u := t.Underlying().(type) {
		case *types.Slice:
			t = u.Elem()
		case *types.Array:
			t = u.Elem()
		case *types.Pointer:
			t = u.Elem()
		case *types.Chan:
			t = u.Elem()
		case *types.Map:
			t = u.Elem()
		default:
			return u
		}
	}
	return t
}

// open says that a type depends on a type parameter, so that it can be any type here.
func open(t types.Type) bool {
	switch t := types.Unalias(t).(type) {
	case *types.TypeParam:
		return true
	case *types.Named:
		for a := range t.TypeArgs().Types() {
			if open(a) {
				return true
			}
		}
	case *types.Slice:
		return open(t.Elem())
	case *types.Array:
		return open(t.Elem())
	case *types.Pointer:
		return open(t.Elem())
	case *types.Chan:
		return open(t.Elem())
	case *types.Map:
		return open(t.Elem()) || open(t.Key())
	case *types.Struct:
		for f := range t.Fields() {
			if open(f.Type()) {
				return true
			}
		}
	case *types.Interface:
		for m := range t.ExplicitMethods() {
			if open(m.Type()) {
				return true
			}
		}
	case *types.Signature:
		for p := range t.Params().Variables() {
			if open(p.Type()) {
				return true
			}
		}
		for p := range t.Results().Variables() {
			if open(p.Type()) {
				return true
			}
		}
	}
	return false
}

// fits says that two types can be the same one, whatever their type parameters are.
func fits(a, b types.Type) bool {
	a, b = types.Unalias(a), types.Unalias(b)
	if _, ok := a.(*types.TypeParam); ok {
		return true
	}
	if _, ok := b.(*types.TypeParam); ok {
		return true
	}
	all := func(a, b *types.Tuple) bool {
		for i := range min(a.Len(), b.Len()) {
			if !fits(a.At(i).Type(), b.At(i).Type()) {
				return false
			}
		}
		return a.Len() == b.Len()
	}
	switch a := a.(type) {
	case *types.Named:
		b, ok := b.(*types.Named)
		if !ok || a.Obj() != b.Obj() {
			return false
		}
		for i := range min(a.TypeArgs().Len(), b.TypeArgs().Len()) {
			if !fits(a.TypeArgs().At(i), b.TypeArgs().At(i)) {
				return false
			}
		}
		return true
	case *types.Signature:
		b, ok := b.(*types.Signature)
		return ok && a.Variadic() == b.Variadic() && all(a.Params(), b.Params()) && all(a.Results(), b.Results())
	case *types.Map:
		b, ok := b.(*types.Map)
		return ok && fits(a.Key(), b.Key()) && fits(a.Elem(), b.Elem())
	case *types.Slice:
		b, ok := b.(*types.Slice)
		return ok && fits(a.Elem(), b.Elem())
	case *types.Pointer:
		b, ok := b.(*types.Pointer)
		return ok && fits(a.Elem(), b.Elem())
	case *types.Chan:
		b, ok := b.(*types.Chan)
		return ok && fits(a.Elem(), b.Elem())
	case *types.Array:
		b, ok := b.(*types.Array)
		return ok && a.Len() == b.Len() && fits(a.Elem(), b.Elem())
	case *types.Struct, *types.Interface: // one that is written out and has a type parameter is too rare to look into
		return types.Identical(a, b) || open(a) || open(b)
	}
	return types.Identical(a, b)
}

// hub is the place for all functions of one type that go through `of`: `any` for values that are kept in an interface, or
// the name of code outside of the repository. If the type depends on a type parameter, it is one place to put functions into
// and another one to take them from, with those of every type that fits.
func (v *values) hub(of string, t types.Type, take bool) *spot {
	h := v.hubs[of]
	if h == nil {
		h = &hub{}
		v.hubs[of] = h
	}
	in := &h.closed
	isOpen := open(t)
	if isOpen && take {
		in = &h.out
	} else if isOpen {
		in = &h.in
	}
	if s, ok := in.At(t).(*spot); ok {
		return s
	}
	name := of
	if of != "any" {
		name = "given/" + of
	}
	s := place(name + ".(" + v.typeName(t) + ")")
	if v.lost != nil {
		v.lose(s)
	}
	if of != "any" {
		s.given = of
	}
	in.Set(t, s)
	for _, o := range h.all {
		if (isOpen || o.open) && fits(t, o.t) {
			if !o.open || !o.take {
				if !isOpen || take {
					v.add(s, o.s, token.NoPos)
				}
			}
			if !isOpen || !take {
				if !o.open || o.take {
					v.add(o.s, s, token.NoPos)
				}
			}
		}
	}
	h.all = append(h.all, door{t, s, isOpen, take})
	// A type of a function can have methods, and they call what they are methods of.
	if n := named(t); of == "any" && n != nil {
		for m := range n.Origin().Methods() {
			if recv := m.Signature().Recv(); v.holds(recv.Type()) {
				v.both(v.variable(recv), s, m.Pos())
				if v.outer(m) {
					v.others[n.Origin()] = true
					v.r.emit(line{Rel: "uses", From: v.r.name(m), To: s.name, At: v.r.at(m.Pos())})
					v.outside[s] = true
				}
			}
		}
	}
	return s
}

func (v *values) typeName(t types.Type) string {
	if s, ok := types.Unalias(t).(*types.Signature); ok { // two types that differ in the names of their parameters are one
		bare := func(l *types.Tuple) *types.Tuple {
			var vs []*types.Var
			for p := range l.Variables() {
				vs = append(vs, types.NewParam(token.NoPos, nil, "", p.Type()))
			}
			return types.NewTuple(vs...)
		}
		t = types.NewSignatureType(nil, nil, nil, bare(s.Params()), bare(s.Results()), s.Variadic())
	}
	return types.TypeString(t, func(p *types.Package) string {
		if d, ok := v.r.dirs[p]; ok {
			return d
		}
		return p.Path()
	})
}

func (v *values) function(f *types.Func, expr bool) *spot {
	f = f.Origin()
	m := v.funcs
	if expr {
		m = v.exprs
	}
	s := m[f]
	if s == nil {
		s = single(&spot{name: v.r.name(f), fn: f, sig: f.Signature(), expr: expr})
		m[f] = s
		if v.outer(f) {
			v.foreign(v.who(f.Pkg()), s, s.sig, true)
		}
	}
	return s
}

func (v *values) literal(l *ast.FuncLit) *spot {
	s := v.lits[l]
	if s == nil {
		sig, _ := v.typeOf(l).(*types.Signature)
		s = single(&spot{name: v.r.lits[l].name, lit: l, sig: sig})
		v.lits[l] = s
	}
	return s
}

// param gives the place of a parameter. That of a named function has a name.
func (v *values) param(f *spot, i int) *spot {
	p := f.sig.Params().At(i)
	if f.fn != nil && v.names[p] == "" {
		n := p.Name()
		if n == "" || n == "_" {
			n = fmt.Sprintf("parameter %d", i+1)
		}
		v.names[p] = f.name + "(" + n + ")"
	}
	s := v.variable(p)
	if f.fn != nil {
		v.params[s] = v.function(f.fn, false)
	}
	return s
}

func (v *values) variable(o *types.Var) *spot {
	o = o.Origin()
	s := v.vars[o]
	if s != nil {
		return s
	}
	s = place(v.names[o])
	v.vars[o] = s
	isGlobal := o.Pkg() != nil && o.Parent() == o.Pkg().Scope()
	if isGlobal {
		s.name = v.r.name(o)
	} else if o.IsField() {
		s.name = v.field(o)
	}
	// Code outside of the repository reads and writes its own variables and fields.
	if (isGlobal || o.IsField()) && o.Pkg() != nil && !v.read[o.Pkg()] {
		s.given = v.who(o.Pkg())
		v.add(s, v.hub(s.given, core(o.Type()), true), o.Pos())
		v.add(v.hub(s.given, core(o.Type()), false), s, o.Pos())
	}
	return s
}

// field gives the name of a field: its type and its own name.
func (v *values) field(o *types.Var) string {
	if p := o.Pkg(); p != nil && !v.scanned[p] {
		v.scanned[p] = true
		for _, n := range p.Scope().Names() {
			if t, ok := p.Scope().Lookup(n).(*types.TypeName); ok && !t.IsAlias() {
				v.fields(t)
			}
		}
	}
	if n := v.names[o]; n != "" {
		return n
	}
	return v.r.name(types.NewVar(o.Pos(), o.Pkg(), "struct@"+v.r.at(o.Pos())+"."+o.Name(), nil))
}

func (v *values) fields(t *types.TypeName) {
	owner := v.r.owner(t)
	var in func(types.Type, string, int)
	in = func(t types.Type, name string, depth int) {
		switch t := t.(type) {
		case *types.Struct:
			for f := range t.Fields() {
				if v.names[f] == "" {
					v.names[f] = name + "." + f.Name()
					in(f.Type(), v.names[f], depth+1)
				}
			}
		case *types.Pointer:
			in(t.Elem(), name, depth+1)
		case *types.Slice:
			in(t.Elem(), name, depth+1)
		case *types.Array:
			in(t.Elem(), name, depth+1)
		case *types.Map:
			in(t.Elem(), name, depth+1)
		}
	}
	in(t.Type().Underlying(), owner, 0)
}

// align joins the fields of two struct types when a value of one becomes a value of the other.
func (v *values) align(a, b types.Type, at token.Pos) {
	if a == nil || b == nil || a == b || v.aligned[[2]types.Type{a, b}] {
		return
	}
	if x, y := named(a), named(b); x != nil && y != nil && x.Obj() == y.Obj() {
		return
	}
	v.aligned[[2]types.Type{a, b}] = true
	switch x := a.Underlying().(type) {
	case *types.Struct:
		if y, ok := b.Underlying().(*types.Struct); ok && x != y && x.NumFields() == y.NumFields() {
			for i := range x.NumFields() {
				f, g := x.Field(i), y.Field(i)
				if v.holds(f.Type()) && v.holds(g.Type()) {
					v.both(v.variable(f), v.variable(g), at)
				} else {
					v.align(f.Type(), g.Type(), at)
				}
			}
		}
	case interface{ Elem() types.Type }: // a pointer, a slice, an array, a map or a channel
		if y, ok := b.Underlying().(interface{ Elem() types.Type }); ok {
			v.align(x.Elem(), y.Elem(), at)
		}
	}
}

// of gives what an expression can be, as places and functions. What holds no function is nothing.
func (v *values) of(e ast.Expr) []*spot {
	e = ast.Unparen(e)
	if !v.holds(v.typeOf(e)) {
		return nil
	}
	switch e := e.(type) {
	case *ast.Ident:
		o := v.info.Uses[e]
		if o == nil {
			o = v.info.Defs[e]
		}
		switch o := o.(type) {
		case *types.Func:
			return []*spot{v.function(o, false)}
		case *types.Var:
			return []*spot{v.variable(o)}
		}
	case *ast.SelectorExpr:
		sel := v.info.Selections[e]
		if sel == nil { // a name of a package
			return v.of(e.Sel)
		}
		switch o := sel.Obj().(type) {
		case *types.Var:
			return []*spot{v.variable(o)}
		case *types.Func:
			if sel.Kind() == types.MethodVal {
				v.receiver(o, e)
				if len(v.r.sent[e]) > 0 {
					return []*spot{v.client(o, e)}
				}
			}
			return []*spot{v.function(o, sel.Kind() == types.MethodExpr)}
		}
	case *ast.IndexExpr:
		return v.of(e.X)
	case *ast.IndexListExpr:
		return v.of(e.X)
	case *ast.SliceExpr:
		return v.of(e.X)
	case *ast.StarExpr:
		return v.of(e.X)
	case *ast.UnaryExpr:
		return v.of(e.X)
	case *ast.TypeAssertExpr:
		if e.Type != nil {
			return []*spot{v.hub("any", v.typeOf(e.Type), true)}
		}
	case *ast.FuncLit:
		return []*spot{v.literal(e)}
	case *ast.CompositeLit:
		if s := v.made[e]; s != nil {
			return []*spot{s}
		}
		s := place("")
		v.made[e] = s
		for _, x := range e.Elts {
			if kv, ok := x.(*ast.KeyValueExpr); ok {
				v.flow(s, v.elem(e, true), kv.Key)
				x = kv.Value
			}
			v.flow(s, v.elem(e, false), x)
		}
		return []*spot{s}
	case *ast.CallExpr:
		if rs := v.call(e); len(rs) > 0 && rs[0] != nil {
			return rs[:1]
		}
	}
	return nil
}

func (v *values) elem(l *ast.CompositeLit, key bool) types.Type {
	t := v.typeOf(l).Underlying()
	if p, ok := t.(*types.Pointer); ok {
		t = p.Elem().Underlying()
	}
	switch t := t.(type) {
	case *types.Map:
		if key {
			return t.Key()
		}
		return t.Elem()
	case interface{ Elem() types.Type }:
		if !key {
			return t.Elem()
		}
	}
	return nil
}

// receiver passes the value on which a method is called, if it is a function itself.
func (v *values) receiver(f *types.Func, e *ast.SelectorExpr) {
	if recv := f.Origin().Signature().Recv(); recv != nil && v.holds(recv.Type()) && !types.IsInterface(recv.Type()) {
		v.flow(v.variable(recv), recv.Type(), e.X)
		if v.outer(f) {
			v.run(e.X)
		}
	}
}

// flow says that the value of an expression goes into a place for values of type t.
func (v *values) flow(to *spot, t types.Type, e ast.Expr) {
	v.flows(to, t, v.of(e), v.typeOf(e), e.Pos())
}

func (v *values) flows(to *spot, t types.Type, vals []*spot, src types.Type, at token.Pos) {
	if t == nil || src == nil {
		return
	}
	v.lib.becomes(t, src, nil, at)
	_, param := types.Unalias(t).(*types.TypeParam)
	if types.IsInterface(t) && !param {
		if !v.holds(src) {
			return
		}
		to = v.hub("any", src, false)
	}
	if !v.holds(src) {
		v.align(t, src, at)
		return
	}
	for _, s := range vals {
		v.pass(to, s, src, at)
	}
}

// assign says that the value of an expression is put where another expression points to.
func (v *values) assign(to ast.Expr, vals []*spot, src types.Type, at token.Pos) {
	t := v.typeOf(to)
	if id, ok := to.(*ast.Ident); ok && id.Name == "_" {
		return
	}
	places := v.of(to)
	if len(places) == 0 {
		v.flows(nil, t, vals, src, at)
	}
	for _, p := range places {
		v.flows(p, t, vals, src, at)
	}
}

// run says that the code around here calls what an expression can be.
func (v *values) run(e ast.Expr) {
	for _, s := range v.of(e) {
		v.uses = append(v.uses, use{v.around, s, e.Pos()})
	}
}

// signature gives the type of a function that is called. That of a type parameter is in its constraint.
func signature(t types.Type) *types.Signature {
	if t == nil {
		return nil
	}
	u := t.Underlying()
	if i, ok := u.(*types.Interface); ok {
		for e := range i.EmbeddedTypes() {
			if x, ok := e.(*types.Union); ok && x.Len() > 0 {
				e = x.Term(0).Type()
			}
			if s := signature(e); s != nil {
				return s
			}
		}
	}
	s, _ := u.(*types.Signature)
	return s
}

// call reads one call, and gives what its results can be.
func (v *values) call(c *ast.CallExpr) []*spot {
	if rs, ok := v.results[c]; ok {
		return rs
	}
	v.results[c] = nil
	fun := ast.Unparen(c.Fun)
	tv := v.info.Types[fun]
	if tv.IsType() {
		return v.convert(c, tv.Type)
	}
	if tv.IsBuiltin() {
		return v.builtin(c, fun)
	}
	sig := signature(v.typeOf(fun))
	if sig == nil {
		return nil
	}
	k := &call{at: c.Pos(), done: map[*spot]bool{}, by: v.around}
	put := func(i int, vals []*spot, src types.Type, whole bool) {
		n := sig.Params().Len()
		if n == 0 {
			return
		}
		t := sig.Params().At(min(i, n-1)).Type()
		if sig.Variadic() && i >= n-1 {
			i = n - 1
			if l, ok := t.Underlying().(*types.Slice); ok && !whole {
				t = l.Elem()
			}
		}
		for len(k.args) <= i {
			k.args = append(k.args, nil)
			k.vals = append(k.vals, nil)
		}
		if v.holds(t) && k.args[i] == nil {
			k.args[i] = place("")
			v.written[k.args[i]] = true
		}
		if v.holds(t) {
			k.vals[i] = append(k.vals[i], vals...)
		}
		v.flows(k.args[i], t, vals, src, c.Pos())
	}
	if tuple, ok := v.typeOf(first(c.Args)).(*types.Tuple); ok && len(c.Args) == 1 {
		rs := v.many(c.Args[0], tuple.Len())
		for i := range tuple.Len() {
			put(i, one(rs[i]), tuple.At(i).Type(), false)
		}
	} else {
		for i, a := range c.Args {
			put(i, v.of(a), v.typeOf(a), c.Ellipsis.IsValid())
		}
	}
	for p := range sig.Results().Variables() {
		var s *spot
		if v.holds(p.Type()) {
			s = place("")
		}
		k.results = append(k.results, s)
	}
	v.results[c] = k.results
	v.given = append(v.given, k)
	f := function(v.info, fun)
	if f == nil {
		v.run(fun)
	}
	if f == nil || types.IsInterface(receiverType(f)) {
		k.site = &site{info: v.info, by: v.around, fun: v.of(fun), call: c, sig: sig, at: c.Pos()}
		v.sites = append(v.sites, k.site)
	}
	if f != nil && v.outer(f) && !types.IsInterface(receiverType(f)) {
		v.hand(f, sig, k)
	} else {
		if f != nil && v.r.wanted(v.r.name(f)) {
			// An extension reads this call, with each function that is an argument. It knows more than the code shows, such as
			// which topic leads to which function. So the arguments go no further, and the caller runs what it hands over.
			k = &call{results: k.results, at: k.at, done: k.done}
			for _, a := range c.Args {
				v.run(a)
			}
		}
		for _, s := range v.of(fun) {
			v.called(s, k)
		}
	}
	if f != nil && v.outer(f) {
		// What such code calls is not read. So the caller runs what it hands over, and so does what comes back.
		for i, a := range c.Args {
			if n := sig.Params().Len(); n > 0 {
				t := sig.Params().At(min(i, n-1)).Type()
				src := v.typeOf(a)
				if l, ok := t.Underlying().(*types.Slice); ok && sig.Variadic() && i >= n-1 {
					t = l.Elem()
					if l, ok := src.Underlying().(*types.Slice); ok && c.Ellipsis.IsValid() {
						src = l.Elem()
					}
				}
				v.lib.becomes(t, src, f.Pkg(), a.Pos())
			}
			v.run(a)
			// One that is named here is known already as a function that is named and not called.
			if g := function(v.info, a); signature(v.typeOf(a)) != nil && (g == nil || types.IsInterface(receiverType(g)) || g.Pkg() != nil && g.Pkg().Path() == grpc) {
				v.sites = append(v.sites, &site{info: v.info, by: v.around, fun: v.of(a), at: a.Pos()}) // called there, with arguments that nobody sees
			}
			for _, res := range k.results {
				if res != nil {
					for _, s := range v.of(a) {
						v.add(res, s, a.Pos())
					}
				}
			}
		}
		if f.Pkg() != nil && f.Pkg().Path() == "reflect" && (f.Name() == "Call" || f.Name() == "CallSlice") {
			v.hole(c.Pos(), "calls a function through reflection")
		}
	}
	return k.results
}

func receiverType(f *types.Func) types.Type {
	if recv := f.Signature().Recv(); recv != nil {
		return recv.Type()
	}
	return types.Typ[types.Invalid]
}

// hand passes the arguments of a call to code outside of the repository, with the types that they have here. What that code
// was given in another call can come back from it.
func (v *values) hand(f *types.Func, sig *types.Signature, k *call) {
	who := v.who(f.Pkg())
	if who == "sync" {
		return // it gives back only what the same call gave it, or an interface
	}
	for i, a := range k.args {
		if a != nil && i < sig.Params().Len() {
			t := sig.Params().At(i).Type()
			v.add(v.hub(who, core(t), false), a, k.at)
			if holder(t) {
				v.add(a, v.hub(who, core(t), true), k.at)
			}
		}
	}
	for i, s := range k.results {
		if s != nil {
			v.add(s, v.hub(who, core(sig.Results().At(i).Type()), true), k.at)
		}
	}
}

func first(es []ast.Expr) ast.Expr {
	if len(es) == 0 {
		return nil
	}
	return es[0]
}

func one(s *spot) []*spot {
	if s == nil {
		return nil
	}
	return []*spot{s}
}

func (v *values) hole(at token.Pos, why string) {
	s := single(&spot{unknown: v.r.at(at) + " " + why})
	v.uses = append(v.uses, use{v.around, s, at})
}

func (v *values) convert(c *ast.CallExpr, t types.Type) []*spot {
	if len(c.Args) != 1 {
		return nil
	}
	src := v.typeOf(c.Args[0])
	if b, ok := src.Underlying().(*types.Basic); ok && b.Kind() == types.UnsafePointer && v.holds(t) {
		v.results[c] = []*spot{single(&spot{unknown: v.r.at(c.Pos()) + " makes a function of an unsafe pointer"})}
		return v.results[c]
	}
	if b, ok := src.Underlying().(*types.Basic); ok && b.Kind() == types.UnsafePointer {
		if p, ok := t.Underlying().(*types.Pointer); ok {
			if st, ok := p.Elem().Underlying().(*types.Struct); ok {
				for f := range st.Fields() {
					if v.holds(f.Type()) {
						v.add(v.variable(f), single(&spot{unknown: v.r.at(c.Pos()) + " makes a struct of an unsafe pointer"}), c.Pos())
					}
				}
			}
		}
	}
	v.results[c] = v.of(c.Args[0])
	v.flow(nil, t, c.Args[0])
	return v.results[c]
}

func (v *values) builtin(c *ast.CallExpr, fun ast.Expr) []*spot {
	name := ""
	switch f := fun.(type) {
	case *ast.Ident:
		name = f.Name
	case *ast.SelectorExpr:
		name = f.Sel.Name
	}
	if len(c.Args) == 0 || name == "copy" && len(c.Args) != 2 {
		return nil // it does not compile
	}
	switch name {
	case "append":
		t := v.typeOf(c)
		s := place("")
		v.results[c] = []*spot{s}
		v.flow(s, t, c.Args[0])
		var elem types.Type
		if l, ok := t.Underlying().(interface{ Elem() types.Type }); ok {
			elem = l.Elem()
		}
		for _, a := range c.Args[1:] {
			if c.Ellipsis.IsValid() {
				v.flow(s, t, a)
			} else {
				v.flow(s, elem, a)
			}
		}
	case "copy":
		v.assign(c.Args[0], v.of(c.Args[1]), v.typeOf(c.Args[1]), c.Pos())
	}
	return v.results[c]
}

// many gives each value of an expression that has more than one.
func (v *values) many(e ast.Expr, n int) []*spot {
	out := make([]*spot, n)
	if c, ok := ast.Unparen(e).(*ast.CallExpr); ok {
		copy(out, v.call(c))
	} else if n > 0 { // `v, ok := m[k]`
		s := place("")
		if tuple, ok := v.typeOf(e).(*types.Tuple); ok {
			for _, x := range v.ofFirst(e) {
				v.pass(s, x, tuple.At(0).Type(), e.Pos())
			}
		}
		out[0] = s
	}
	return out
}

// ofFirst is `of` for an expression whose type is a pair, as in `f, ok := m[k]`.
func (v *values) ofFirst(e ast.Expr) []*spot {
	switch e := ast.Unparen(e).(type) {
	case *ast.IndexExpr:
		return v.of(e.X)
	case *ast.UnaryExpr:
		return v.of(e.X)
	case *ast.TypeAssertExpr:
		if t := v.typeOf(e.Type); v.holds(t) {
			return []*spot{v.hub("any", t, true)}
		}
	}
	return nil
}

// declaration reads all that one declaration does with functions. `around` has the function or variable that it belongs to.
func (v *values) declaration(info *types.Info, node ast.Node, owner string, sig *types.Signature) {
	v.info = info
	type level struct {
		node ast.Node
		by   []string
		sig  *types.Signature
		lit  *ast.FuncLit
	}
	levels := []level{{node, []string{owner}, sig, nil}}
	v.around, v.within = levels[0].by, nil
	var stack []ast.Node
	ast.Inspect(node, func(x ast.Node) bool {
		if x == nil {
			top := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			if len(levels) > 1 && levels[len(levels)-1].node == top {
				levels = levels[:len(levels)-1]
				v.around, v.within = levels[len(levels)-1].by, levels[len(levels)-1].lit
			}
			return true
		}
		stack = append(stack, x)
		switch x := x.(type) {
		case *ast.FuncLit:
			s := v.literal(x)
			by := levels[len(levels)-1].by
			if s.name != owner {
				by = append(slices.Clone(by), s.name)
			}
			levels = append(levels, level{x, by, s.sig, x})
			v.around, v.within = by, x
		case *ast.AssignStmt:
			v.assignment(x.Lhs, x.Rhs)
		case *ast.ValueSpec:
			var lhs []ast.Expr
			for _, n := range x.Names {
				lhs = append(lhs, n)
			}
			v.assignment(lhs, x.Values)
		case *ast.ReturnStmt:
			rs := levels[len(levels)-1].sig
			if rs == nil {
				break
			}
			if tuple, ok := v.typeOf(first(x.Results)).(*types.Tuple); ok {
				vals := v.many(x.Results[0], tuple.Len())
				for i := range min(tuple.Len(), rs.Results().Len()) {
					v.into(rs.Results().At(i), one(vals[i]), tuple.At(i).Type(), x.Pos())
				}
				break
			}
			for i, e := range x.Results {
				if i < rs.Results().Len() {
					v.into(rs.Results().At(i), v.of(e), v.typeOf(e), e.Pos())
				}
			}
		case *ast.SendStmt:
			if c, ok := v.typeOf(x.Chan).Underlying().(*types.Chan); ok {
				v.assignTo(v.of(x.Chan), c.Elem(), x.Value)
			}
		case *ast.CallExpr:
			v.call(x)
		case *ast.CompositeLit:
			v.composite(x)
		case *ast.SelectorExpr:
			if sel := v.info.Selections[x]; sel != nil && sel.Kind() == types.MethodVal {
				v.receiver(sel.Obj().(*types.Func), x)
			}
		case *ast.TypeSwitchStmt:
			for _, c := range x.Body.List {
				c := c.(*ast.CaseClause)
				if o, ok := v.info.Implicits[c].(*types.Var); ok && len(c.List) == 1 && v.holds(o.Type()) {
					v.both(v.variable(o), v.hub("any", o.Type(), true), c.Pos())
				}
			}
		case *ast.RangeStmt:
			v.ranges(x)
		}
		return true
	})
}

func (v *values) into(o *types.Var, vals []*spot, src types.Type, at token.Pos) {
	if o.IsField() && o.Pkg() != nil && !v.read[o.Pkg()] {
		v.lib.becomes(o.Type(), src, o.Pkg(), at)
	}
	var s *spot
	if v.holds(o.Type()) {
		s = v.variable(o)
	}
	v.flows(s, o.Type(), vals, src, at)
}

func (v *values) assignTo(places []*spot, t types.Type, e ast.Expr) {
	if len(places) == 0 {
		v.flow(nil, t, e)
	}
	for _, p := range places {
		v.flow(p, t, e)
	}
}

func (v *values) assignment(lhs, rhs []ast.Expr) {
	switch {
	case len(rhs) == len(lhs):
		for i, l := range lhs {
			if x, ok := ast.Unparen(l).(*ast.IndexExpr); ok { // a key can be a function in an interface
				if m, ok := v.typeOf(x.X).Underlying().(*types.Map); ok {
					v.flow(nil, m.Key(), x.Index)
				}
			}
			v.assign(l, v.of(rhs[i]), v.typeOf(rhs[i]), rhs[i].Pos())
		}
	case len(rhs) == 1:
		vals := v.many(rhs[0], len(lhs))
		tuple, _ := v.typeOf(rhs[0]).(*types.Tuple)
		for i, l := range lhs {
			if tuple != nil && i < tuple.Len() {
				v.assign(l, one(vals[i]), tuple.At(i).Type(), rhs[0].Pos())
			} else if tuple == nil && i == 0 {
				v.assign(l, one(vals[0]), v.typeOf(rhs[0]), rhs[0].Pos())
			}
		}
	}
}

func (v *values) composite(l *ast.CompositeLit) {
	t := v.typeOf(l)
	if p, ok := t.Underlying().(*types.Pointer); ok {
		t = p.Elem()
	}
	st, ok := t.Underlying().(*types.Struct)
	if !ok {
		if !v.holds(t) { // the elements can go into an interface, or be of another struct type
			for _, e := range l.Elts {
				if kv, ok := e.(*ast.KeyValueExpr); ok {
					v.flow(nil, v.elem(l, true), kv.Key)
					e = kv.Value
				}
				v.flow(nil, v.elem(l, false), e)
			}
		}
		return
	}
	for i, e := range l.Elts {
		var f *types.Var
		if kv, ok := e.(*ast.KeyValueExpr); ok {
			if k, ok := kv.Key.(*ast.Ident); ok {
				f, _ = v.info.Uses[k].(*types.Var)
			}
			e = kv.Value
		} else if i < st.NumFields() {
			f = st.Field(i)
		}
		if f != nil {
			v.into(f, v.of(e), v.typeOf(e), e.Pos())
		}
	}
}

func (v *values) ranges(x *ast.RangeStmt) {
	t := v.typeOf(x.X)
	if sig := signature(t); sig != nil {
		// The loop calls it with its body as the argument.
		body := single(&spot{name: v.around[len(v.around)-1], lit: v.within})
		if sig.Params().Len() == 1 {
			body.sig = signature(sig.Params().At(0).Type())
		}
		arg := place("")
		v.add(arg, body, x.Pos())
		for _, s := range v.of(x.X) {
			v.called(s, &call{args: []*spot{arg}, at: x.Pos(), done: map[*spot]bool{}})
		}
		v.run(x.X)
		v.sites = append(v.sites, &site{info: v.info, by: v.around, fun: v.of(x.X), at: x.Pos()})
		for i, e := range []ast.Expr{x.Key, x.Value} {
			if e != nil && body.sig != nil && i < body.sig.Params().Len() {
				if p := body.sig.Params().At(i); v.holds(p.Type()) {
					for _, s := range v.of(x.X) { // code outside of the repository can take it out of what it was given
						v.add(v.variable(p), s, x.Pos())
					}
					v.assign(e, one(v.variable(p)), p.Type(), x.Pos())
				}
			}
		}
		return
	}
	vals := v.of(x.X)
	key, elem := types.Type(nil), types.Type(nil)
	u := t.Underlying()
	if p, ok := u.(*types.Pointer); ok {
		u = p.Elem().Underlying()
	}
	switch u := u.(type) {
	case *types.Map:
		key, elem = u.Key(), u.Elem()
	case *types.Chan:
		key = u.Elem()
	case interface{ Elem() types.Type }:
		elem = u.Elem()
	}
	if x.Key != nil && key != nil {
		v.assign(x.Key, vals, key, x.Pos())
	}
	if x.Value != nil && elem != nil {
		v.assign(x.Value, vals, elem, x.Pos())
	}
}

// methods joins what implements a method of an interface with it.
func (v *values) methods(m, impl *types.Func) {
	a, b := v.function(m, false), v.function(impl, false)
	if a.sig.Params().Len() != b.sig.Params().Len() || a.sig.Results().Len() != b.sig.Results().Len() {
		return
	}
	for i := range a.sig.Params().Len() {
		if p := a.sig.Params().At(i); v.holds(p.Type()) {
			v.pass(v.param(b, i), v.param(a, i), p.Type(), impl.Pos())
		}
	}
	for i := range a.sig.Results().Len() {
		if p := a.sig.Results().At(i); v.holds(p.Type()) {
			v.pass(v.variable(p), v.variable(b.sig.Results().At(i)), p.Type(), impl.Pos())
		}
	}
}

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
	var parts []string                                           // code whose uses are to be printed
	from := map[string]map[string]bool{"uses": {}, "can-be": {}} // where a link of code that does not compile can be missing
	print := func(rel, by string, to *spot, at token.Pos) {
		if takes[to] && rel == "uses" {
			rel = "takes"
		}
		if to == v.lost {
			from[rel][by] = true
			return
		}
		if to.unknown != "" {
			v.r.emit(line{Rel: rel, From: by, Hole: to.unknown, Among: storable})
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
	for len(parts)+len(todo) > 0 {
		if n := len(parts); n > 0 {
			by := parts[n-1]
			parts = parts[:n-1]
			for _, u := range runs[by] {
				if u.s.name != "" || u.s.unknown != "" {
					print("uses", by, u.s, u.at)
				} else {
					through(u.s, func(s *spot, _ token.Pos) { print("uses", by, s, u.at) })
				}
			}
			continue
		}
		s := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		through(s, func(f *spot, at token.Pos) { print("can-be", s.name, f, at) })
	}
	v.calls()
	if v.lost != nil {
		v.lostHoles(from)
	}
}

// client gives a method of a client of Connect that is kept. It has a name of its own, because only the value knows for
// which operation it is: `New.(CallUnary)`.
func (v *values) client(f *types.Func, e *ast.SelectorExpr) *spot {
	s := v.clients[e]
	if s == nil {
		s = single(&spot{name: v.around[0] + ".(" + f.Name() + ")", fn: f.Origin(), sig: f.Origin().Signature(), sent: v.r.sent[e]})
		v.clients[e] = s
	}
	return s
}

// calls looks at each call that does not name its function. If that can be one that an extension asked for, or one that
// sends with gRPC, the call is where the arguments are.
func (v *values) calls() {
	kept := map[string]bool{}
	for l := range v.r.kept {
		kept[v.r.lits[l].name] = true
	}
	for _, s := range v.sites {
		by := []string{}
		for i, b := range s.by {
			if i == 0 || kept[b] {
				by = append(by, b)
			}
		}
		done := map[string]bool{}
		var call func(f *spot, fn *types.Func, seen map[*types.Func]bool)
		call = func(f *spot, fn *types.Func, seen map[*types.Func]bool) {
			if fn == nil || seen[fn] {
				return
			}
			seen[fn] = true
			for _, i := range v.impls[fn] {
				call(f, i, seen)
			}
			args, known := v.arguments(s, f)
			if n := v.r.name(fn); v.r.wanted(n) && !done[n] && !(s.call != nil && function(s.info, s.call.Fun) == fn) {
				done[n] = true
				if !known {
					args = nil
				}
				for _, b := range by {
					v.r.call(s.info, b, fn, s.at, args)
				}
			}
			if i, ok := methodArg[fn.Name()]; ok && fn.Pkg() != nil && fn.Pkg().Path() == grpc && (s.call == nil || function(s.info, s.call.Fun) == nil) && !done["sends"] {
				done["sends"] = true
				op := ""
				if known && i < len(args) {
					op, _ = text(s.info, args[i])
				}
				for _, b := range by {
					if op != "" {
						v.r.emit(line{Rel: "sends", From: b, To: strings.TrimPrefix(op, "/"), At: v.r.at(s.at)})
					} else {
						v.r.hole("sends", b, "", v.r.at(s.at)+" sends an operation whose name is computed")
					}
				}
			}
		}
		for _, p := range s.fun {
			for f := range p.has {
				if f.unknown == "" {
					call(f, f.fn, map[*types.Func]bool{})
					continue
				}
				why := v.r.at(s.at) + " calls a function that is not known"
				for _, w := range v.r.wants {
					if v.r.storedWanted(w) {
						v.r.lostCall(w, why)
					}
				}
				if s.sig != nil && s.sig.Variadic() && isType(s.sig.Params().At(s.sig.Params().Len()-1).Type().Underlying().(*types.Slice).Elem(), grpc, "CallOption") {
					for _, b := range by {
						v.r.hole("sends", b, "", why)
					}
				}
			}
		}
	}
}

// arguments gives those of a call of f, without the receiver. It is false if the call does not write each of them.
func (v *values) arguments(s *site, f *spot) ([]ast.Expr, bool) {
	if s.call == nil || s.call.Ellipsis.IsValid() {
		return nil, false
	}
	args := s.call.Args
	if len(args) == 1 {
		if _, ok := s.info.TypeOf(args[0]).(*types.Tuple); ok {
			return nil, false
		}
	}
	if f.expr {
		if len(args) == 0 {
			return nil, false
		}
		args = args[1:]
	}
	return args, true
}

// storedWanted says whether a function that an extension asked for is kept as a value somewhere.
func (r *reader) storedWanted(w string) bool {
	for n := range r.stored {
		if isNamed(n, w) {
			return true
		}
	}
	return false
}

// empty says that nothing is put into a place. If some code does not compile, that is not known.
func (v *values) empty(s *spot) bool { return len(s.has) == 0 && (v.lost == nil || s.name == "") }

// places gives each place that has a name.
func (v *values) places() []*spot {
	var all []*spot
	for _, s := range v.vars {
		if s.name != "" {
			all = append(all, s)
		}
	}
	for _, h := range v.hubs {
		for _, d := range h.all {
			all = append(all, d.s)
		}
	}
	return all
}

// A package that does not compile can put functions into places of whole packages, and can call what is there. So a link
// between two whole packages can be missing because of it: it fills a field of one with a function of the other.
//
// What it can touch is in the packages that it imports, maybe through others: each field, variable and result there, and
// each parameter. `lost` is put into all of these, and goes on from there like a function. Each place and each function
// where it arrives gets a hole. What it can lead to is what the broken package names, what is in it, and what is kept
// anywhere.

// lose says that code that does not compile can put something into a place, and can call what is in it.
func (v *values) lose(s *spot) {
	s.strange = true
	v.add(s, v.lost, token.NoPos)
}

// loseParams says that code that does not compile can call a function.
func (v *values) loseParams(f *spot) {
	if f.sig == nil || f.fn != nil && v.outer(f.fn) {
		return
	}
	for i := range f.sig.Params().Len() {
		if v.holds(f.sig.Params().At(i).Type()) {
			v.add(v.param(f, i), v.lost, token.NoPos)
		}
	}
}

// loseAll finds what the broken packages can touch.
func (v *values) loseAll() {
	seen := map[*types.Package]bool{}
	variable := func(o *types.Var) {
		if v.holds(o.Type()) {
			v.lose(v.variable(o))
		}
	}
	signature := func(f *types.Func) {
		if v.outer(f) && !types.IsInterface(receiverType(f)) {
			return // what it is given is in a place of its module
		}
		s := v.function(f, false)
		for i := range s.sig.Params().Len() {
			if v.holds(s.sig.Params().At(i).Type()) {
				v.lose(v.param(s, i))
			}
		}
		for r := range s.sig.Results().Variables() {
			variable(r)
		}
	}
	fits := false
	for _, b := range v.broken {
		fits = fits || v.r.broken[b].types
		all, _ := v.r.reach(b)
		for _, p := range all {
			if p.Types == nil || seen[p.Types] {
				continue
			}
			seen[p.Types] = true
			for _, n := range p.Types.Scope().Names() {
				switch o := p.Types.Scope().Lookup(n).(type) {
				case *types.Var:
					variable(o)
				case *types.Func:
					signature(o)
				case *types.TypeName:
					t, ok := o.Type().(*types.Named)
					if !ok || o.IsAlias() {
						continue
					}
					v.eachField(t.Underlying(), variable)
					for m := range t.Methods() {
						signature(m)
					}
					if it, ok := t.Underlying().(*types.Interface); ok {
						for m := range it.ExplicitMethods() {
							signature(m)
						}
					}
				}
			}
		}
	}
	for m := range v.r.dynamic {
		if fits { // a type of the package can have this method, with other results
			signature(m)
		}
	}
	for _, h := range v.hubs {
		for _, d := range h.all {
			v.lose(d.s)
		}
	}
}

// eachField visits the fields of a struct, and of those that are written inside of it.
func (v *values) eachField(t types.Type, visit func(*types.Var)) {
	switch t := t.(type) {
	case *types.Struct:
		for f := range t.Fields() {
			visit(f)
			v.eachField(f.Type(), visit)
		}
	case interface{ Elem() types.Type }:
		v.eachField(t.Elem(), visit)
	}
}

// folderOf gives the package that a name starts with.
func folderOf(name string) string {
	for _, place := range []string{"any", "given"} { // the rest of these names is a type
		if strings.HasPrefix(name, place+".(") || strings.HasPrefix(name, place+"/") {
			return place
		}
	}
	i := strings.LastIndexByte(name, '/') + 1
	if j := strings.IndexByte(name[i:], '.'); j >= 0 {
		return name[:i+j]
	}
	return name
}

// lostHoles says where links of functions as values can be missing. `from` has the names where one can start.
func (v *values) lostHoles(from map[string]map[string]bool) {
	r := v.r
	why := r.broken[v.broken[0]].why
	if n := len(v.broken) - 1; n > 0 {
		why = fmt.Sprintf("%s (and %d packages more)", why, n)
	}
	v.lib.lostHoles(why)
	why += ". So a function that is kept somewhere can be missing"
	kept := set{}
	for _, s := range v.places() {
		kept[last(s.name)] = true
	}
	for f := range r.stored {
		kept[last(f)] = true
	}
	for _, l := range r.lits {
		kept[last(l.name)] = true
	}
	for _, s := range v.clients {
		kept[last(s.name)] = true
	}
	var own []string
	for _, p := range v.broken {
		own = append(own, r.folder(p)...)
	}
	mine := r.group("packages that do not compile in "+r.unit, slices.Clone(own), nil)
	outside := []string{"any", "given"}
	to := []string{mine, r.group("functions that are kept in "+r.unit, nil, kept), r.group("places for functions of any code in "+r.unit, outside, nil)}
	for _, p := range v.broken {
		all, known := r.reach(p)
		var under []string
		if known {
			for _, q := range all {
				under = append(under, r.folder(q)...)
			}
		}
		if g := r.group("what "+p.PkgPath+" in "+r.unit+" can keep", under, spelled(p)); g != "" {
			to = append(to, g)
		} else {
			to = []string{""} // it can be anything
			break
		}
	}
	for _, rel := range []string{"uses", "can-be"} {
		starts := []string{mine}
		if rel == "can-be" {
			starts = append(starts, r.group("places for functions of any code in "+r.unit, outside, nil))
		}
		if len(from[rel]) > 0 {
			words, under := set{}, []string{}
			for n := range from[rel] {
				words[last(n)] = true
				under = append(under, folderOf(n))
			}
			starts = append(starts, r.group("where a function can be missing for "+rel+" in "+r.unit, under, words))
		}
		for _, a := range starts {
			for _, b := range to {
				r.emit(line{Rel: rel, FromAmong: a, Among: b, Hole: why})
			}
		}
	}
}

// functions reads what the code does with functions as values, and implements links the methods of interfaces too, because
// functions go through both.
func (r *reader) functions() {
	v := &values{r: r, read: map[*types.Package]bool{}, modules: map[*types.Package]string{}, vars: map[*types.Var]*spot{},
		names: map[*types.Var]string{}, scanned: map[*types.Package]bool{}, funcs: map[*types.Func]*spot{}, exprs: map[*types.Func]*spot{},
		lits: map[*ast.FuncLit]*spot{}, results: map[*ast.CallExpr][]*spot{}, hubs: map[string]*hub{},
		aligned: map[[2]types.Type]bool{}, edges: map[[2]*spot]bool{}, outside: map[*spot]bool{}, others: map[*types.Named]bool{},
		made: map[*ast.CompositeLit]*spot{}, full: map[*types.TypeParam]bool{}}
	v.params, v.written = map[*spot]*spot{}, map[*spot]bool{}
	v.clients, v.impls = map[ast.Expr]*spot{}, map[*types.Func][]*types.Func{}
	v.broken, _ = r.brokenHere()
	if len(v.broken) > 0 {
		v.lost = single(&spot{unknown: "code that does not compile"})
	}
	v.instances()
	for _, p := range r.pkgs {
		v.read[p.Types] = true
	}
	for _, p := range r.all {
		if p.Module != nil {
			v.modules[p.Types] = p.Module.Path
		}
	}
	v.lib = newLibrary(v)
	r.each(func(p *packages.Package, node ast.Node, owner types.Object) {
		var sig *types.Signature
		if f, ok := owner.(*types.Func); ok {
			sig = f.Signature()
			for i := range sig.Params().Len() {
				v.param(v.function(f, false), i)
			}
		}
		v.declaration(p.TypesInfo, node, r.name(owner), sig)
	})
	for _, p := range r.pkgs {
		for _, f := range p.Syntax {
			for _, d := range f.Decls {
				if d, ok := d.(*ast.GenDecl); ok && d.Tok == token.VAR {
					for _, s := range d.Specs {
						s := s.(*ast.ValueSpec)
						v.info = p.TypesInfo
						var lhs []ast.Expr
						for i, n := range s.Names {
							lhs = append(lhs, n)
							v.around = []string{r.name(types.NewVar(n.Pos(), p.Types, n.Name, nil))}
							if len(s.Values) == len(s.Names) {
								v.assignment(lhs[i:], s.Values[i:i+1])
							}
						}
						if len(s.Values) != len(s.Names) {
							v.assignment(lhs, s.Values)
						}
					}
				}
			}
		}
	}
	if v.lost != nil {
		// A value of a function type can become an interface in the code that does not compile.
		for _, p := range r.all {
			for _, n := range p.Types.Scope().Names() {
				if t, ok := p.Types.Scope().Lookup(n).(*types.TypeName); ok && !t.IsAlias() && v.holds(t.Type()) {
					if n := named(t.Type()); n != nil && n.NumMethods() > 0 {
						v.hub("any", n, false)
					}
				}
			}
		}
	}
	r.implementations(v)
	v.strangers()
	if v.lost != nil {
		v.loseAll()
	}
	v.solve()
	v.links()
}

// onlyCalled gives the parameters that nothing keeps: their function calls them, or hands them on to such a parameter. Then
// each caller that hands a function over is known, and it gets a link to it here. So who comes to the function from a
// caller does not need the way through the parameter, which has what every other caller hands over. Only a question that
// starts at the function does, and `takes` leads from it to the parameter.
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
	// A function without a name that is called where it is written, as in `go func() { … }()`, is a part of the one around it.
	inside := map[string]bool{}
	for _, l := range v.lits {
		inside[l.name] = len(l.out) == 0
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
				if u.by[0] != owner || slices.ContainsFunc(u.by[1:], func(l string) bool { return !inside[l] }) {
					return false
				}
			}
			for _, o := range s.out {
				if o.name != "" {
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

// strangers joins methods that take or give functions with code outside of the repository: that code can call them through
// an interface of its own, and can implement an interface of the repository.
func (v *values) strangers() {
	type name struct{ pkg, name string }
	mine, asked := map[name][]*types.Func{}, map[name][]*types.Func{} // methods with a body, and those of interfaces
	add := func(to map[name][]*types.Func, f *types.Func) {
		for _, l := range []*types.Tuple{f.Signature().Params(), f.Signature().Results()} {
			for p := range l.Variables() {
				if v.holds(p.Type()) {
					to[name{scope(f), f.Name()}] = append(to[name{scope(f), f.Name()}], f)
					return
				}
			}
		}
	}
	for f := range v.r.bodies {
		if f.Signature().Recv() != nil {
			add(mine, f)
		}
	}
	for m := range v.r.dynamic {
		if !v.outer(m) {
			add(asked, m)
		}
	}
	for _, p := range v.r.all {
		if p.Types == nil || v.read[p.Types] {
			continue
		}
		for _, n := range p.Types.Scope().Names() {
			t, ok := p.Types.Scope().Lookup(n).(*types.TypeName)
			if !ok || t.IsAlias() {
				continue
			}
			theirs, ok := t.Type().(*types.Named)
			if !ok {
				continue
			}
			if it, ok := theirs.Underlying().(*types.Interface); ok {
				for m := range it.Methods() {
					for _, f := range mine[name{scope(m), m.Name()}] {
						if n := named(f.Signature().Recv().Type()); n != nil && method(n, types.NewMethodSet(types.NewPointer(n)), it, m) != nil {
							s := v.function(f, false)
							v.foreign(v.who(p.Types), s, s.sig, false)
						}
					}
				}
				continue
			}
			for _, fs := range asked {
				if o, _, _ := types.LookupFieldOrMethod(types.NewPointer(theirs), false, fs[0].Pkg(), fs[0].Name()); o == nil {
					continue
				}
				for _, m := range fs {
					it, _ := m.Signature().Recv().Type().Underlying().(*types.Interface)
					if it != nil && method(theirs, types.NewMethodSet(types.NewPointer(theirs)), it, m) != nil {
						s := v.function(m, false)
						v.foreign(v.who(p.Types), s, s.sig, true)
					}
				}
			}
		}
	}
}

// scope gives the package that the name of a method belongs to, which matters only if it is not exported.
func scope(f *types.Func) string {
	if f.Exported() || f.Pkg() == nil {
		return ""
	}
	return f.Pkg().Path()
}
