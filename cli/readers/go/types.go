package main

import (
	"fmt"
	"go/token"
	"go/types"
	"path/filepath"
	"sync"

	"golang.org/x/tools/go/ssa"
)

// A type parameter is a place too: it holds each type that somebody gives for it. So a function with type parameters has its steps once.

func typePlace(o types.Object, i int) Name {
	n := Name{o.Pkg().Path(), o.Name(), fmt.Sprintf("%s.%s type %d", o.Pkg().Path(), o.Name(), i)}
	if f, ok := o.(*types.Func); ok {
		n.Text = fmt.Sprintf("%s type %d", f.Origin().FullName(), i)
	}
	return n
}

// generics says which types each type parameter of this package can be, and what this package gives to those of others.
func (w *writer) generics() {
	add := func(o types.Object, l *types.TypeParamList) {
		for i := range l.Len() {
			w.params[l.At(i)] = typePlace(o, i)
		}
	}
	for _, o := range w.info.Defs {
		switch o := o.(type) {
		case *types.TypeName:
			if n, ok := o.Type().(*types.Named); ok && !o.IsAlias() {
				add(o, n.TypeParams())
			} else if a, ok := o.Type().(*types.Alias); ok {
				add(o, a.TypeParams())
			}
		case *types.Func:
			s := o.Signature()
			add(o, s.TypeParams())
			if v := s.Recv(); v != nil && s.RecvTypeParams().Len() > 0 {
				if n := named(v.Type()); n != nil {
					add(n.Obj(), s.RecvTypeParams())
				}
			}
		}
	}
	for _, id := range inOrder(w.info.Instances) {
		in, o := w.info.Instances[id], w.info.Uses[id]
		if o == nil || o.Pkg() == nil {
			continue
		}
		for i := range in.TypeArgs.Len() {
			w.give(typePlace(o, i), in.TypeArgs.At(i))
		}
		if a, ok := types.Unalias(in.Type).(*types.Named); ok && a.Obj() != o && a.Obj().Pkg() != nil { // an alias with parameters is another type
			for i := range a.TypeArgs().Len() {
				w.give(typePlace(a.Obj(), i), a.TypeArgs().At(i))
			}
		}
	}
}

const pointer = " pointer"

// give says that a type parameter can be this type. It has a second place with the pointers to it.
func (w *writer) give(d Name, t types.Type) {
	w.has(t, nil)
	w.has(types.NewPointer(t), nil)
	w.typeTo(d, t)
	w.typeTo(d.sub(pointer), types.NewPointer(t))
	if p, ok := types.Unalias(t).(*types.TypeParam); ok {
		if q, ok := w.params[p]; ok {
			w.copy(d.sub(pointer), q.sub(pointer))
		}
	}
	w.show(d, t)
}

// show says what somebody with reflection finds in a value of this type, if nothing else is known of the value.
func (w *writer) show(d Name, t types.Type) {
	if w.rich(t) {
		w.is(d, Val{IsVal: ValObj, Obj: Obj{w.content(t), 0}})
	}
}

// under is the type behind a name. For a type parameter it is the one that all its types have, if there is one.
func under(t types.Type) types.Type {
	u := t.Underlying()
	if _, ok := types.Unalias(t).(*types.TypeParam); !ok {
		return u
	}
	var one types.Type
	var in func(t types.Type) bool
	in = func(t types.Type) bool {
		switch t := t.(type) {
		case *types.Union:
			for x := range t.Terms() {
				if !in(x.Type()) {
					return false
				}
			}
			return true
		}
		if i, ok := t.Underlying().(*types.Interface); ok {
			for e := range i.EmbeddedTypes() {
				if !in(e) {
					return false
				}
			}
			return true
		}
		if one == nil {
			one = t.Underlying()
		}
		return types.Identical(one, t.Underlying())
	}
	if in(u) && one != nil {
		return one
	}
	return u
}

func named(t types.Type) *types.Named {
	if p, ok := types.Unalias(t).(*types.Pointer); ok {
		t = p.Elem()
	}
	n, _ := types.Unalias(t).(*types.Named)
	return n
}

// typeTo says that what is at d can have this type.
func (w *writer) typeTo(d Name, t types.Type) {
	deep := 0
	u := types.Unalias(t)
	for {
		p, ok := u.(*types.Pointer)
		if !ok {
			break
		}
		u, deep = types.Unalias(p.Elem()), deep+1
	}
	if p, ok := u.(*types.TypeParam); ok {
		q, ok := w.params[p]
		switch {
		case !ok:
			w.dark(d, "the type parameter "+p.String()+" has no owner")
		case deep == 0:
			w.copy(d, q)
		case deep == 1:
			w.copy(d, q.sub(pointer))
		}
		return // a pointer to a pointer has no methods
	}
	if !types.IsInterface(t) {
		w.inst(d, t)
	}
}

// inst says that a value of this type gets into an interface, and which functions its methods are.
func (w *writer) inst(to Name, t types.Type) {
	s := typeName(t)
	w.is(to, Val{IsVal: ValInst, Inst: s})
	if w.impls[s] {
		return
	}
	w.impls[s] = true
	ms := types.NewMethodSet(t)
	for i := range ms.Len() {
		f := ms.At(i).Obj().(*types.Func)
		n := funcName(f)
		if r := f.Signature().Recv().Type(); types.IsInterface(r) || holds(r) && !types.Identical(r, t) || len(ms.At(i).Index()) > 1 && !w.own(f.Pkg()) && named(t) != nil && w.own(named(t).Obj().Pkg()) {
			// The last one: a type of the project with a struct of a library inside, such as a router. What the library keeps is at that one.
			n = w.through(s, t, ms.At(i), f)
		}
		w.unit.Impls = append(w.unit.Impls, Impl{s, f.Name(), n})
	}
}

// holds says if a method on this type gets something with its receiver. A struct gives nothing: each field of it is asked for by its type.
func holds(t types.Type) bool {
	if p, ok := types.Unalias(t).(*types.Pointer); ok {
		t = p.Elem()
	}
	return structOf(t) == nil && named(t) != nil && !types.IsInterface(t) && carries(t)
}

// has says what code outside can have as a value of this type, for the receiver of its methods (`valuesOf` in Ir/Only.lean). Nil: nobody knows.
func (w *writer) has(t types.Type, x *Name) {
	if !holds(t) || types.NewMethodSet(t).Len() == 0 {
		return
	}
	if d := (Name{"", "", "values of " + typeName(t)}); x == nil {
		w.is(d, libVal)
	} else {
		w.copy(d, *x)
	}
}

// through makes the function that Go makes for a method of something inside: of a field that is embedded, or behind an address. It hands the call on.
func (w *writer) through(s string, t types.Type, sel *types.Selection, f *types.Func) Name {
	n := Name{w.unit.Name, "", s + "." + f.Name() + " (by its field)"}
	on := n.sub("(0)")
	for _, i := range sel.Index()[:len(sel.Index())-1] {
		if p, ok := t.Underlying().(*types.Pointer); ok {
			t = p.Elem()
		}
		v := structOf(t).Field(i)
		on = w.field(v, typeName(t), "any")
		t = v.Type()
	}
	r := f.Signature().Recv().Type()
	_, have := types.Unalias(t).(*types.Pointer)
	_, want := types.Unalias(r).(*types.Pointer)
	to := Callee{IsCallee: CalleeKnown, Known: funcName(f)}
	switch x := n.sub(" receiver"); {
	case types.IsInterface(r):
		to = Callee{IsCallee: CalleeMethod, Method: Method{on, funcName(f)}}
	case !have && (want || arrayOf(t) != nil):
		w.is(x, Val{IsVal: ValObj, Obj: Obj{on, 0}})
		w.laid(on, t, false)
		on = x
	case have && !want && arrayOf(r) == nil:
		w.load(x, on, "")
		on = x
	}
	w.wrap(n, f, 1, func(ps []Name) (Callee, []Name) { return to, append([]Name{on}, ps[1:]...) })
	return n
}

// wrap makes a function that Go makes too, and that no source has: it hands what it gets to another one.
func (w *writer) wrap(n Name, f *types.Func, recv int, to func([]Name) (Callee, []Name)) {
	d := Fn{Name: n, Line: w.at(f.Pos()), Method: true}
	w.form(n, f.Signature(), receiver(f.Signature()))
	for i := range f.Signature().Params().Len() + recv {
		q := n.sub(fmt.Sprintf("(%d)", i))
		if i >= recv {
			q = ofType(q, f.Signature().Params().At(i-recv).Type())
		}
		d.Params = append(d.Params, q)
	}
	for i := range f.Signature().Results().Len() {
		d.Outs = append(d.Outs, ofType(n.sub(fmt.Sprintf(" result %d", i)), f.Signature().Results().At(i).Type()))
	}
	callee, args := to(d.Params)
	w.unit.Fns = append(w.unit.Fns, d)
	w.calls(Call{Site: Name{w.unit.Name, n.Text, ""}, Callee: callee, Args: args, Outs: d.Outs})
}

// aView is the word of an object that is no variable and no list (`viewWord` in Ir/Only.lean): what reflection finds in a value, or any struct of a type.
const aView = " view"

// content is an object with all that reflection finds in a value of this type: what is in its fields, and the type of each part. Reflection calls no
// method of a field that is not exported, but for what is in an embedded one.
func (w *writer) content(t types.Type) Name {
	if n, ok := w.insides.At(t).(Name); ok {
		return n
	}
	n := Name{w.unit.Name, aView, fmt.Sprintf("inside %s ~%d", typeName(t), w.insides.Len())}
	if p := homeOf(t); p != "" { // what is in a field is the same for each package, so one object is enough for all of them
		n = Name{p, aView, "inside " + typeName(t)}
	}
	w.insides.Set(t, n)
	w.parts(n, t, cell{})
	return n
}

// homeOf is the package of the first type with a name in this one. It is none if another type can have the same text: one with type arguments, or one that a function has.
func homeOf(t types.Type) string {
	switch t := types.Unalias(t).(type) {
	case *types.Named:
		if o := t.Obj(); o.Pkg() != nil && o.Parent() == o.Pkg().Scope() && t.TypeArgs().Len() == 0 && t.TypeParams().Len() == 0 {
			return o.Pkg().Path()
		}
	case *types.Pointer:
		return homeOf(t.Elem())
	case *types.Slice:
		return homeOf(t.Elem())
	case *types.Array:
		return homeOf(t.Elem())
	case *types.Chan:
		return homeOf(t.Elem())
	case *types.Map:
		_, basic := types.Unalias(t.Key()).(*types.Basic)
		if basic || homeOf(t.Key()) != "" {
			return homeOf(t.Elem())
		}
	}
	return ""
}

// parts: at says where the value is, if that is known.
func (w *writer) parts(o Name, t types.Type, at cell) {
	all, fields := o.sub("[*]"), o.sub(" fields") // what a library writes into the fields (`inside` in Ir/Only.lean)
	part := func(t types.Type, hidden bool, x *Name) {
		if !hidden && !types.IsInterface(t) && w.ownMethod(t) {
			w.has(t, x)
			w.has(types.NewPointer(t), nil)
			w.typeTo(all, t)
			w.typeTo(all, types.NewPointer(t))
		} else if p, ok := types.Unalias(t).(*types.TypeParam); ok {
			w.typeTo(all, p)
			w.typeTo(all, types.NewPointer(p))
		}
		w.show(all, t)
		if w.rich(t) {
			w.copy(w.content(t).sub(" fields"), fields)
		}
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for i := range u.NumFields() {
			f, of := u.Field(i), typeName(t)
			// Of a library too: what the project has there, it gave to the library by a call.
			hidden := !f.Exported()
			if hidden && !f.Embedded() {
				continue
			}
			var known *Name
			if structOf(f.Type()) == nil && matters(f.Type()) && !hidden {
				x := w.field(f, of, "any")
				if at.known {
					c := cell{known: true, at: at.at.sub("." + of + "." + f.Name()), field: f, of: of}
					w.meet(c)
					x = c.at
				}
				if arrayOf(f.Type()) != nil {
					w.load(all, w.object(x, int(min(arrayOf(f.Type()).Len(), indexed)), f.Type()), "[*]")
				} else {
					w.copy(all, x)
					known = &x
					if carries(f.Type()) {
						w.copy(w.field(f, of, "far"), fields)
					}
				}
			}
			part(f.Type(), hidden, known)
		}
	case *types.Pointer:
		part(u.Elem(), false, nil)
	case *types.Slice:
		part(u.Elem(), false, nil)
	case *types.Array:
		part(u.Elem(), false, nil)
	case *types.Chan:
		part(u.Elem(), false, nil)
	case *types.Map:
		part(u.Key(), false, nil)
		part(u.Elem(), false, nil)
	}
}

// ownMethod says if a value of this type has a method of the project, or one of an interface that is embedded. All others are code of a library.
func (w *writer) ownMethod(t types.Type) bool {
	ms := types.NewMethodSet(types.NewPointer(t))
	for i := range ms.Len() {
		if f := ms.At(i).Obj().(*types.Func); w.own(f.Pkg()) || types.IsInterface(f.Signature().Recv().Type()) {
			return true
		}
	}
	return false
}

// rich says if reflection can find anything in a value of this type.
func (w *writer) rich(t types.Type) bool {
	if b, ok := w.richly.At(t).(bool); ok {
		return b
	}
	seen := map[types.Type]bool{}
	var in func(t types.Type, top bool) bool
	in = func(t types.Type, top bool) bool {
		if _, ok := types.Unalias(t).(*types.TypeParam); ok || seen[t] {
			return ok && !top
		}
		seen[t] = true
		if !top && (types.IsInterface(t) || w.ownMethod(t)) {
			return true
		}
		switch u := t.Underlying().(type) {
		case *types.Struct:
			for f := range u.Fields() {
				if in(f.Type(), false) {
					return true
				}
			}
		case *types.Pointer:
			return in(u.Elem(), false)
		case *types.Slice:
			return in(u.Elem(), false)
		case *types.Array:
			return in(u.Elem(), false)
		case *types.Chan:
			return in(u.Elem(), false)
		case *types.Map:
			return in(u.Key(), false) || in(u.Elem(), false)
		case *types.Signature:
			return !top
		}
		return false
	}
	b := in(t, true)
	w.richly.Set(t, b)
	return b
}

// boxed says what somebody with reflection finds in a value that gets into an interface.
func (w *writer) boxed(to Name, x ssa.Value) {
	t, at := x.Type(), cell{}
	if u, ok := x.(*ssa.UnOp); ok && u.Op == token.MUL {
		at = w.cell(u.X)
	} else if p, ok := under(t).(*types.Pointer); ok {
		if at = w.cell(x); at.known {
			t = p.Elem()
		}
	}
	if !at.known || structOf(t) == nil {
		w.show(to, x.Type())
	} else if w.rich(t) {
		o := Name{to.Unit, aView, to.Text + " inside"}
		w.is(to, Val{IsVal: ValObj, Obj: Obj{o, 0}})
		w.parts(o, t, at)
	}
}

// matters says if a value of this type can hold or lead to a text, a function or an object with one. A struct of the project, and the address of one, are no
// such values: each field of it is asked for by its type, a method by its name, and where one gets into an interface its type and what is in it are said there.
func matters(t types.Type) bool {
	if b, ok := mattersOf.Load(t); ok {
		return b.(bool)
	}
	b := leads(t, map[types.Type]bool{})
	mattersOf.Store(t, b)
	return b
}

var mattersOf sync.Map

// bare is a type with a name and without a field. It says nothing of itself, and a row can keep something in an object of it.
func bare(t types.Type) bool {
	if _, ok := types.Unalias(t).(*types.Named); !ok {
		return false
	}
	s, ok := t.Underlying().(*types.Struct)
	return ok && s.NumFields() == 0
}

func leads(t types.Type, seen map[types.Type]bool) bool {
	if seen[t] {
		return false
	}
	seen[t] = true
	if p, ok := types.Unalias(t).(*types.TypeParam); ok {
		return !plain(p)
	}
	u := t
	switch t := t.Underlying().(type) {
	case *types.Array:
		if t.Len() == 0 { // the Go tool writes *[0]byte for a pointer to a function of C
			return true
		}
		return leads(t.Elem(), seen)
	case *types.Basic:
		return t.Info()&types.IsString != 0 || t.Kind() == types.UnsafePointer
	case *types.Tuple:
		for v := range t.Variables() {
			if leads(v.Type(), seen) {
				return true
			}
		}
		return false
	case *types.Struct:
		if ownStruct(u) {
			return false
		}
		for f := range t.Fields() {
			if leads(f.Type(), seen) {
				return true
			}
		}
		return false
	case *types.Pointer:
		return bare(t.Elem()) || leads(t.Elem(), seen)
	case *types.Slice:
		return leads(t.Elem(), seen)
	case *types.Chan:
		return leads(t.Elem(), seen)
	case *types.Map:
		return leads(t.Key(), seen) || leads(t.Elem(), seen)
	}
	return true
}

// ownStruct says if a struct is of the project. One without a name is.
func ownStruct(t types.Type) bool {
	n, ok := types.Unalias(t).(*types.Named)
	return !ok || isOwn(n.Obj().Pkg())
}

var isOwn func(*types.Package) bool // it has a unit

// carries says if a function or an object of the project can be in a value of this type. In a text there is none.
func carries(t types.Type) bool {
	if b, ok := carriesOf.Load(t); ok {
		return b.(bool)
	}
	seen := map[types.Type]bool{}
	var in func(t types.Type) bool
	in = func(t types.Type) bool {
		if seen[t] {
			return false
		}
		seen[t] = true
		switch u := t.Underlying().(type) {
		case *types.Basic:
			return u.Kind() == types.UnsafePointer
		case *types.Array:
			return u.Len() == 0 || in(u.Elem()) // the Go tool writes *[0]byte for a pointer to a function of C
		case *types.Slice:
			return in(u.Elem())
		case *types.Pointer:
			return bare(u.Elem()) || in(u.Elem())
		case *types.Chan:
			return in(u.Elem())
		case *types.Map:
			return in(u.Key()) || in(u.Elem())
		case *types.Struct:
			for f := range u.Fields() {
				if in(f.Type()) {
					return true
				}
			}
			return false
		}
		return true
	}
	b := in(t)
	carriesOf.Store(t, b)
	return b
}

var carriesOf sync.Map

// asText says that only the text of what is at x gets to d, whatever a library puts there.
func (w *writer) asText(d, x Name) {
	e := w.fresh(types.Typ[types.String])
	w.is(e, Val{IsVal: ValText})
	w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepJoin, Join: Join{d, x, e}})
}

// texts is an object of a library with nothing but texts in it, also in its parts.
func (w *writer) texts(d Name) {
	o := Name{w.unit.Name, aView, "texts of a library"}
	w.is(d, Val{IsVal: ValObj, Obj: Obj{o, 0}})
	for _, x := range []Name{o, o.sub("[*]")} {
		w.is(x, Val{IsVal: ValObj, Obj: Obj{o, 0}})
		w.is(x, Val{IsVal: ValMix, Mix: []string{"", ""}})
	}
}

// plain says that a type parameter is only for numbers.
func plain(p *types.TypeParam) bool {
	b, ok := under(p).(*types.Basic)
	if ok {
		return b.Info()&types.IsString == 0 && b.Kind() != types.UnsafePointer
	}
	i, ok := p.Constraint().Underlying().(*types.Interface)
	if !ok {
		return false
	}
	var in func(t types.Type) bool
	in = func(t types.Type) bool {
		if u, ok := t.(*types.Union); ok {
			for x := range u.Terms() {
				if !in(x.Type()) {
					return false
				}
			}
			return true
		}
		switch u := t.Underlying().(type) {
		case *types.Basic:
			return u.Info()&types.IsString == 0 && u.Kind() != types.UnsafePointer
		case *types.Interface:
			for e := range u.EmbeddedTypes() {
				if in(e) { // all of them hold, so one is enough
					return true
				}
			}
		}
		return false
	}
	return in(i)
}

func isString(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsString != 0
}

// typeName is one name for each type. With type parameters it is the one of the type without its arguments. Two functions can have types with one name.
func typeName(t types.Type) string {
	t = types.Unalias(t)
	if p, ok := t.(*types.Pointer); ok {
		return "*" + typeName(p.Elem())
	}
	n, ok := t.(*types.Named)
	if !ok {
		return types.TypeString(t, nil)
	}
	n = n.Origin()
	o := n.Obj()
	if o.Pkg() == nil {
		return o.Name()
	}
	s := o.Pkg().Path() + "." + o.Name()
	if o.Parent() != o.Pkg().Scope() {
		p := fset.Position(o.Pos())
		s = fmt.Sprintf("%s@%s:%d:%d", s, filepath.Base(p.Filename), p.Line, p.Column)
	}
	return s
}
