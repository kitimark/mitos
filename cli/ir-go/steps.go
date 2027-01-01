package main

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"strings"
	"sync"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// read gives the steps of these packages. What it imports comes from the compiled files, so nothing else is read from source.
func (r *reader) read(units []string) ([]Unit, error) {
	ps, err := packages.Load(&packages.Config{Dir: r.root, Mode: packages.LoadSyntax | packages.NeedModule}, units...)
	if err != nil {
		return nil, err
	}
	for _, p := range ps {
		if len(p.Errors) > 0 {
			return nil, fmt.Errorf("%s: %v", p.PkgPath, p.Errors[0])
		}
	}
	prog, sp := ssautil.Packages(ps, 0)
	prog.Build()
	var out []Unit
	for i, p := range sp {
		if p == nil {
			return nil, fmt.Errorf("%s has no code", ps[i].PkgPath)
		}
		w := &writer{r: r, prog: prog, pkg: p, info: ps[i].TypesInfo, said: map[said]bool{}, unit: Unit{Name: ps[i].PkgPath}, impls: map[string]bool{}, params: map[*types.TypeParam]Name{}}
		w.generics()
		w.linked(ps[i])
		w.all()
		out = append(out, w.unit)
	}
	return out, nil
}

type writer struct {
	r     *reader
	prog  *ssa.Program
	pkg   *ssa.Package
	unit  Unit
	fn    *ssa.Function
	name  Name
	n     int
	impls map[string]bool
	info  *types.Info
	said  map[said]bool
	// the place with the types that a type parameter can be
	params map[*types.TypeParam]Name
}

func (w *writer) own(p *types.Package) bool { return p != nil && w.r.units[p.Path()] != nil }

func typePlace(o types.Object, i int) Name {
	n := Name{"", o.Name(), fmt.Sprintf("%s.%s type %d", o.Pkg().Path(), o.Name(), i)}
	if f, ok := o.(*types.Func); ok {
		n.Text = fmt.Sprintf("%s type %d", f.Origin().FullName(), i)
	}
	n.Unit = o.Pkg().Path()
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
	for id, in := range w.info.Instances {
		o := w.info.Uses[id]
		if o == nil || o.Pkg() == nil {
			continue
		}
		for i := range in.TypeArgs.Len() {
			w.typeTo(typePlace(o, i), in.TypeArgs.At(i))
		}
	}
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
	if p, ok := types.Unalias(t).(*types.TypeParam); ok {
		if q, ok := w.params[p]; ok {
			w.copy(d, q)
		} else {
			w.is(d, anyVal)
		}
		return
	}
	if u := t; true {
		for {
			p, ok := types.Unalias(u).(*types.Pointer)
			if !ok {
				break
			}
			u = p.Elem()
		}
		if _, ok := types.Unalias(u).(*types.TypeParam); ok {
			w.is(d, anyVal) // no step makes the type of a pointer from the type
			return
		}
	}
	if !types.IsInterface(t) {
		w.inst(d, t)
	}
}

// linked marks the variables that go:linkname names.
func (w *writer) linked(p *packages.Package) {
	for _, f := range p.Syntax {
		for _, g := range f.Comments {
			for _, c := range g.List {
				if s := strings.Fields(c.Text); len(s) > 1 && s[0] == "//go:linkname" {
					if v, ok := p.Types.Scope().Lookup(s[1]).(*types.Var); ok {
						w.is(Name{w.unit.Name, v.Name(), w.unit.Name + "." + v.Name()}, anyVal)
					}
				}
			}
		}
	}
}

// inside says what somebody can find in a value with reflection: each value in it, and the type of each part.
func (w *writer) inside(to Name, x ssa.Value) {
	o := Name{to.Unit, to.Word, to.Text + " inside"}
	all := Name{o.Unit, o.Word, o.Text + "[*]"}
	t, at := x.Type(), cell{}
	if u, ok := x.(*ssa.UnOp); ok && u.Op == token.MUL {
		at = w.cell(u.X)
	} else if p, ok := t.Underlying().(*types.Pointer); ok {
		at, t = w.cell(x), p.Elem()
	}
	some := false
	seen := map[types.Type]bool{}
	var walk func(t types.Type, at cell, top bool)
	walk = func(t types.Type, at cell, top bool) {
		if seen[t] || len(seen) > 200 {
			return
		}
		seen[t] = true
		if !top && !types.IsInterface(t) && types.NewMethodSet(types.NewPointer(t)).Len() > 0 {
			some = true
			w.typeTo(all, t)
			w.typeTo(all, types.NewPointer(t))
		}
		switch u := t.Underlying().(type) {
		case *types.Struct:
			for i := range u.NumFields() {
				f, of := u.Field(i), typeName(t)
				in := cell{}
				if at.known {
					in = at
					in.at.Text += "." + of + "." + f.Name()
				}
				if !isStruct(f.Type()) && matters(f.Type()) {
					some = true
					if in.known {
						w.copy(all, in.at)
						w.join(cell{at: in.at, field: f, of: of})
					} else {
						w.copy(all, w.field(f, of, "any "))
						w.copy(w.field(f, of, "any "), w.field(f, of, "far "))
					}
				}
				walk(f.Type(), in, false)
			}
		case *types.Pointer:
			walk(u.Elem(), cell{}, false)
		case *types.Slice:
			walk(u.Elem(), cell{}, false)
		case *types.Array:
			walk(u.Elem(), cell{}, false)
		case *types.Map:
			walk(u.Key(), cell{}, false)
			walk(u.Elem(), cell{}, false)
		}
	}
	walk(t, at, true)
	if some {
		w.is(to, Val{IsVal: ValObj, Obj: Obj{o, 0}})
	}
}

// given says that a library gets a value that it can keep: in one of its variables, or in a field of one of its types.
func (w *writer) given(p *types.Package, what string, v ssa.Value, at token.Pos) {
	if p == nil || w.own(p) || !matters(v.Type()) {
		return
	}
	w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepCall, Call: Call{Site: Name{w.unit.Name, w.name.Text, w.at(at)}, Callee: Callee{IsCallee: CalleeKnown, Known: Name{p.Path(), "", "set " + what}}, Args: []Name{w.val(v)}}})
}

func (w *writer) keeps(s *ssa.Store) {
	switch a := s.Addr.(type) {
	case *ssa.Global:
		w.given(a.Pkg.Pkg, a.Pkg.Pkg.Path()+".", s.Val, s.Pos())
	case *ssa.FieldAddr:
		t := a.X.Type().Underlying().(*types.Pointer).Elem()
		if n := named(t); n != nil && n.Obj().Pkg() != nil {
			w.given(n.Obj().Pkg(), typeName(t), s.Val, s.Pos())
		}
	}
}

// said is a step that was written already.
type said struct {
	d, s Name
	v    string
}

var anyVal = Val{IsVal: ValAny}

// libVal is a value of the code outside of the project.
var libVal = Val{IsVal: ValObj, Obj: Obj{Name{"", "", "outside"}, 0}}

func (w *writer) is(d Name, v Val) {
	if k := (said{d: d, v: fmt.Sprint(v)}); w.said[k] {
		return
	} else {
		w.said[k] = true
	}
	w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepIs, Is: Is{d, v}})
}
func (w *writer) copy(d, s Name) {
	if k := (said{d: d, s: s}); w.said[k] {
		return
	} else {
		w.said[k] = true
	}
	w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepCopy, Copy: Copy{d, s}})
}
func (w *writer) local(s string) Name { return Name{w.unit.Name, "", w.name.Text + s} }

// matters says if a value of this type can hold or lead to a text, a function or an object with one.
func matters(t types.Type) bool {
	if b, ok := mattersOf.Load(t); ok {
		return b.(bool)
	}
	b := leads(t, map[types.Type]bool{})
	mattersOf.Store(t, b)
	return b
}

var mattersOf sync.Map

func leads(t types.Type, seen map[types.Type]bool) bool {
	if seen[t] {
		return false
	}
	seen[t] = true
	if _, ok := types.Unalias(t).(*types.TypeParam); ok {
		return true
	}
	switch t := t.Underlying().(type) {
	case *types.Array:
		if t.Len() == 0 { // the Go tool writes *[0]byte for a pointer to a function of C
			return true
		}
		return leads(t.Elem(), seen)
	case *types.Basic:
		return t.Info()&types.IsString != 0 || t.Kind() == types.UnsafePointer
	case *types.Tuple:
		for i := range t.Len() {
			if leads(t.At(i).Type(), seen) {
				return true
			}
		}
		return false
	case *types.Struct:
		for i := range t.NumFields() {
			if leads(t.Field(i).Type(), seen) {
				return true
			}
		}
		return false
	case *types.Pointer:
		return leads(t.Elem(), seen)
	case *types.Slice:
		return leads(t.Elem(), seen)
	case *types.Chan:
		return leads(t.Elem(), seen)
	case *types.Map:
		return leads(t.Key(), seen) || leads(t.Elem(), seen)
	}
	return true
}

// dark is what a place of this type can hold if the reader does not know it. A text is never a function.
func dark(t types.Type) Val {
	if b, ok := t.Underlying().(*types.Basic); ok && b.Info()&types.IsString != 0 {
		return Val{IsVal: ValMix, Mix: []string{"", ""}}
	}
	return anyVal
}

func nameOf(f *ssa.Function) Name {
	if o := f.Origin(); o != nil {
		f = o
	}
	if o, ok := f.Object().(*types.Func); ok {
		n := funcName(o)
		if o.Name() == "init" || o.Name() == "_" { // a package can have many
			n.Text = o.Pkg().Path() + "." + f.Name()
		}
		return n
	}
	u := ""
	if p := f.Package(); p != nil {
		u = p.Pkg.Path()
	}
	if f.Parent() != nil {
		return Name{u, "", nameOf(f.Parent()).Text + "$" + f.Name()}
	}
	return Name{u, "", u + "." + f.Name()}
}

func funcName(o *types.Func) Name {
	o = o.Origin()
	u := ""
	if o.Pkg() != nil {
		u = o.Pkg().Path()
	}
	return Name{u, o.Name(), o.FullName()}
}

func (w *writer) all() {
	seen := map[*ssa.Function]bool{}
	var fn func(f *ssa.Function)
	fn = func(f *ssa.Function) {
		if f == nil || seen[f] || f.Synthetic != "" && f.Name() != "init" && f.Parent() == nil {
			return
		}
		seen[f] = true
		w.function(f)
		for _, a := range f.AnonFuncs {
			fn(a)
		}
	}
	for _, m := range w.pkg.Members {
		switch m := m.(type) {
		case *ssa.Function:
			fn(m)
		case *ssa.Type:
			if n, ok := m.Type().(*types.Named); ok && !types.IsInterface(n) {
				for i := range n.NumMethods() {
					fn(w.prog.FuncValue(n.Method(i)))
				}
			}
		}
	}
}

func (w *writer) function(f *ssa.Function) {
	w.fn, w.name, w.n = f, nameOf(f), 0
	d := Fn{Name: w.name, Line: w.at(f.Pos()), Method: f.Signature.Recv() != nil}
	for i, p := range f.Params {
		q := Name{w.name.Unit, w.name.Word, fmt.Sprintf("%s(%d)", w.name.Text, i)}
		d.Params = append(d.Params, q)
		w.copy(w.local("."+p.Name()), q)
	}
	for i := range f.Signature.Results().Len() {
		d.Outs = append(d.Outs, w.local(fmt.Sprintf(" result %d", i)))
	}
	if d.Method && token.IsExported(f.Name()) { // reflection sees the type of what it gives
		for i := range d.Outs {
			if t := f.Signature.Results().At(i).Type(); named(t) != nil && !types.IsInterface(t) && types.NewMethodSet(t).Len() > 0 {
				w.typeTo(d.Outs[i], t)
			}
		}
	}
	w.unit.Fns = append(w.unit.Fns, d)
	w.symbol(f, d)
	if f.Blocks == nil { // written in another language
		for _, o := range d.Outs {
			w.is(o, anyVal)
		}
		// What the Go tool makes for C calls only the function of C that it gets, and symbol says which one that is.
		if n := strings.ToLower(f.Name()); !strings.HasPrefix(n, "_cgo") {
			on := w.fresh()
			w.is(on, anyVal)
			w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepCall, Call: Call{Site: Name{w.unit.Name, w.name.Text, w.at(f.Pos())}, Callee: Callee{IsCallee: CalleeValue, Value: on}, Args: d.Params}})
		}
	}
	for _, b := range f.Blocks {
		for _, i := range b.Instrs {
			w.instr(i, d)
		}
	}
}

// symbol says which function of another language is meant, and by which name others call this one. These names are made by the Go tool itself.
func (w *writer) symbol(f *ssa.Function, d Fn) {
	if s, ok := strings.CutPrefix(f.Name(), "_Cfunc_"); ok {
		w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepCall, Call: Call{Site: Name{w.unit.Name, w.name.Text, d.Line}, Callee: Callee{Known: Name{"", s, s}}, Args: d.Params, Outs: d.Outs}})
		w.unit.Needs = append(w.unit.Needs, s)
		for _, b := range f.Blocks { // and through the function that the tool makes: only that sees what is in the Go file
			for _, i := range b.Instrs {
				if u, ok := i.(*ssa.UnOp); ok {
					if g, ok := u.X.(*ssa.Global); ok && strings.HasSuffix(g.Name(), f.Name()) {
						w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepCall, Call: Call{Site: Name{w.unit.Name, w.name.Text, d.Line}, Callee: Callee{Known: Name{"", g.Name(), g.Name()}}}})
					}
				}
			}
		}
	}
	if s, ok := strings.CutPrefix(f.Name(), "_cgoexp_"); ok {
		_, s, _ = strings.Cut(s, "_")
		for _, b := range f.Blocks {
			for _, i := range b.Instrs {
				if c, ok := i.(ssa.CallInstruction); ok && c.Common().StaticCallee() != nil {
					w.unit.Symbols = append(w.unit.Symbols, Symbol{s, nameOf(c.Common().StaticCallee())})
				}
			}
		}
	}
}

func (w *writer) at(p token.Pos) string {
	if !p.IsValid() {
		return ""
	}
	q := w.prog.Fset.Position(p)
	return fmt.Sprintf("%s:%d", w.r.rel(q.Filename), q.Line)
}

// val puts a value at a place.
func (w *writer) val(v ssa.Value) Name {
	if _, ok := v.(*ssa.Global); !ok && !matters(v.Type()) {
		return Name{}
	}
	switch v := v.(type) {
	case *ssa.Const:
		d := w.fresh()
		if v.Value != nil && v.Value.Kind() == constant.String {
			w.is(d, Val{IsVal: ValText, Text: constant.StringVal(v.Value)})
		}
		return d // nil and zero lead nowhere
	case *ssa.Function:
		d := w.fresh()
		if m, ok := v.Object().(*types.Func); ok && v.Synthetic != "" && m.Signature().Recv() != nil && types.IsInterface(m.Signature().Recv().Type()) {
			n := w.local(d.Text[len(w.name.Text):] + " method") // I.M: the first argument says which
			w.is(d, Val{IsVal: ValFunc, Func: n})
			w.hand(n, Name{n.Unit, "", n.Text + "(0)"}, m, 1)
			return d
		}
		w.is(d, Val{IsVal: ValFunc, Func: nameOf(v)})
		return d
	case *ssa.Builtin:
		d := w.fresh()
		w.is(d, anyVal)
		return d
	case *ssa.Global, *ssa.Alloc, *ssa.FieldAddr, *ssa.IndexAddr, *ssa.FreeVar:
		s, ok := strings.CutPrefix(v.Name(), "__cgofn_") // where the linker puts the address of a symbol
		if !ok {
			s, ok = strings.CutPrefix(v.Name(), "__cgo_")
		}
		if ok {
			d := w.fresh()
			w.is(d, Val{IsVal: ValFunc, Func: Name{"", s, s}})
			return d
		}
		if c := w.cell(v); c.known {
			d := w.fresh()
			w.is(d, Val{IsVal: ValObj, Obj: Obj{c.at, c.size}})
			if n := named(c.typ(v)); c.field != nil && n != nil && isStruct(n) && n.Obj().Pkg() != nil && !w.own(n.Obj().Pkg()) {
				// Only a library knows what is in it, so who has it by an address that is not known has to find the same object.
				w.is(d, Val{IsVal: ValObj, Obj: Obj{w.field(c.field, c.of, "any "), 0}})
			}
			if _, ok := v.(*ssa.Global); ok && matters(c.typ(v)) && !isStruct(c.typ(v)) {
				w.loose(c.at, c.typ(v)) // others can write it through this address
			}
			return d
		}
	}
	return w.local("." + v.Name())
}

// put says what is at d. A function stands there without a step between, so that a rule can speak of the field that it is put into.
func (w *writer) put(d Name, v ssa.Value) {
	x := v
	for {
		c, ok := x.(*ssa.ChangeType)
		if !ok {
			break
		}
		x = c.X
	}
	if f, ok := x.(*ssa.Function); ok {
		w.is(d, Val{IsVal: ValFunc, Func: nameOf(f)})
		return
	}
	w.copy(d, w.val(v))
}

func onlyStored(v ssa.Value) bool {
	for _, u := range *v.Referrers() {
		if s, ok := u.(*ssa.Store); !ok || s.Val != v {
			return false
		}
	}
	return true
}

func (w *writer) load_(d, p Name, path string) {
	w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepLoad, Load: Load{d, p, path}})
}

func (w *writer) fresh() Name { w.n++; return w.local(fmt.Sprintf(" ~%d", w.n)) }

// cell is the place that an address names.
type cell struct {
	known  bool
	at     Name
	size   int        // of an array
	field  *types.Var // the last field on the way
	of     string     // the type with this field
	shared bool       // others can have its address
	elem   types.Type // of a list with this place in it
	typed  types.Type // of a variable
}

// elements of all lists of a type: what is written through a list that nobody knows.
func (w *writer) elements(t types.Type) Name {
	n, ok := types.Unalias(t).(*types.Named)
	if !ok || n.Obj().Pkg() == nil {
		return Name{w.unit.Name, "", "far [] " + typeName(t)} // TODO: who else writes such a list?
	}
	return Name{n.Obj().Pkg().Path(), n.Obj().Name(), "far [] " + typeName(t)}
}

// each is the list and the type of its elements, if v is the address of one of them that is not known.
func each(v ssa.Value) (ssa.Value, types.Type) {
	if a, ok := v.(*ssa.IndexAddr); ok {
		e := a.Type().Underlying().(*types.Pointer).Elem()
		if _, ok := e.Underlying().(*types.Struct); !ok {
			return a.X, e
		}
	}
	return nil, nil
}

func (w *writer) cell(v ssa.Value) cell {
	elem := func(c cell) cell {
		if p, ok := v.Type().Underlying().(*types.Pointer); ok {
			if a, ok := p.Elem().Underlying().(*types.Array); ok {
				c.size = int(a.Len())
			}
		}
		return c
	}
	switch v := v.(type) {
	case *ssa.Global:
		u := v.Pkg.Pkg.Path()
		if !w.own(v.Pkg.Pkg) {
			w.is(Name{u, v.Name(), u + "." + v.Name()}, libVal)
		}
		return elem(cell{known: true, shared: true, at: Name{u, v.Name(), u + "." + v.Name()}})
	case *ssa.Alloc:
		return elem(cell{known: true, typed: v.Type().Underlying().(*types.Pointer).Elem(), shared: leaks(v), at: w.nameIn(v.Parent(), "."+v.Name())})
	case *ssa.FreeVar: // the variable of the function around it
		f := v.Parent()
		if f.Parent() == nil {
			break
		}
		for i, q := range f.FreeVars {
			if q != v {
				continue
			}
			for _, b := range f.Parent().Blocks {
				for _, in := range b.Instrs {
					if m, ok := in.(*ssa.MakeClosure); ok && m.Fn == f {
						return elem(w.cell(m.Bindings[i]))
					}
				}
			}
		}
	case *ssa.FieldAddr:
		c := w.cell(v.X)
		s := v.X.Type().Underlying().(*types.Pointer).Elem()
		c.field, c.of = s.Underlying().(*types.Struct).Field(v.Field), typeName(s)
		c.at.Text += "." + c.of + "." + c.field.Name()
		c.size, c.typed = 0, nil
		return elem(c)
	case *ssa.IndexAddr:
		if _, ok := v.X.Type().Underlying().(*types.Pointer); !ok {
			break
		}
		c := w.cell(v.X)
		k, ok := v.Index.(*ssa.Const)
		if !ok {
			return cell{}
		}
		c.at.Text += fmt.Sprintf("[%d]", k.Int64())
		c.field, c.size, c.typed = nil, 0, nil
		if e := v.Type().Underlying().(*types.Pointer).Elem(); !isStruct(e) {
			c.elem = e
		}
		return elem(c)
	}
	return cell{}
}

func (w *writer) nameIn(f *ssa.Function, s string) Name {
	return Name{w.unit.Name, "", nameOf(f).Text + s}
}

// leaks says if the address of a variable is used for more than to read and write it here.
func leaks(v ssa.Value) bool {
	for _, u := range *v.Referrers() {
		switch u := u.(type) {
		case *ssa.UnOp, *ssa.DebugRef:
		case *ssa.Store:
			if u.Val == v {
				return true
			}
		case *ssa.FieldAddr:
			if leaks(u) {
				return true
			}
		case *ssa.IndexAddr:
			if leaks(u) {
				return true
			}
		case *ssa.MakeClosure:
			for i, b := range u.Bindings {
				if b == v && leaks(u.Fn.(*ssa.Function).FreeVars[i]) {
					return true
				}
			}
		default:
			return true
		}
	}
	return false
}

func isStruct(t types.Type) bool { _, ok := t.Underlying().(*types.Struct); return ok }

func typeName(t types.Type) string { return types.TypeString(types.Unalias(origin(t)), nil) }
func origin(t types.Type) types.Type {
	if n, ok := types.Unalias(t).(*types.Named); ok {
		return n.Origin()
	}
	return t
}

// fields of all objects of a type: what is read through an address that nobody knows, and what is written so.
func (w *writer) field(f *types.Var, of, how string) Name {
	u := w.unit.Name
	if f.Pkg() != nil {
		u = f.Pkg().Path()
	}
	n := Name{u, f.Name(), how + of + "." + f.Name()}
	if how == "any " && f.Pkg() != nil && !w.own(f.Pkg()) {
		w.is(n, libVal) // the library writes its own fields
	}
	return n
}

func (w *writer) load(d Name, addr ssa.Value) {
	c := w.cell(addr)
	switch {
	case c.known:
		w.copy(d, c.at)
		w.join(c)
	case c.field != nil:
		w.copy(d, w.field(c.field, c.of, "any "))
		w.copy(w.field(c.field, c.of, "any "), w.field(c.field, c.of, "far "))
	default:
		if l, t := each(addr); l != nil {
			w.load_(d, w.val(l), "[*]")
			w.copy(d, w.elements(t))
			return
		}
		w.load_(d, w.val(addr), "")
		w.copy(d, w.elements(addr.Type().Underlying().(*types.Pointer).Elem()))
	}
}

// join says that what somebody writes through another address can be here.
func (w *writer) join(c cell) {
	switch {
	case c.field != nil:
		w.copy(c.at, w.field(c.field, c.of, "far "))
		w.copy(w.field(c.field, c.of, "any "), c.at)
		w.copy(w.field(c.field, c.of, "any "), w.field(c.field, c.of, "far "))
	case c.shared && c.elem != nil:
		w.copy(c.at, w.elements(c.elem))
	case c.shared && c.at.Word == "" && c.typed != nil:
		w.loose(c.at, c.typed)
	}
}

func (w *writer) store(addr, v ssa.Value) {
	c := w.cell(addr)
	if s, ok := v.Type().Underlying().(*types.Struct); ok {
		w.whole(c, s, typeName(v.Type()), v, 0)
		return
	}
	if !matters(v.Type()) {
		return
	}
	if a, ok := v.Type().Underlying().(*types.Array); ok && c.known {
		for i := range min(a.Len(), 1000) {
			d := c.at
			d.Text += fmt.Sprintf("[%d]", i)
			w.is(d, anyVal)
		}
		return
	}
	switch {
	case c.known:
		w.put(c.at, v)
		w.join(c)
	case c.field != nil:
		w.put(w.field(c.field, c.of, "far "), v)
		w.copy(w.field(c.field, c.of, "any "), w.field(c.field, c.of, "far "))
	default:
		w.put(w.elements(v.Type()), v)
	}
}

// loose: the address of this place is used elsewhere, so what somebody writes through an address of this type can be here, and what a library writes.
func (w *writer) loose(at Name, t types.Type) {
	if matters(t) {
		w.copy(at, w.elements(t))
		w.is(at, libVal)
	}
}

// part is an address in an object that is not known: of a field of a type, or of an element of a list.
func (w *writer) part(to Name, c cell, v ssa.Value) {
	e := v.Type().Underlying().(*types.Pointer).Elem()
	var o, far Name
	if c.field != nil {
		o, far = w.field(c.field, c.of, "any "), w.field(c.field, c.of, "far ")
		w.copy(o, far)
	} else if l, t := each(v); l != nil {
		o = w.elements(t)
		far = o
	} else if isStruct(e) {
		o = w.elements(e)
	} else {
		w.is(to, anyVal)
		return
	}
	if !isStruct(e) && leaks(v) { // others can write it through this address
		w.loose(far, e)
	}
	w.is(to, Val{IsVal: ValObj, Obj: Obj{o, 0}})
}

// A list, a map and a channel are the same here: what is put into one of a type can come out of each of that type.
func (w *writer) item(to Name, l ssa.Value, t types.Type) {
	if matters(t) && !isStruct(t) {
		w.load_(to, w.val(l), "[*]")
		w.copy(to, w.elements(t))
	}
}
func (w *writer) add(t types.Type, v ssa.Value) {
	if matters(t) && !isStruct(t) {
		w.put(w.elements(t), v)
	}
}

// whole copies a struct, field by field.
func (w *writer) whole(c cell, s *types.Struct, of string, v ssa.Value, deep int) {
	if !c.known {
		return // each field that it can come from is in "any" of this field already
	}
	var from cell
	was := of
	for {
		c, ok := v.(*ssa.ChangeType)
		if !ok {
			break
		}
		v = c.X
		was = typeName(v.Type())
	}
	if u, ok := v.(*ssa.UnOp); ok && u.Op == token.MUL {
		from = w.cell(u.X)
	}
	for i := range s.NumFields() {
		f := s.Field(i)
		d := c.at
		d.Text += "." + of + "." + f.Name()
		if t, ok := f.Type().Underlying().(*types.Struct); ok && deep < 4 {
			w.whole(cell{known: true, at: d}, t, typeName(f.Type()), nil, deep+1)
			continue
		}
		if !matters(f.Type()) {
			continue
		}
		if from.known {
			q := from.at
			q.Text += "." + was + "." + f.Name()
			w.copy(d, q)
			w.join(cell{at: q, field: f, of: was})
			w.join(cell{at: d, field: f, of: of})
			continue
		}
		w.copy(d, w.field(f, was, "any "))
		w.copy(w.field(f, was, "any "), w.field(f, was, "far "))
	}
}

func (w *writer) instr(i ssa.Instruction, d Fn) {
	v, isVal := i.(ssa.Value)
	var to Name
	if isVal {
		to = w.local("." + v.Name())
	}
	switch i := i.(type) {
	case ssa.CallInstruction:
		w.call(i)
	case *ssa.Store:
		w.store(i.Addr, i.Val)
		w.keeps(i)
	case *ssa.Return:
		for k, r := range i.Results {
			if matters(r.Type()) {
				w.copy(d.Outs[k], w.val(r))
			}
		}
	case *ssa.Alloc, *ssa.FieldAddr, *ssa.IndexAddr:
		if c := w.cell(v); !c.known && matters(v.Type()) {
			w.part(to, c, v)
		} else if c.field != nil {
			w.join(c)
		}
	case *ssa.Panic: // who does not recover it prints it
		w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepCall, Call: Call{Site: Name{w.unit.Name, w.name.Text, w.at(i.Pos())}, Callee: Callee{IsCallee: CalleeKnown, Known: Name{"runtime", "", "panic"}}, Args: []Name{w.val(i.X)}}})
	case *ssa.DebugRef, *ssa.If, *ssa.Jump, *ssa.RunDefers:
	case *ssa.MapUpdate:
		if m, ok := i.Map.Type().Underlying().(*types.Map); ok {
			w.add(m.Key(), i.Key)
			w.add(m.Elem(), i.Value)
		}
	case *ssa.Send:
		if c, ok := i.Chan.Type().Underlying().(*types.Chan); ok {
			w.add(c.Elem(), i.X)
		}
	default:
		if !isVal || !matters(v.Type()) {
			return
		}
		switch i := i.(type) {
		case *ssa.Phi:
			for _, e := range i.Edges {
				w.copy(to, w.val(e))
			}
		case *ssa.ChangeType:
			if _, ok := i.X.(*ssa.Function); ok && onlyStored(i) {
				return // put says it
			}
			w.copy(to, w.val(i.X))
			if _, ok := types.Unalias(i.X.Type()).(*types.TypeParam); ok {
				w.typeTo(to, i.X.Type())
			}
		case *ssa.ChangeInterface:
			w.copy(to, w.val(i.X))
		case *ssa.Convert:
			if types.Identical(i.X.Type().Underlying(), i.Type().Underlying()) {
				w.copy(to, w.val(i.X))
			} else {
				w.is(to, dark(v.Type()))
				if p, ok := i.Type().Underlying().(*types.Pointer); ok && isStruct(p.Elem()) { // unsafe: what is there has another type
					s := p.Elem().Underlying().(*types.Struct)
					for k := range s.NumFields() {
						w.is(w.field(s.Field(k), typeName(p.Elem()), "far "), anyVal)
					}
				}
				if _, ok := i.X.(*ssa.Global); ok || matters(i.X.Type()) { // the same address with another type
					w.copy(to, w.val(i.X))
				}
			}
		case *ssa.MakeInterface:
			if matters(i.X.Type()) {
				w.copy(to, w.val(i.X))
			}
			w.typeTo(to, i.X.Type())
			w.inside(to, i.X)
		case *ssa.TypeAssert:
			if i.CommaOk {
				to.Text += "/0"
			}
			w.copy(to, w.val(i.X))
		case *ssa.Extract:
			s := w.local("." + i.Tuple.Name())
			s.Text += fmt.Sprintf("/%d", i.Index)
			switch t := i.Tuple.(type) {
			case *ssa.Call, *ssa.TypeAssert, *ssa.Lookup, *ssa.UnOp:
				w.copy(to, s)
			case *ssa.Next:
				if m, ok := t.Iter.(*ssa.Range).X.Type().Underlying().(*types.Map); ok {
					w.item(to, t.Iter.(*ssa.Range).X, []types.Type{nil, m.Key(), m.Elem()}[i.Index])
				} else {
					w.is(to, dark(v.Type()))
				}
			case *ssa.Select:
				k := 2
				for _, s := range t.States {
					if s.Dir == types.RecvOnly {
						if k == i.Index {
							w.item(to, s.Chan, i.Type())
						}
						k++
					}
				}
			default:
				w.is(to, dark(v.Type()))
			}
		case *ssa.MakeClosure:
			f := i.Fn.(*ssa.Function)
			if m, ok := f.Object().(*types.Func); ok && f.Synthetic != "" && types.IsInterface(i.Bindings[0].Type()) { // a method of an interface as a value
				n := w.local("." + i.Name() + " bound")
				w.is(to, Val{IsVal: ValFunc, Func: n})
				w.hand(n, w.val(i.Bindings[0]), m, 0)
				return
			}
			w.is(to, Val{IsVal: ValFunc, Func: nameOf(f)})
		case *ssa.BinOp:
			if i.Op == token.ADD {
				w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepJoin, Join: Join{to, w.val(i.X), w.val(i.Y)}})
			} else {
				w.is(to, dark(v.Type()))
			}
		case *ssa.MakeMap, *ssa.MakeChan, *ssa.MakeSlice:
			o := w.local("." + v.Name() + " list")
			w.is(to, Val{IsVal: ValObj, Obj: Obj{o, 0}})
			o.Text += "[*]"
			var ts []types.Type
			switch t := v.Type().Underlying().(type) {
			case *types.Map:
				ts = append(ts, t.Key(), t.Elem())
			case *types.Chan:
				ts = append(ts, t.Elem())
			case *types.Slice:
				ts = append(ts, t.Elem())
			}
			for _, t := range ts {
				if matters(t) && !isStruct(t) {
					w.copy(o, w.elements(t))
				}
			}
		case *ssa.Lookup:
			if m, ok := i.X.Type().Underlying().(*types.Map); ok {
				if i.CommaOk {
					to.Text += "/0"
				}
				w.item(to, i.X, m.Elem())
			} else {
				w.is(to, dark(v.Type()))
			}
		case *ssa.Range, *ssa.Next, *ssa.Select:
			// Extract says what comes out
		case *ssa.Slice:
			w.copy(to, w.val(i.X))
		case *ssa.UnOp:
			if i.Op == token.MUL {
				if _, ok := i.Type().Underlying().(*types.Struct); ok {
					return // read by its fields
				}
				if _, ok := i.Type().Underlying().(*types.Array); ok {
					w.is(to, dark(v.Type())) // no rule for a list as a whole
					return
				}
				w.load(to, i.X)
			} else if c, ok := i.X.Type().Underlying().(*types.Chan); ok && i.Op == token.ARROW {
				if i.CommaOk {
					to.Text += "/0"
				}
				w.item(to, i.X, c.Elem())
			} else {
				w.is(to, dark(v.Type()))
			}
		case *ssa.Field:
			s := i.X.Type()
			f := s.Underlying().(*types.Struct).Field(i.Field)
			if u, ok := i.X.(*ssa.UnOp); ok && u.Op == token.MUL {
				if c := w.cell(u.X); c.known {
					c.at.Text += "." + typeName(s) + "." + f.Name()
					c.field, c.of = f, typeName(s)
					w.copy(to, c.at)
					w.join(c)
					return
				}
			}
			w.copy(to, w.field(f, typeName(s), "any "))
			w.copy(w.field(f, typeName(s), "any "), w.field(f, typeName(s), "far "))
		default: // no rule for it, so it is not known
			w.is(to, dark(v.Type()))
		}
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
		if types.IsInterface(f.Signature().Recv().Type()) {
			n = w.through(s, t, ms.At(i), f)
		}
		w.unit.Impls = append(w.unit.Impls, Impl{s, f.Name(), n})
	}
}

func (w *writer) call(i ssa.CallInstruction) {
	c := i.Common()
	if b, ok := c.Value.(*ssa.Builtin); ok {
		if b.Name() == "copy" {
			if t, ok := c.Args[0].Type().Underlying().(*types.Slice); ok && matters(t.Elem()) && !isStruct(t.Elem()) {
				w.load_(w.elements(t.Elem()), w.val(c.Args[1]), "[*]")
			}
		}
		if v := i.Value(); v != nil && matters(v.Type()) {
			to := w.local("." + v.Name())
			if t, ok := v.Type().Underlying().(*types.Slice); ok && b.Name() == "append" && len(c.Args) == 2 {
				o := w.local("." + v.Name() + " list")
				w.is(to, Val{IsVal: ValObj, Obj: Obj{o, 0}})
				o.Text += "[*]"
				if isStruct(t.Elem()) {
					return // its elements are read by their fields
				}
				for _, a := range c.Args {
					w.load_(o, w.val(a), "[*]")
				}
				w.copy(o, w.elements(t.Elem()))
				return
			}
			w.is(to, anyVal)
		}
		return
	}
	s := Call{Site: Name{w.unit.Name, w.name.Text, w.at(i.Pos())}}
	switch {
	case c.IsInvoke():
		on := w.val(c.Value)
		if _, ok := types.Unalias(c.Value.Type()).(*types.TypeParam); ok {
			x := on
			on = w.fresh()
			w.copy(on, x)
			w.typeTo(on, c.Value.Type())
		}
		s.Callee = Callee{IsCallee: CalleeMethod, Method: Method{on, funcName(c.Method)}}
		s.Args = append(s.Args, on)
	case c.StaticCallee() != nil && !handed(c.StaticCallee()):
		s.Callee = Callee{IsCallee: CalleeKnown, Known: nameOf(c.StaticCallee())}
	default:
		s.Callee = Callee{IsCallee: CalleeValue, Value: w.val(c.Value)}
	}
	for _, a := range c.Args {
		if w.away(c) {
			s.Args = append(s.Args, w.lent(a))
		} else {
			s.Args = append(s.Args, w.val(a))
		}
	}
	if f := c.StaticCallee(); f != nil && f.Origin() != nil { // the types are given too
		ts := f.TypeArgs()
		for _, t := range ts {
			d := w.fresh()
			w.typeTo(d, t)
			s.Args = append(s.Args, d)
		}
	}
	if v := i.Value(); v != nil {
		n := c.Signature().Results().Len()
		for k := range n {
			o := w.local("." + v.Name())
			if n > 1 {
				o.Text += fmt.Sprintf("/%d", k)
			}
			if !matters(c.Signature().Results().At(k).Type()) {
				o = w.fresh() // it holds nothing, and it is not the place of others
			}
			s.Outs = append(s.Outs, o)
		}
	}
	w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepCall, Call: s})
}

// away says that a call goes to code outside of the project.
func (w *writer) away(c *ssa.CallCommon) bool {
	if c.IsInvoke() {
		return !w.own(c.Method.Pkg())
	}
	f := c.StaticCallee()
	if f != nil && f.Origin() != nil {
		f = f.Origin()
	}
	return f != nil && f.Object() != nil && !w.own(f.Object().Pkg())
}

// lent is a value for a library. A list has all that can be in it at one place then, also what somebody puts there through another name of it.
func (w *writer) lent(a ssa.Value) Name {
	var ts []types.Type
	switch t := a.Type().Underlying().(type) {
	case *types.Slice:
		ts = []types.Type{t.Elem()}
	case *types.Map:
		ts = []types.Type{t.Key(), t.Elem()}
	case *types.Chan:
		ts = []types.Type{t.Elem()}
	}
	if s, ok := a.(*ssa.Slice); ok {
		if x, ok := s.X.(*ssa.Alloc); ok && x.Comment == "varargs" {
			return w.val(a) // it was made for this call
		}
	}
	v := w.val(a)
	if v.Text == "" {
		return v
	}
	d := v
	for _, t := range ts {
		if !matters(t) || isStruct(t) {
			continue
		}
		if d == v {
			d = w.fresh()
			w.copy(d, v)
			w.is(d, Val{IsVal: ValObj, Obj: Obj{Name{d.Unit, d.Word, d.Text + " list"}, 0}})
		}
		in := Name{d.Unit, d.Word, d.Text + " list[*]"}
		w.load_(in, v, "[*]")
		w.copy(in, w.elements(t))
	}
	return d
}

// handed: a method of an interface as a value
func handed(f *ssa.Function) bool {
	return f.Synthetic != "" && len(f.FreeVars) == 1 && types.IsInterface(f.FreeVars[0].Type()) && f.Object() != nil
}

// through makes the function that Go makes for a struct with an interface in it: it hands the call to that field.
func (w *writer) through(s string, t types.Type, sel *types.Selection, f *types.Func) Name {
	n := Name{w.unit.Name, "", s + "." + f.Name() + " (by its field)"}
	var on Name
	for _, i := range sel.Index()[:len(sel.Index())-1] {
		if p, ok := t.Underlying().(*types.Pointer); ok {
			t = p.Elem()
		}
		v := t.Underlying().(*types.Struct).Field(i)
		on = w.field(v, typeName(t), "any ")
		w.copy(on, w.field(v, typeName(t), "far "))
		t = v.Type()
	}
	w.hand(n, on, f, 1)
	return n
}

// hand makes a function that hands its arguments to a method of what is at a place.
func (w *writer) hand(n, on Name, f *types.Func, recv int) {
	d := Fn{Name: n, Method: true}
	c := Call{Site: Name{w.unit.Name, n.Text, ""}, Callee: Callee{IsCallee: CalleeMethod, Method: Method{on, funcName(f)}}, Args: []Name{on}}
	for i := range f.Signature().Params().Len() + recv {
		d.Params = append(d.Params, Name{n.Unit, "", fmt.Sprintf("%s(%d)", n.Text, i)})
		if i >= recv {
			c.Args = append(c.Args, d.Params[i])
		}
	}
	for i := range f.Signature().Results().Len() {
		o := Name{n.Unit, "", fmt.Sprintf("%s result %d", n.Text, i)}
		d.Outs, c.Outs = append(d.Outs, o), append(c.Outs, o)
	}
	w.unit.Fns = append(w.unit.Fns, d)
	w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepCall, Call: c})
}

func (c cell) typ(v ssa.Value) types.Type { return v.Type().Underlying().(*types.Pointer).Elem() }
