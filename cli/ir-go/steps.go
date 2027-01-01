package main

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"strings"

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
		w := &writer{r: r, prog: prog, pkg: p, unit: Unit{Name: ps[i].PkgPath}, impls: map[string]bool{}}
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
}

var anyVal = Val{IsVal: ValAny}

func (w *writer) is(d Name, v Val) {
	w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepIs, Is: Is{d, v}})
}
func (w *writer) copy(d, s Name) {
	w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepCopy, Copy: Copy{d, s}})
}
func (w *writer) local(s string) Name { return Name{w.unit.Name, "", w.name.Text + s} }

// matters says if a value of this type can hold or lead to a text, a function or an object.
func matters(t types.Type) bool {
	switch t := t.Underlying().(type) {
	case *types.Basic:
		return t.Info()&types.IsString != 0 || t.Kind() == types.UnsafePointer
	case *types.Tuple:
		for i := range t.Len() {
			if matters(t.At(i).Type()) {
				return true
			}
		}
		return false
	}
	return true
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
		if f == nil || seen[f] || f.Synthetic != "" && f.Name() != "init" {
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
	w.unit.Fns = append(w.unit.Fns, d)
	w.symbol(f, d)
	if f.Blocks == nil { // written in another language
		for _, o := range d.Outs {
			w.is(o, anyVal)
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
					w.unit.Impls = append(w.unit.Impls, Impl{"symbol", s, nameOf(c.Common().StaticCallee())})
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
	if !matters(v.Type()) {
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
			if _, ok := v.(*ssa.Global); ok && matters(c.typ(v)) && !isStruct(c.typ(v)) {
				w.is(c.at, anyVal) // others can write it through this address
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
		return elem(cell{known: true, shared: true, at: Name{u, v.Name(), u + "." + v.Name()}})
	case *ssa.Alloc:
		return elem(cell{known: true, shared: leaks(v), at: w.nameIn(v.Parent(), "."+v.Name())})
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
		c.size = 0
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
		c.field, c.size = nil, 0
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
	return Name{u, f.Name(), how + of + "." + f.Name()}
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
		w.is(d, anyVal)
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
	case c.shared && c.at.Word == "":
		w.is(c.at, anyVal)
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
		if l, t := each(addr); l != nil {
			w.put(w.elements(t), v)
		}
	}
}

// whole copies a struct, field by field.
func (w *writer) whole(c cell, s *types.Struct, of string, v ssa.Value, deep int) {
	if !c.known {
		return // each field that it can come from is in "any" of this field already
	}
	var from cell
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
			q.Text += "." + of + "." + f.Name()
			w.copy(d, q)
			w.join(cell{at: q, field: f, of: of})
			w.join(cell{at: d, field: f, of: of})
			continue
		}
		w.copy(d, w.field(f, of, "any "))
		w.copy(w.field(f, of, "any "), w.field(f, of, "far "))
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
	case *ssa.Return:
		for k, r := range i.Results {
			if matters(r.Type()) {
				w.copy(d.Outs[k], w.val(r))
			}
		}
	case *ssa.Alloc, *ssa.FieldAddr, *ssa.IndexAddr:
		if c := w.cell(v); !c.known && matters(v.Type()) {
			w.is(to, anyVal)
		} else if c.field != nil {
			w.join(c)
		}
	case *ssa.DebugRef, *ssa.If, *ssa.Jump, *ssa.RunDefers, *ssa.MapUpdate, *ssa.Send, *ssa.Panic:
		// what gets into a map or a channel comes out as "any"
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
		case *ssa.ChangeInterface:
			w.copy(to, w.val(i.X))
		case *ssa.Convert:
			if types.Identical(i.X.Type().Underlying(), i.Type().Underlying()) {
				w.copy(to, w.val(i.X))
			} else {
				w.is(to, anyVal)
				if matters(i.X.Type()) { // the same address with another type
					w.copy(to, w.val(i.X))
				}
			}
		case *ssa.MakeInterface:
			if matters(i.X.Type()) {
				w.copy(to, w.val(i.X))
			}
			if _, ok := types.Unalias(i.X.Type()).(*types.TypeParam); ok {
				w.is(to, anyVal) // the caller says which type
				return
			}
			w.inst(to, i.X.Type())
		case *ssa.TypeAssert:
			if i.CommaOk {
				to.Text += "/0"
			}
			w.copy(to, w.val(i.X))
		case *ssa.Extract:
			s := w.local("." + i.Tuple.Name())
			s.Text += fmt.Sprintf("/%d", i.Index)
			switch i.Tuple.(type) {
			case *ssa.Call, *ssa.TypeAssert:
				w.copy(to, s)
			default:
				w.is(to, anyVal)
			}
		case *ssa.MakeClosure:
			w.is(to, Val{IsVal: ValFunc, Func: nameOf(i.Fn.(*ssa.Function))})
		case *ssa.Slice:
			w.copy(to, w.val(i.X))
		case *ssa.UnOp:
			if i.Op == token.MUL {
				if _, ok := i.Type().Underlying().(*types.Struct); ok {
					return // read by its fields
				}
				if _, ok := i.Type().Underlying().(*types.Array); ok {
					w.is(to, anyVal) // no rule for a list as a whole
					return
				}
				w.load(to, i.X)
			} else {
				w.is(to, anyVal)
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
			w.is(to, anyVal)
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
		if v := i.Value(); v != nil && matters(v.Type()) {
			to := w.local("." + v.Name())
			if t, ok := v.Type().Underlying().(*types.Slice); ok && b.Name() == "append" && len(c.Args) == 2 && !isStruct(t.Elem()) {
				o := w.local("." + v.Name() + " list")
				w.is(to, Val{IsVal: ValObj, Obj: Obj{o, 0}})
				o.Text += "[*]"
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
			on = w.fresh()
			w.is(on, anyVal)
		}
		s.Callee = Callee{IsCallee: CalleeMethod, Method: Method{on, funcName(c.Method)}}
		s.Args = append(s.Args, on)
	case c.StaticCallee() != nil:
		s.Callee = Callee{IsCallee: CalleeKnown, Known: nameOf(c.StaticCallee())}
	default:
		s.Callee = Callee{IsCallee: CalleeValue, Value: w.val(c.Value)}
	}
	for _, a := range c.Args {
		s.Args = append(s.Args, w.val(a))
	}
	if v := i.Value(); v != nil {
		n := c.Signature().Results().Len()
		for k := range n {
			o := w.local("." + v.Name())
			if n > 1 {
				o.Text += fmt.Sprintf("/%d", k)
			}
			if !matters(c.Signature().Results().At(k).Type()) {
				o = Name{}
			}
			s.Outs = append(s.Outs, o)
		}
	}
	w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepCall, Call: s})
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
	d := Fn{Name: n, Method: true}
	c := Call{Site: Name{w.unit.Name, n.Text, ""}, Callee: Callee{IsCallee: CalleeMethod, Method: Method{on, funcName(f)}}, Args: []Name{on}}
	for i := range f.Signature().Params().Len() + 1 {
		d.Params = append(d.Params, Name{n.Unit, "", fmt.Sprintf("%s(%d)", n.Text, i)})
		if i > 0 {
			c.Args = append(c.Args, d.Params[i])
		}
	}
	for i := range f.Signature().Results().Len() {
		o := Name{n.Unit, "", fmt.Sprintf("%s result %d", n.Text, i)}
		d.Outs, c.Outs = append(d.Outs, o), append(c.Outs, o)
	}
	w.unit.Fns = append(w.unit.Fns, d)
	w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepCall, Call: c})
	return n
}

func (c cell) typ(v ssa.Value) types.Type { return v.Type().Underlying().(*types.Pointer).Elem() }
