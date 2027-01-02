package main

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strings"
	"unicode/utf8"

	"golang.org/x/tools/go/ssa"
)

// Each instruction of a function as steps. One rule for each kind, and what has no rule is not known.

func (w *writer) function(f *ssa.Function) {
	w.fn, w.name, w.n = f, nameOf(f), 0
	d := Fn{Name: w.name, Line: w.at(f.Pos()), Method: f.Signature.Recv() != nil}
	w.form(w.name, f.Signature, receiver(f.Signature))
	for i, p := range f.Params {
		q := ofType(Name{w.name.Unit, w.name.Word, fmt.Sprintf("%s(%d)", w.name.Text, i)}, p.Type())
		d.Params = append(d.Params, q)
		if matters(p.Type()) {
			w.copy(w.here(p), q)
		}
	}
	for i := range f.Signature.Results().Len() {
		t := f.Signature.Results().At(i).Type()
		o := w.local(fmt.Sprintf(" result %d", i))
		if !w.rich(t) && (types.IsInterface(t) || types.NewMethodSet(t).Len() == 0) {
			o = ofType(o, t)
		}
		d.Outs = append(d.Outs, o)
	}
	for i := range d.Outs { // who puts it into an interface finds here which function made it
		if t := f.Signature.Results().At(i).Type(); named(pointed(t)) != nil && !types.IsInterface(t) && !matters(t) && types.NewMethodSet(t).Len() > 0 {
			w.inst(d.Outs[i], t)
		}
	}
	if d.Method && token.IsExported(f.Name()) { // reflection can call it, and sees the type of what it gives
		for i := range d.Outs {
			if t := f.Signature.Results().At(i).Type(); !types.IsInterface(t) && types.NewMethodSet(t).Len() > 0 {
				w.typeTo(d.Outs[i], t)
				w.show(d.Outs[i], t)
			}
		}
	}
	w.unit.Fns = append(w.unit.Fns, d)
	w.shownFn(f)
	if f.Blocks == nil {
		w.elsewhere(f, d)
		return
	}
	w.symbol(f, d)
	live := reached(f)
	for _, b := range f.Blocks {
		if live[b.Index] {
			for _, i := range b.Instrs {
				if b, ok := i.(*ssa.BinOp); ok {
					w.compared(b)
				}
				w.instr(i, d, live)
			}
		}
	}
}

// reached leaves out the blocks behind a constant condition, as the compiler does.
func reached(f *ssa.Function) []bool {
	live := make([]bool, len(f.Blocks))
	todo := []*ssa.BasicBlock{f.Blocks[0]}
	if f.Recover != nil {
		todo = append(todo, f.Recover)
	}
	for len(todo) > 0 {
		b := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		if live[b.Index] {
			continue
		}
		live[b.Index] = true
		next := b.Succs
		if i, ok := b.Instrs[len(b.Instrs)-1].(*ssa.If); ok {
			if c, ok := i.Cond.(*ssa.Const); ok && c.Value != nil && c.Value.Kind() == constant.Bool {
				if next = b.Succs[:1]; !constant.BoolVal(c.Value) {
					next = b.Succs[1:]
				}
			}
		}
		todo = append(todo, next...)
	}
	return live
}

// here is the place of a value, in the function that has it.
func (w *writer) here(v ssa.Value) Name {
	n := w.nameIn(v.Parent(), "."+v.Name())
	if _, several := v.Type().(*types.Tuple); several {
		return n // each of them has a place of its own
	}
	return ofType(n, v.Type())
}

// one of the values of a tuple.
func (w *writer) one(v ssa.Value, k int) Name {
	return ofType(w.here(v).sub(fmt.Sprintf("/%d", k)), v.Type().(*types.Tuple).At(k).Type())
}

// val puts a value at a place.
func (w *writer) val(v ssa.Value) Name {
	if _, ok := v.(*ssa.Global); !ok && !matters(v.Type()) {
		return Name{}
	}
	switch v := v.(type) {
	case *ssa.Const:
		d := w.fresh(v.Type())
		if v.Value != nil && v.Value.Kind() == constant.String {
			if s := constant.StringVal(v.Value); utf8.ValidString(s) {
				w.is(d, Val{IsVal: ValText, Text: s})
			} else {
				w.unknown(d, v.Type(), "")
			}
		}
		return d // nil and zero lead nowhere
	case *ssa.Function:
		d := w.fresh(nil)
		if m := byInterface(v); m != nil { // I.M: the first argument says which
			n := w.local(d.Text[len(w.name.Text):] + " method")
			w.is(d, Val{IsVal: ValFunc, Func: n})
			w.wrap(n, m, 1, func(ps []Name) (Callee, []Name) {
				w.typeParam(ps[0], v.Signature.Params().At(0).Type())
				return Callee{IsCallee: CalleeMethod, Method: Method{ps[0], funcName(m)}}, ps
			})
			return d
		}
		w.is(d, Val{IsVal: ValFunc, Func: nameOf(v)})
		return d
	case *ssa.Builtin:
		d := w.fresh(nil)
		w.dark(d, "the builtin "+v.Name()+" as a value")
		return d
	case *ssa.Global, *ssa.Alloc, *ssa.FieldAddr, *ssa.IndexAddr, *ssa.FreeVar, *ssa.ChangeType:
		s, ok := strings.CutPrefix(v.Name(), "__cgofn_") // where the linker puts the address of a symbol
		if !ok {
			s, ok = strings.CutPrefix(v.Name(), "__cgo_")
		}
		if ok {
			d := w.fresh(nil)
			w.is(d, Val{IsVal: ValFunc, Func: Name{"", s, s}})
			return d
		}
		if _, ok := under(v.Type()).(*types.Pointer); ok {
			if c := w.cell(v); c.known {
				w.meet(c)
				w.laid(c.at, elemOf(v), true)
				if c.star != nil && w.unsafe { // with the address of one element it can go to the next one
					c.at.Text, c.size = strings.TrimSuffix(c.star.Text, "[*]"), c.len
				}
				x := w.object(c.at, c.size, v.Type())
				if n := named(elemOf(v)); c.field != nil && n != nil && structOf(n) != nil && n.Obj().Pkg() != nil && !w.own(n.Obj().Pkg()) {
					// Only a library knows what is in it, so who has it by an address that is not known has to find the same object.
					w.is(x, Val{IsVal: ValObj, Obj: Obj{w.field(c.field, c.of, "any").sub(c.sub), 0}})
				}
				return x
			}
		}
	}
	return w.here(v)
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
	if f, ok := x.(*ssa.Function); ok && byInterface(f) == nil {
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

// item is what comes out of a list, a map or a channel.
func (w *writer) item(to Name, l ssa.Value, t types.Type) {
	switch {
	case !matters(t) || structOf(t) != nil:
	case arrayOf(t) != nil:
		w.copy(to, w.val(l))
	case isString(t):
		x := w.fresh(t)
		w.load(x, w.val(l), "[*]")
		w.asText(to, x)
	default:
		w.load(to, w.val(l), "[*]")
		if w.unsafe {
			w.load(to, w.val(l), "")
		}
	}
}

// numbers is a list of whole numbers that is written out at a call: `[]int{2, 0}` is "2 0".
func numbers(v ssa.Value) (string, bool) {
	l, ok := v.(*ssa.Slice)
	if !ok || l.Low != nil || l.High != nil {
		return "", false
	}
	a, ok := l.X.(*ssa.Alloc)
	if !ok {
		return "", false
	}
	t := arrayOf(a.Type().Underlying().(*types.Pointer).Elem())
	if t == nil || t.Len() > 200 || !isNumber(t.Elem()) {
		return "", false
	}
	ns := slices.Repeat([]string{"0"}, int(t.Len()))
	for _, i := range *a.Referrers() {
		switch i := i.(type) {
		case *ssa.Slice:
		case *ssa.IndexAddr:
			k, ok := i.Index.(*ssa.Const)
			if !ok || len(*i.Referrers()) != 1 {
				return "", false
			}
			s, ok := (*i.Referrers())[0].(*ssa.Store)
			if !ok {
				return "", false
			}
			c, ok := s.Val.(*ssa.Const)
			if !ok || c.Value == nil || c.Value.Kind() != constant.Int {
				return "", false
			}
			ns[k.Int64()] = c.Value.ExactString()
		case *ssa.DebugRef:
		default:
			return "", false
		}
	}
	return strings.Join(ns, " "), true
}

// add puts a value into a list, a map or a channel.
func (w *writer) add(l, v ssa.Value) {
	t := v.Type()
	switch {
	case structOf(t) != nil:
		w.copyStruct(nil, structOf(t), typeName(t), w.source(v), 0)
	case arrayOf(t) != nil && structOf(arrayOf(t).Elem()) != nil:
		w.structs(nil, arrayOf(t), 0)
	case !matters(t):
	case arrayOf(t) != nil:
		w.store(w.val(l), "[*]", w.inside(v))
	default:
		w.store(w.val(l), "[*]", w.val(v))
	}
}

// list makes a new one.
func (w *writer) list(v ssa.Value) Name {
	o := w.here(v).sub(" list")
	w.is(w.here(v), Val{IsVal: ValObj, Obj: Obj{o, 0}})
	return o.sub("[*]")
}

// unknown is what a place of this type can hold if the reader does not know it. A text is never a function.
func (w *writer) unknown(d Name, t types.Type, why string) {
	if isString(t) {
		w.is(d, Val{IsVal: ValMix, Mix: []string{"", ""}})
	} else {
		w.dark(d, why)
	}
}

func (w *writer) instr(i ssa.Instruction, d Fn, live []bool) {
	v, isVal := i.(ssa.Value)
	var to Name
	if isVal {
		to = w.here(v)
	}
	switch i := i.(type) {
	case ssa.CallInstruction:
		w.call(i)
	case *ssa.Store:
		w.write(i.Addr, i.Val)
		w.keeps(i)
	case *ssa.Return:
		for k, r := range i.Results {
			w.copy(d.Outs[k], w.val(r))
		}
	case *ssa.Panic: // who does not recover it prints it
		w.copy(panicked, w.val(i.X))
		w.calls(Call{Site: w.site(i.Pos()), Callee: Callee{IsCallee: CalleeKnown, Known: Name{"runtime", "", "panic"}}, Args: []Name{w.val(i.X)}})
	case *ssa.DebugRef, *ssa.If, *ssa.Jump, *ssa.RunDefers, *ssa.Range, *ssa.Next, *ssa.Alloc:
	case *ssa.MapUpdate:
		w.add(i.Map, i.Key)
		w.add(i.Map, i.Value)
	case *ssa.Send:
		w.add(i.Chan, i.X)
	case *ssa.Select:
		for _, s := range i.States {
			if s.Dir == types.SendOnly {
				w.add(s.Chan, s.Send)
			}
		}
	case *ssa.FieldAddr:
		c := w.cell(v)
		if c.known || !matters(v.Type()) {
			return // val says it
		}
		// A library keeps an object in another one, as `gin.Engine` has its `RouterGroup`. What a row puts into one of them is for both.
		if c.field != nil && c.field.Embedded() && c.sub == "" && !w.own(c.field.Pkg()) {
			w.copy(to, w.val(i.X))
			return
		}
		for _, how := range []string{"any", "far"} {
			n := w.field(c.field, c.of, how).sub(c.sub)
			w.is(to, Val{IsVal: ValObj, Obj: Obj{n, 0}})
			w.laid(n, elemOf(v), false)
		}
	case *ssa.IndexAddr:
		if w.cell(v).known || !matters(v.Type()) {
			return
		}
		if t := elemOf(v); structOf(t) != nil {
			n := Name{w.unit.Name, aView, "some " + typeName(t)}
			w.is(to, Val{IsVal: ValObj, Obj: Obj{n, 0}})
			w.laid(n, t, false)
		} else {
			w.copy(to, w.val(i.X))
		}
	default:
		switch i := i.(type) { // the address of a struct is no value, and its fields can get new names all the same
		case *ssa.ChangeType:
			if s := structOf(i.Type()); s != nil && !onlyStored(i) { // who gets it asks for the fields of the new type
				w.copyStruct(nil, s, typeName(i.Type()), w.source(i.X), 0)
			}
			if p, ok := under(i.X.Type()).(*types.Pointer); ok {
				if q, ok := under(i.Type()).(*types.Pointer); ok {
					w.alike(p.Elem(), q.Elem())
				}
			}
		case *ssa.Convert:
			if p, ok := under(i.Type()).(*types.Pointer); ok && structOf(p.Elem()) != nil && !matters(i.Type()) {
				w.convert(Name{}, i.X, i.Type())
			}
		}
		if isVal && matters(v.Type()) {
			w.value(i, v, to, live)
		}
	}
}

// value is for what only makes a value.
func (w *writer) value(i ssa.Instruction, v ssa.Value, to Name, live []bool) {
	commaOk := func(ok bool) Name {
		if ok {
			return w.one(v, 0)
		}
		return to
	}
	switch i := i.(type) {
	case *ssa.Phi:
		for k, e := range i.Edges {
			if live[i.Block().Preds[k].Index] {
				w.copy(to, w.val(e))
			}
		}
	case *ssa.ChangeType:
		if f, ok := i.X.(*ssa.Function); ok && byInterface(f) == nil && onlyStored(i) {
			return // put says it
		}
		if s := structOf(i.Type()); s == nil {
			w.copy(to, w.val(i.X))
			w.typeParam(to, i.X.Type())
		}
	case *ssa.ChangeInterface:
		w.copy(to, w.val(i.X))
		w.typeParam(to, i.X.Type())
	case *ssa.MakeInterface:
		w.copy(to, w.val(i.X))
		if !matters(i.X.Type()) {
			switch x := i.X.(type) {
			case *ssa.Call:
				w.copy(to, w.here(x).sub(" before it is an interface"))
			case *ssa.Extract:
				if c, ok := x.Tuple.(*ssa.Call); ok {
					w.copy(to, w.one(c, x.Index).sub(" before it is an interface"))
				}
			}
		}
		w.typeTo(to, i.X.Type())
		w.has(i.X.Type(), new(w.val(i.X)))
		w.boxed(to, i.X)
		if p, ok := under(i.X.Type()).(*types.Pointer); ok && structOf(p.Elem()) != nil && under(i.Type()).(*types.Interface).Empty() {
			if c := w.cell(i.X); c.known { // `errors.As(err, &e)`: who gets the address as `any` can put another struct of this type there
				t := p.Elem()
				w.copyStruct(&c.at, structOf(t), typeName(t), src{s: structOf(t), of: typeName(t)}, 0)
			}
		}
	case *ssa.Convert:
		w.convert(to, i.X, i.Type())
	case *ssa.MultiConvert:
		w.convert(to, i.X, i.Type())
	case *ssa.SliceToArrayPointer:
		w.copy(to, w.val(i.X))
	case *ssa.Slice:
		if isString(i.X.Type()) {
			w.unknown(to, i.Type(), "")
		} else {
			w.copy(to, w.val(i.X))
		}
	case *ssa.TypeAssert:
		w.copy(commaOk(i.CommaOk), w.val(i.X))
	case *ssa.Extract:
		switch t := i.Tuple.(type) {
		case *ssa.Next:
			if m, ok := under(t.Iter.(*ssa.Range).X.Type()).(*types.Map); ok {
				w.item(to, t.Iter.(*ssa.Range).X, []types.Type{nil, m.Key(), m.Elem()}[i.Index])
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
			w.copy(to, w.one(i.Tuple, i.Index))
		}
	case *ssa.MakeClosure:
		w.closure(i, to)
	case *ssa.BinOp:
		if i.Op == token.ADD && isString(i.Type()) {
			w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepJoin, Join: Join{to, w.val(i.X), w.val(i.Y)}})
		} else {
			w.unknown(to, i.Type(), "the operator "+i.Op.String())
		}
	case *ssa.MakeMap, *ssa.MakeChan, *ssa.MakeSlice:
		w.list(v)
	case *ssa.Lookup:
		if m, ok := under(i.X.Type()).(*types.Map); ok {
			w.item(commaOk(i.CommaOk), i.X, m.Elem())
		}
	case *ssa.Index:
		w.item(to, i.X, i.Type())
	case *ssa.UnOp:
		switch i.Op {
		case token.MUL:
			w.read(to, i.X)
		case token.ARROW:
			w.item(commaOk(i.CommaOk), i.X, under(i.X.Type()).(*types.Chan).Elem())
		default:
			w.unknown(to, i.Type(), "the operator "+i.Op.String())
		}
	case *ssa.Field:
		q, f := w.source(i.X).part(i.Field)
		switch {
		case structOf(f.Type()) != nil:
		case q.known:
			w.meet(q.cell)
			if a := arrayOf(f.Type()); a != nil {
				w.is(to, Val{IsVal: ValObj, Obj: Obj{q.at, int(min(a.Len(), indexed))}})
			} else {
				w.copy(to, q.at)
			}
		case arrayOf(f.Type()) != nil:
			w.is(to, Val{IsVal: ValObj, Obj: Obj{w.field(f, typeName(i.X.Type()), "any"), 0}})
		default:
			w.copy(to, w.field(f, typeName(i.X.Type()), "any"))
		}
	default:
		w.unknown(to, v.Type(), fmt.Sprintf("there is no rule for %T", i))
	}
}

// typeParam: a value whose type is a type parameter has the types that somebody gives for it.
func (w *writer) typeParam(to Name, t types.Type) {
	if _, ok := types.Unalias(t).(*types.TypeParam); ok {
		w.typeTo(to, t)
	}
}

func (w *writer) convert(to Name, x ssa.Value, t types.Type) {
	w.copy(to, w.val(x))
	from := x.Type()
	if p, ok := under(from).(*types.Pointer); ok && structOf(p.Elem()) != nil {
		w.boxed(to, x) // who gets the address without its type can look into it
	}
	isUnsafe := func(t types.Type) bool { return t.Underlying() == types.Typ[types.UnsafePointer] }
	switch {
	case types.Identical(from.Underlying(), t.Underlying()), isUnsafe(t) && !isNumber(from):
	case isUnsafe(from) && !counted(x):
		if p, ok := under(t).(*types.Pointer); ok && carries(t) {
			w.reinterpret(to, p.Elem())
			if s := structOf(p.Elem()); s != nil { // and if code outside gave the address, only that knows what is in it
				for f := range s.Fields() {
					if carries(f.Type()) && structOf(f.Type()) == nil {
						w.load(w.field(f, typeName(p.Elem()), "far"), w.val(x), " by an unsafe address")
						w.field(f, typeName(p.Elem()), "any")
					}
				}
			}
		}
	case !carries(t):
		if isString(t) {
			w.unknown(to, t, "")
		}
	default:
		w.dark(to, "a conversion with unsafe")
	}
}

// wide says if a value has more than one word.
func wide(t types.Type) bool {
	switch t.Underlying().(type) {
	case *types.Slice, *types.Interface, *types.Array:
		return true
	}
	return false
}

func isNumber(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsNumeric != 0
}

// counted says if an address is made from a number, or from another address and a number.
func counted(x ssa.Value) bool {
	switch x := x.(type) {
	case *ssa.Convert:
		return isNumber(x.X.Type())
	case *ssa.Call:
		b, ok := x.Call.Value.(*ssa.Builtin)
		return ok && b.Name() == "Add"
	}
	return false
}

// reinterpret: an unsafe.Pointer is a *T now. What is behind it was made as a T, or as one of the types whose address this package makes unsafe.
func (w *writer) reinterpret(to Name, t types.Type) {
	s := structOf(t)
	if s != nil {
		n := Name{w.unit.Name, aView, "some " + typeName(t)}
		w.is(to, Val{IsVal: ValObj, Obj: Obj{n, 0}})
		w.laid(n, t, false)
	}
	for _, o := range w.unsafes() {
		switch u := structOf(o); {
		case typeName(o) == typeName(t) || !carries(o):
		case s != nil && u != nil && s.NumFields() == u.NumFields():
			w.alike(o, t)
		case s != nil && u == nil && !wide(o): // one word is no struct
		case s != nil:
			for f := range s.Fields() {
				if matters(f.Type()) && structOf(f.Type()) == nil {
					w.field(f, typeName(t), "any")
					w.dark(w.field(f, typeName(t), "far"), "a conversion with unsafe")
				}
			}
		case u != nil:
			w.dark(to, "a conversion with unsafe")
		}
	}
}

// result is the k-th value that a call gives, if the code takes it.
func result(v ssa.Value, k int) ssa.Value {
	if _, ok := v.Type().(*types.Tuple); !ok {
		return v
	}
	for _, r := range *v.Referrers() {
		if e, ok := r.(*ssa.Extract); ok && e.Index == k {
			return e
		}
	}
	return nil
}

func intoInterface(v ssa.Value) bool {
	return slices.ContainsFunc(*v.Referrers(), func(i ssa.Instruction) bool { _, ok := i.(*ssa.MakeInterface); return ok })
}

// pointed is what a pointer leads to, or the type itself.
func pointed(t types.Type) types.Type {
	if p, ok := types.Unalias(t).(*types.Pointer); ok {
		return p.Elem()
	}
	return t
}

// unsafes are the types of the variables whose address becomes an unsafe.Pointer in this package.
func (w *writer) unsafes() []types.Type {
	if w.unsafely == nil {
		w.unsafely = []types.Type{}
		for _, f := range w.src.Syntax {
			ast.Inspect(f, func(n ast.Node) bool {
				if c, ok := n.(*ast.CallExpr); ok && len(c.Args) == 1 && w.info.Types[c.Fun].IsType() && w.info.TypeOf(c.Fun).Underlying() == types.Typ[types.UnsafePointer] {
					if p, ok := w.info.TypeOf(c.Args[0]).Underlying().(*types.Pointer); ok {
						w.unsafely = append(w.unsafely, p.Elem())
					}
				}
				return true
			})
		}
	}
	return w.unsafely
}

// byInterface gives the method if this is one of an interface, as a function: `I.M`.
func byInterface(f *ssa.Function) *types.Func {
	m, ok := f.Object().(*types.Func)
	if ok && f.Synthetic != "" && len(f.FreeVars) == 0 && m.Signature().Recv() != nil && types.IsInterface(m.Signature().Recv().Type()) {
		return m
	}
	return nil
}

// bound: a method with its object, `x.M`, as a value.
func bound(f *ssa.Function) bool {
	return f.Synthetic != "" && f.Parent() == nil && len(f.FreeVars) == 1 && f.Object() != nil
}

// compared tells the path that the code compares something with: a handler can look at the path of a request by itself, and no router says which ones it takes.
func (w *writer) compared(i *ssa.BinOp) {
	if i.Op != token.EQL && i.Op != token.NEQ || !isString(i.X.Type()) {
		return
	}
	for _, v := range []ssa.Value{i.X, i.Y} {
		if c, ok := v.(*ssa.Const); ok && c.Value != nil && strings.HasPrefix(constant.StringVal(c.Value), "/") {
			w.is(Name{w.unit.Name, "", w.name.Text + " compares"}, Val{IsVal: ValText, Text: constant.StringVal(c.Value)})
		}
	}
}

func (w *writer) closure(i *ssa.MakeClosure, to Name) {
	f := i.Fn.(*ssa.Function)
	if !bound(f) {
		w.is(to, Val{IsVal: ValFunc, Func: nameOf(f)})
		for k, b := range i.Bindings {
			if v := f.FreeVars[k]; matters(v.Type()) {
				w.copy(w.here(v), w.val(b))
			}
		}
		return
	}
	m := f.Object().(*types.Func)
	n, on := to.sub(" bound"), w.val(i.Bindings[0])
	w.is(to, Val{IsVal: ValFunc, Func: n})
	w.wrap(n, m, 0, func(ps []Name) (Callee, []Name) {
		c := Callee{IsCallee: CalleeKnown, Known: funcName(m)}
		if types.IsInterface(m.Signature().Recv().Type()) {
			if on == (Name{}) {
				on = w.fresh(nil)
			}
			x := w.fresh(nil)
			w.copy(x, on)
			w.typeParam(x, i.Bindings[0].Type())
			on = x
			c = Callee{IsCallee: CalleeMethod, Method: Method{on, funcName(m)}}
		}
		return c, append([]Name{on}, ps...)
	})
}

// reflected says what `reflect.New` can make of this type: a pointer to one. The row of New hands it on, and that what it gives is not known stays as it is.
func (w *writer) reflected(d Name, t types.Type) {
	if p, ok := types.Unalias(t).(*types.Pointer); ok {
		t = p.Elem()
	}
	if _, ok := types.Unalias(t).(*types.TypeParam); !ok && !types.IsInterface(t) && w.ownMethod(t) {
		w.typeTo(d, types.NewPointer(t))
	}
}

func (w *writer) call(i ssa.CallInstruction) {
	c := i.Common()
	if b, ok := c.Value.(*ssa.Builtin); ok {
		w.builtin(b.Name(), c.Args, i.Value(), i.Pos())
		return
	}
	s := Call{Site: w.site(i.Pos())}
	args := c.Args
	onInterface := func(x ssa.Value, m *types.Func) {
		on := w.val(x)
		if _, ok := types.Unalias(x.Type()).(*types.TypeParam); ok {
			y := on
			on = w.fresh(nil)
			w.copy(on, y)
			w.typeParam(on, x.Type())
		}
		n, ok := w.r.instance(m)
		if !ok {
			n = funcName(m)
		}
		s.Callee = Callee{IsCallee: CalleeMethod, Method: Method{on, n}}
		s.Args = append(s.Args, on)
	}
	f := c.StaticCallee()
	switch {
	case c.IsInvoke():
		onInterface(c.Value, c.Method)
	case f != nil && byInterface(f) != nil:
		onInterface(args[0], byInterface(f))
		args = args[1:]
	case f != nil && !bound(f):
		s.Callee = Callee{IsCallee: CalleeKnown, Known: nameOf(f)}
	default:
		s.Callee = Callee{IsCallee: CalleeValue, Value: w.val(c.Value)}
		w.form(s.Callee.Value, c.Signature(), nil)
	}
	for _, a := range args {
		if t, ok := numbers(a); ok { // nothing leads through a number, and a library can have a text in a list of them
			d := w.fresh(types.Typ[types.String])
			w.is(d, Val{IsVal: ValText, Text: t})
			s.Args = append(s.Args, d)
			continue
		}
		s.Args = append(s.Args, w.val(a))
	}
	if f != nil && f.Origin() != nil { // the types are given too
		for _, t := range f.TypeArgs() {
			d := w.fresh(nil)
			w.give(d, t)
			s.Args = append(s.Args, d)
		}
	}
	if v := i.Value(); v != nil && f != nil && f.Pkg != nil && f.Pkg.Pkg.Path() == "reflect" && strings.HasPrefix(f.Name(), "TypeOf") {
		if x, ok := args[0].(*ssa.MakeInterface); ok {
			w.reflected(w.here(v), x.X.Type())
		}
	} else if v != nil && f != nil && f.Origin() != nil && f.Origin().String() == "reflect.TypeFor" && len(f.TypeArgs()) == 1 {
		w.reflected(w.here(v), f.TypeArgs()[0])
	}
	if v := i.Value(); v != nil {
		n := c.Signature().Results().Len()
		for k := range n {
			o := w.here(v)
			if n > 1 {
				o = w.one(v, k)
			}
			t := c.Signature().Results().At(k).Type()
			known := s.Callee.IsCallee == CalleeKnown
			switch {
			case !matters(t):
				if r := result(v, k); r != nil && intoInterface(r) {
					o = o.sub(" before it is an interface") // it holds nothing, and who asks for its maker goes back through it
				} else {
					o = w.fresh(t) // it holds nothing, and it is not the place of others
				}
			case known && w.r.units[s.Callee.Known.Unit] != nil || carries(t) || sealed(t):
			case isString(t):
				x := w.fresh(t)
				w.asText(o, x)
				o = x
			case known:
				w.texts(o)
				o = w.fresh(t)
			}
			s.Outs = append(s.Outs, o)
		}
	}
	w.calls(s)
}

func (w *writer) builtin(name string, args []ssa.Value, v *ssa.Call, at token.Pos) {
	elem := func(t types.Type) types.Type {
		switch t := under(t).(type) {
		case *types.Slice:
			return t.Elem()
		case *types.Interface: // `[]E` or a type parameter with lists
			return types.Typ[types.UnsafePointer]
		}
		return types.Typ[types.Int]
	}
	switch name {
	case "copy":
		if e := elem(args[0].Type()); matters(e) && structOf(e) == nil {
			x := w.fresh(e)
			w.load(x, w.val(args[1]), "[*]")
			w.store(w.val(args[0]), "[*]", x)
		}
		return
	case "recover", "print", "println", "close", "delete", "clear", "len", "cap", "panic":
	}
	if v == nil || !matters(v.Type()) {
		return
	}
	to := w.here(v)
	switch name {
	case "append": // the result can be the old list, with the new element in it
		w.copy(to, w.val(args[0]))
		l := w.list(v)
		if e := elem(v.Type()); structOf(e) != nil || len(args) < 2 {
			return
		}
		x := w.fresh(elem(v.Type()))
		w.load(x, w.val(args[1]), "[*]")
		w.copy(l, x)
		w.load(l, w.val(args[0]), "[*]")
		w.store(w.val(args[0]), "[*]", x)
	case "min", "max", "ssa:wrapnilchk", "Add", "Slice", "SliceData":
		for _, a := range args {
			w.copy(to, w.val(a))
		}
		if name == "Add" && len(w.unsafes()) > 0 { // it can be the address of another part
			w.dark(to, "the address of a part, by unsafe.Add")
		}
	case "recover":
		w.copy(to, panicked)
		w.is(to, libVal)
	default:
		w.unknown(to, v.Type(), "the builtin "+name)
	}
}

// panicked is what some `panic` of the program carries. The runtime and a library panic too.
var panicked = Name{"", "panic", "what a panic carries"}

// given says that a library gets a value that it can keep: in one of its variables, or in a field of one of its types.
func (w *writer) given(p *types.Package, what string, v ssa.Value, at token.Pos) {
	if p == nil || w.own(p) || !matters(v.Type()) {
		return
	}
	w.calls(Call{Site: w.site(at), Callee: Callee{IsCallee: CalleeKnown, Known: Name{p.Path(), "", "set " + what}}, Args: []Name{w.val(v)}})
}

func (w *writer) keeps(s *ssa.Store) {
	switch a := s.Addr.(type) {
	case *ssa.Global:
		w.given(a.Pkg.Pkg, a.Pkg.Pkg.Path()+".", s.Val, s.Pos())
	case *ssa.FieldAddr:
		if n := named(elemOf(a.X)); n != nil {
			w.given(n.Obj().Pkg(), typeName(n), s.Val, s.Pos())
		}
	}
}
