package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
)

// What is in one place has one type, so functions that can be there change their signature together. A variable of a package and a field have a name of their own.
// Others get one here: a result `pick(result)` and a parameter `run(f)` always, since nobody sees all callers, and `main(variable m)` if it can hold more than one function.

type placed struct {
	value types.Object // a function, or another place
	at    token.Pos
}

type places struct {
	d    *declarer
	has  map[*types.Var][]placed
	name map[*types.Var]string // of those inside of a function
	all  []*types.Var
	met  []placed // fields of two structs that become each other
}

// together reads one function, or the value of a variable.
func (d *declarer) together(f *types.Func, node ast.Node) *places {
	p := &places{d: d, has: map[*types.Var][]placed{}, name: map[*types.Var]string{}}
	info := d.p.TypesInfo
	var out []*types.Signature // of each function around
	if f != nil {
		out = append(out, f.Signature())
		p.own(f)
	}
	var visit func(ast.Node) bool
	visit = func(n ast.Node) bool {
		if r, ok := n.(*ast.ReturnStmt); ok {
			if s := out[len(out)-1]; s != nil {
				p.meetAll(tuple(s.Results()), p.typesOf(r.Results), r.Pos())
			}
		}
		p.meets(n)
		switch n := n.(type) {
		case *ast.FuncLit:
			s, _ := info.TypeOf(n).(*types.Signature)
			out = append(out, s)
			ast.Inspect(n.Body, visit)
			out = out[:len(out)-1]
			return false
		case *ast.ReturnStmt:
			if s := out[len(out)-1]; s != nil && len(n.Results) == s.Results().Len() {
				for i, e := range n.Results {
					p.put(s.Results().At(i), e)
				}
			}
		case *ast.AssignStmt:
			if len(n.Lhs) == len(n.Rhs) {
				for i, l := range n.Lhs {
					p.put(p.place(l), n.Rhs[i])
				}
			}
		case *ast.ValueSpec:
			if len(n.Names) == len(n.Values) {
				for i, l := range n.Names {
					p.put(p.place(l), n.Values[i])
				}
			}
		case *ast.SendStmt:
			p.put(p.place(n.Chan), n.Value)
		case *ast.CompositeLit:
			p.fields(n)
		case *ast.CallExpr:
			p.call(n)
		}
		return true
	}
	ast.Inspect(node, visit)
	return p
}

// own names the parameters and the results of a function.
func (p *places) own(f *types.Func) {
	s := f.Signature()
	for v := range s.Params().Variables() {
		p.name[v] = v.Name()
	}
	for i := range s.Results().Len() {
		n := "result"
		if s.Results().Len() > 1 {
			n = fmt.Sprintf("result %d", i+1)
		}
		p.name[s.Results().At(i)] = n
	}
}

// place is the variable or the field that an expression names, also for an element of it.
func (p *places) place(e ast.Expr) *types.Var {
	switch x := ast.Unparen(e).(type) {
	case *ast.StarExpr:
		return p.place(x.X)
	case *ast.IndexExpr:
		return p.place(x.X)
	default:
		v, _ := p.d.object(x).(*types.Var)
		return v
	}
}

func (p *places) put(to *types.Var, e ast.Expr) {
	if to == nil || to.Name() == "_" || !holdsFunc(p.d.p.TypesInfo.TypeOf(e)) {
		return
	}
	info := p.d.p.TypesInfo
	add := func(o types.Object) {
		if o == nil || o == to {
			return
		}
		if p.has[to] == nil {
			p.all = append(p.all, to)
		}
		p.has[to] = append(p.has[to], placed{o, e.Pos()})
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.CompositeLit:
		for _, e := range x.Elts {
			if k, ok := e.(*ast.KeyValueExpr); ok {
				e = k.Value
			}
			p.put(to, e)
		}
	case *ast.UnaryExpr:
		p.put(to, x.X)
	case *ast.CallExpr:
		if t := info.Types[x.Fun]; t.IsType() || t.IsBuiltin() { // `Kind(f)`, `append(fs, f)`
			for _, a := range x.Args {
				p.put(to, a)
			}
		} else if f, ok := p.d.object(x.Fun).(*types.Func); ok && f.Signature().Results().Len() == 1 {
			p.own(f)
			add(f.Signature().Results().At(0))
		}
	case *ast.SliceExpr:
		p.put(to, x.X)
	default:
		if f, ok := p.d.object(x).(*types.Func); ok {
			add(f)
		} else if v := p.place(x); v != nil {
			add(v)
		}
	}
}

// fields of a struct that is written out by place. With a name, or for a list, whoever gets the value says it.
func (p *places) fields(x *ast.CompositeLit) {
	t := p.d.p.TypesInfo.TypeOf(x)
	if t == nil {
		return
	}
	if q, ok := t.Underlying().(*types.Pointer); ok {
		t = q.Elem()
	}
	s := structOf(t)
	if s == nil {
		return
	}
	for i, e := range x.Elts {
		if k, ok := e.(*ast.KeyValueExpr); ok {
			p.put(p.place(k.Key), k.Value)
		} else if i < s.NumFields() {
			p.put(s.Field(i), e)
		}
	}
}

func (p *places) call(x *ast.CallExpr) {
	f, ok := p.d.object(x.Fun).(*types.Func)
	if !ok || f.Pkg() == nil || p.d.r.units[f.Pkg().Path()] == nil {
		return // the signature that a library asks for stays
	}
	s := f.Signature()
	for i, a := range x.Args {
		if k := min(i, s.Params().Len()-1); k >= 0 && holdsFunc(p.d.p.TypesInfo.TypeOf(a)) {
			v := s.Params().At(k)
			p.put(v, a)
			if n := p.d.name(f); len(p.has[v]) > 0 && v.Name() != "" {
				p.say(Name{n.Unit, v.Name(), n.Text + "(" + v.Name() + ")"}, v, 1)
				delete(p.has, v)
			}
		}
	}
}

// say gives a place its functions if there are enough of them, also those that come through a variable without a name.
func (p *places) say(name Name, to *types.Var, least int) {
	type found struct {
		name Name
		at   token.Pos
	}
	var out []found
	functions, seen := 0, map[types.Object]bool{to: true}
	var in func(v *types.Var)
	in = func(v *types.Var) {
		for _, x := range p.has[v] {
			if seen[x.value] {
				continue
			}
			seen[x.value] = true
			if n := p.d.name(x.value); n.Text != "" {
				if _, ok := x.value.(*types.Func); ok {
					functions++
				}
				out = append(out, found{n, x.at})
			} else if v, ok := x.value.(*types.Var); ok {
				in(v)
			}
		}
	}
	in(to)
	if len(out) < least || functions == 0 {
		return
	}
	for _, f := range out {
		p.d.ref(name, f.name, "can-be", f.at)
	}
}

// done says all places of a function. What only others know of a parameter stays with them.
func (p *places) done(f Name) {
	for _, x := range p.met {
		p.d.ref(f, p.d.name(x.value), "uses", x.at)
	}
	for _, v := range p.all {
		if p.has[v] == nil {
			continue
		}
		if n := p.d.name(v); n.Text != "" {
			p.say(n, v, 1)
			continue
		}
		// Who calls a result does not name the function, so one is enough. A variable stays in the function that names it.
		n, least := p.name[v], 1
		if n == "" {
			n, least = "variable "+v.Name(), 2
		}
		p.say(Name{f.Unit, v.Name(), f.Text + "(" + n + ")"}, v, least)
	}
}

// holdsFunc: a function is in a value of this type, by itself or in a list.
func holdsFunc(t types.Type) bool {
	for range 5 {
		if t == nil {
			return false
		}
		switch u := t.Underlying().(type) {
		case *types.Signature:
			return true
		case *types.Slice:
			t = u.Elem()
		case *types.Array:
			t = u.Elem()
		case *types.Map:
			t = u.Elem()
		case *types.Chan:
			t = u.Elem()
		case *types.Pointer:
			t = u.Elem()
		default:
			return false
		}
	}
	return false
}

// A value of one struct type can go to a place of another one with the same fields, if one of them has no name, and `T(x)` does it with two names. Then the fields
// of both have to stay the same, and no word in the source says so.

// meet: a value of type b goes to a place of type a, or is compared with one.
func (p *places) meet(a, b types.Type, at token.Pos) {
	for a != nil && b != nil && !types.Identical(a, b) {
		x, ok := a.Underlying().(*types.Pointer)
		y, ok2 := b.Underlying().(*types.Pointer)
		if ok && ok2 {
			a, b = x.Elem(), y.Elem()
			continue
		}
		s, t := structOf(a), structOf(b)
		if s == nil || t == nil {
			return
		}
		for _, s := range []*types.Struct{s, t} {
			for f := range s.Fields() {
				p.met = append(p.met, placed{f, at})
			}
		}
		return
	}
}

func (p *places) meetAll(to, from []types.Type, at token.Pos) {
	if len(to) == len(from) || len(to) == 1 && len(from) == 2 { // the second one of `v, ok := m[k]`
		for i := range to {
			p.meet(to[i], from[i], at)
		}
	}
}

func tuple(t *types.Tuple) (out []types.Type) {
	for v := range t.Variables() {
		out = append(out, v.Type())
	}
	return
}

// typesOf gives one for each value: a call can give more than one.
func (p *places) typesOf(es []ast.Expr) (out []types.Type) {
	for _, e := range es {
		t := p.d.p.TypesInfo.TypeOf(e)
		if ts, ok := t.(*types.Tuple); ok && len(es) == 1 {
			return tuple(ts)
		}
		out = append(out, t)
	}
	return
}

// meets looks at each place where a value gets another type without a word.
func (p *places) meets(n ast.Node) {
	of := p.d.p.TypesInfo.TypeOf
	one := func(to types.Type, es ...ast.Expr) {
		for _, e := range es {
			if e != nil {
				p.meet(to, of(e), e.Pos())
			}
		}
	}
	switch n := n.(type) {
	case *ast.AssignStmt:
		p.meetAll(p.typesOf(n.Lhs), p.typesOf(n.Rhs), n.Pos())
	case *ast.ValueSpec:
		if n.Type != nil {
			for _, t := range p.typesOf(n.Values) {
				p.meet(of(n.Type), t, n.Pos())
			}
		}
	case *ast.SendStmt:
		if c, ok := under(of(n.Chan)).(*types.Chan); ok {
			one(c.Elem(), n.Value)
		}
	case *ast.BinaryExpr:
		if n.Op == token.EQL || n.Op == token.NEQ {
			one(of(n.X), n.Y)
		}
	case *ast.SwitchStmt:
		if n.Tag != nil {
			for _, c := range n.Body.List {
				one(of(n.Tag), c.(*ast.CaseClause).List...)
			}
		}
	case *ast.RangeStmt:
		if n.Tok != token.ASSIGN {
			return
		}
		var k, v types.Type
		switch t := under(of(n.X)).(type) {
		case *types.Slice:
			v = t.Elem()
		case *types.Array:
			v = t.Elem()
		case *types.Pointer:
			if a := arrayOf(t.Elem()); a != nil {
				v = a.Elem()
			}
		case *types.Map:
			k, v = t.Key(), t.Elem()
		case *types.Chan:
			k = t.Elem()
		case *types.Signature: // an iterator: what it gives to the loop
			if y, ok := t.Params().At(0).Type().Underlying().(*types.Signature); ok {
				if ts := tuple(y.Params()); len(ts) > 0 {
					k = ts[0]
					if len(ts) > 1 {
						v = ts[1]
					}
				}
			}
		}
		if n.Key != nil {
			p.meet(of(n.Key), k, n.Pos())
		}
		if n.Value != nil {
			p.meet(of(n.Value), v, n.Pos())
		}
	case *ast.IndexExpr:
		if t := of(n.X); t != nil {
			if m, ok := under(t).(*types.Map); ok {
				one(m.Key(), n.Index)
			}
		}
	case *ast.CompositeLit:
		if t := of(n); t != nil {
			p.elements(t, n)
		}
	case *ast.CallExpr:
		if t := p.d.p.TypesInfo.Types[n.Fun]; t.IsType() {
			one(t.Type, n.Args...)
		} else if s, ok := underOf(t.Type).(*types.Signature); ok {
			to, from := tuple(s.Params()), p.typesOf(n.Args)
			if s.Variadic() && !n.Ellipsis.IsValid() {
				last := to[len(to)-1]
				to = to[:len(to)-1]
				if l, ok := last.Underlying().(*types.Slice); ok { // `append([]byte, string...)` has a text
					for len(to) < len(from) {
						to = append(to, l.Elem())
					}
				}
			}
			p.meetAll(to, from, n.Pos())
		}
	}
}

func underOf(t types.Type) types.Type {
	if t == nil {
		return nil
	}
	return under(t)
}

// elements of a list, a map or a struct that is written out.
func (p *places) elements(t types.Type, x *ast.CompositeLit) {
	if q, ok := under(t).(*types.Pointer); ok {
		t = q.Elem()
	}
	var k, v types.Type
	s := structOf(t)
	switch u := under(t).(type) {
	case *types.Slice:
		v = u.Elem()
	case *types.Array:
		v = u.Elem()
	case *types.Map:
		k, v = u.Key(), u.Elem()
	}
	for i, e := range x.Elts {
		to, value := v, e
		if kv, ok := e.(*ast.KeyValueExpr); ok {
			value = kv.Value
			if s != nil {
				to = nil
				if f := p.place(kv.Key); f != nil {
					to = f.Type()
				}
			} else if k != nil {
				p.meet(k, p.d.p.TypesInfo.TypeOf(kv.Key), e.Pos())
			}
		} else if s != nil && i < s.NumFields() {
			to = s.Field(i).Type()
		}
		p.meet(to, p.d.p.TypesInfo.TypeOf(value), value.Pos())
	}
}
