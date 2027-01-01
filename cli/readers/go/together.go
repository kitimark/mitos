package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
)

// What is in one place has one type, so functions that can be there change their signature together. A variable of a package and a field have a name of their own.
// Others get one here if they can hold more than one function: `pick(result)`, `main(variable m)`, and a parameter `run(f)` always, since nobody sees all callers.

type placed struct {
	value types.Object // a function, or another place
	at    token.Pos
}

type places struct {
	d    *declarer
	has  map[*types.Var][]placed
	name map[*types.Var]string // of those inside of a function
	all  []*types.Var
}

// together reads one function, or the value of a variable.
func (d *declarer) together(f *types.Func, node ast.Node) *places {
	p := &places{d, map[*types.Var][]placed{}, map[*types.Var]string{}, nil}
	info := d.p.TypesInfo
	var out []*types.Signature // of each function around
	if f != nil {
		out = append(out, f.Signature())
		p.own(f)
	}
	var visit func(ast.Node) bool
	visit = func(n ast.Node) bool {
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
	for _, v := range p.all {
		if p.has[v] == nil {
			continue
		}
		if n := p.d.name(v); n.Text != "" {
			p.say(n, v, 1)
			continue
		}
		n := p.name[v]
		if n == "" {
			n = "variable " + v.Name()
		}
		p.say(Name{f.Unit, v.Name(), f.Text + "(" + n + ")"}, v, 2)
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

// converted names the fields of both types, if a struct is made from one of another type: they have to stay the same.
func (d *declarer) converted(x *ast.CallExpr, named func(types.Object, token.Pos)) {
	info := d.p.TypesInfo
	if !info.Types[x.Fun].IsType() || len(x.Args) != 1 {
		return
	}
	a, b := info.TypeOf(x.Fun), info.TypeOf(x.Args[0])
	if a == nil || b == nil || types.Identical(a, b) {
		return
	}
	for range 2 {
		p, ok := a.Underlying().(*types.Pointer)
		q, ok2 := b.Underlying().(*types.Pointer)
		if !ok || !ok2 {
			break
		}
		a, b = p.Elem(), q.Elem()
	}
	for _, t := range []types.Type{a, b} {
		if s := structOf(t); s != nil && structOf(a) != nil && structOf(b) != nil {
			for f := range s.Fields() {
				named(f, x.Pos())
			}
		}
	}
}
