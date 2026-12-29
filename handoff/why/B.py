import re,sys
d=sys.argv[1]
v=open(d+'/values.go').read(); s=open(d+'/services.go').read(); m=open(d+'/main.go').read(); c=open(d+'/code.go').read()
def sub(t,a,b,n=1):
    assert t.count(a)>=1,(a); return t.replace(a,b,n)
m=sub(m,"	stored map[string]bool     // functions","	used   map[ast.Node]bool   // mentions that some rule has accounted for\n	stored map[string]bool     // functions")
m=sub(m,"r := &reader{root: root,","r := &reader{used: map[ast.Node]bool{}, root: root,")
# of(): a function that is mentioned as a value
v=sub(v,"""		switch o := o.(type) {
		case *types.Func:
			return []*spot{v.function(o, false)}""","""		switch o := o.(type) {
		case *types.Func:
			v.r.used[e] = true
			return []*spot{v.function(o, false)}""")
v=sub(v,"""		case *types.Func:
			if sel.Kind() == types.MethodVal {""","""		case *types.Func:
			v.r.used[e.Sel] = true
			if sel.Kind() == types.MethodVal {""")
v=sub(v,"""	case *ast.FuncLit:
		return []*spot{v.literal(e)}""","""	case *ast.FuncLit:
		v.r.used[e] = true
		return []*spot{v.literal(e)}""")
v=sub(v,"""	v.solve()
	v.links()
}""","""	v.solve()
	v.links()
	r.leftovers()
}

// leftovers: each mention of a function as a value, and of a name of gRPC that registers or sends, is accounted for by some
// rule, or it is a hole. No rule has to know that it forgot something.
func (r *reader) leftovers() {
	r.each(func(p *packages.Package, node ast.Node, owner types.Object) {
		calls := map[ast.Node]bool{}
		ast.Inspect(node, func(x ast.Node) bool {
			switch x := x.(type) {
			case *ast.CallExpr:
				f := ast.Unparen(x.Fun)
				for again := true; again; {
					switch g := f.(type) {
					case *ast.IndexExpr:
						f = g.X
					case *ast.IndexListExpr:
						f = g.X
					default:
						again = false
					}
				}
				calls[f] = true
				if s, ok := f.(*ast.SelectorExpr); ok {
					calls[s.Sel] = true
				}
			case *ast.FuncLit:
				if !calls[x] && !r.used[x] {
					r.hole("uses", "", r.lits[x].name, r.at(x.Pos())+" LEFTOVER func literal")
				}
			case *ast.Ident:
				o := p.TypesInfo.Uses[x]
				if o == nil {
					return true
				}
				if f, ok := o.(*types.Func); ok && !calls[x] && !r.used[x] {
					r.hole("uses", "", r.name(f), r.at(x.Pos())+" LEFTOVER function "+f.Name())
				}
				if o.Pkg() != nil && o.Pkg().Path() == grpc && !r.used[x] {
					switch o.Name() {
					case "RegisterService":
						r.hole("serves", "", "", r.at(x.Pos())+" LEFTOVER grpc "+o.Name())
					case "Methods", "Streams":
						if v, ok := o.(*types.Var); ok && v.IsField() {
							r.hole("serves", "", "", r.at(x.Pos())+" LEFTOVER grpc "+o.Name())
						}
					case "Invoke", "NewStream", "NewClientStream":
						r.hole("sends", r.name(owner), "", r.at(x.Pos())+" LEFTOVER grpc "+o.Name())
					}
				}
			}
			return true
		})
	})
}""")
# services: what is consumed
s=sub(s,"""				if f.Name() == "RegisterService" && len(c.Args) == 2 && isDesc(p.TypesInfo.TypeOf(c.Args[0])) {""","""				if f.Name() == "RegisterService" && len(c.Args) == 2 && isDesc(p.TypesInfo.TypeOf(c.Args[0])) {
					r.used[callee(c.Fun)] = true""")
s=sub(s,"""		ml, ok := fs[list].(*ast.CompositeLit)
		if !ok {
			continue
		}""","""		ml, ok := fs[list].(*ast.CompositeLit)
		if !ok {
			continue
		}
		for _, e := range l.Elts {
			if kv, ok := e.(*ast.KeyValueExpr); ok {
				if id, ok := kv.Key.(*ast.Ident); ok && id.Name == list {
					r.used[id] = true
				}
			}
		}""")
c=sub(c,"""			if id := streamOf(p.TypesInfo, x.Args[1]); id != nil && f.Name() != "Invoke" {
				shapes[id] = true""","""			r.used[callee(x.Fun)] = true
			if id := streamOf(p.TypesInfo, x.Args[1]); id != nil && f.Name() != "Invoke" {
				shapes[id] = true
				ast.Inspect(x.Args[1], func(y ast.Node) bool { if i, ok := y.(*ast.Ident); ok { r.used[i] = true }; return true })""")
open(d+'/values.go','w').write(v);open(d+'/services.go','w').write(s);open(d+'/main.go','w').write(m);open(d+'/code.go','w').write(c)
