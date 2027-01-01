package main

import (
	"go/ast"
	"go/constant"
	"go/types"
	"slices"
	"strings"
)

// What a gateway of gRPC turns into a call: `forwards` leads from `GET /api/v1/items/{}` to `shop.v1.Items/Get`.
//
// `protoc-gen-grpc-gateway` writes one `mux.Handle` for each route, with a function that calls a method of the client, or of the server itself. The path is a program for a small
// machine, `runtime.NewPattern(1, []int{2, 0, 2, 1}, []string{"v1", "items"}, "")`, and that is what the router really has. A comment and the text for tracing are not read.
// A function of the generated code that nothing in the repository calls registers nothing.

// compiledPath gives the path of a `runtime.Pattern` as `gatewayPath` reads it.
func (w *whence) compiledPath(o origin) string {
	o = w.follow(o, always)
	c, ok := o.expr.(*ast.CallExpr)
	if !ok || len(c.Args) != 1 || function(o.info, c.Fun) == nil || function(o.info, c.Fun).Name() != "MustPattern" {
		return unknown
	}
	p, ok := ast.Unparen(c.Args[0]).(*ast.CallExpr)
	if !ok || len(p.Args) < 4 {
		return unknown
	}
	ops, known := numbers(o.info, p.Args[1])
	pool, ok := ast.Unparen(p.Args[2]).(*ast.CompositeLit)
	verb, plain := text(o.info, p.Args[3])
	if !known || !ok || !plain {
		return unknown
	}
	var words []string
	for _, x := range pool.Elts {
		t, _ := text(o.info, x)
		words = append(words, t)
	}
	return decoded(ops, words, verb)
}

func numbers(info *types.Info, e ast.Expr) (all []int, ok bool) {
	l, ok := ast.Unparen(e).(*ast.CompositeLit)
	if !ok {
		return nil, false
	}
	for _, x := range l.Elts {
		v := info.Types[x].Value
		if v == nil {
			return nil, false
		}
		n, _ := constant.Int64Val(constant.ToInt(v))
		all = append(all, int(n))
	}
	return all, true
}

// decoded turns the program of a pattern back into a path. Each step is a code and a number: 1 takes any part, 2 the word with this number, and 3 all parts that are left.
// 0, 4 and 5 only put parts together and give them a name.
func decoded(ops []int, words []string, verb string) string {
	path := ""
	for i := 0; i+1 < len(ops); i += 2 {
		switch code, n := ops[i], ops[i+1]; {
		case code == 1:
			path += "/*"
		case code == 2 && n >= 0 && n < len(words):
			path += "/" + words[n]
		case code == 3:
			path += "/**"
		case code != 0 && code != 4 && code != 5:
			return unknown
		}
	}
	if verb != "" {
		path += ":" + verb
	}
	return path
}

// gatewayPath reads a path such as `/v1/{name=shelves/*}/item:move`. `*` is one part and `**` all that are left.
func gatewayPath(path string) taken {
	var plain strings.Builder
	for path != "" { // `{name=shelves/*}` is `shelves/*`, and `{id}` is `*`
		before, rest, _ := strings.Cut(path, "{")
		name, after, _ := strings.Cut(rest, "}")
		plain.WriteString(before)
		if path = after; rest != "" {
			if _, parts, ok := strings.Cut(name, "="); ok {
				plain.WriteString(parts)
			} else {
				plain.WriteString("*")
			}
		}
	}
	var parts []string
	for p := range strings.SplitSeq(strings.Trim(plain.String(), "/"), "/") {
		switch {
		case strings.HasPrefix(p, "**"):
			return taken{path: "/" + strings.Join(parts, "/"), below: true}
		case strings.HasPrefix(p, "*"): // also with a verb, `*:move`
			parts = append(parts, anyPart)
		default:
			parts = append(parts, p)
		}
	}
	return taken{path: "/" + strings.Join(parts, "/")}
}

// forwarded gives the operations of gRPC that a function without a name in generated code calls. More than one service can have the same methods, so the client has to be
// the one that the program makes. `silent` says that this is not known.
func (g *routing) forwarded(l *ast.FuncLit) (ops []string, silent bool) {
	if g.sends == nil {
		g.sends = map[string][]string{}
		for _, x := range g.r.lines {
			if x.Rel == "sends" && x.To != "" {
				g.sends[x.From] = append(g.sends[x.From], x.To)
			}
		}
		g.offers = map[*types.Func][]string{}
		for _, s := range g.r.descs {
			for op, m := range s.ops {
				if m != nil {
					g.offers[m] = append(g.offers[m], op)
				}
			}
		}
	}
	calls := func(info *types.Info, in ast.Node, each func(*types.Func, *ast.CallExpr)) {
		ast.Inspect(in, func(x ast.Node) bool {
			if c, ok := x.(*ast.CallExpr); ok {
				if f := function(info, c.Fun); f != nil {
					each(f.Origin(), c)
				}
			}
			return true
		})
	}
	info := g.w.infos[l]
	calls(info, l.Body, func(f *types.Func, by *ast.CallExpr) {
		b, ok := g.r.bodies[f] // `request_Items_Get_0`
		if !ok || f.Signature().Recv() != nil || !g.lib.message(f) {
			return
		}
		calls(b.pkg.TypesInfo, b.decl, func(m *types.Func, c *ast.CallExpr) {
			ops = append(ops, g.offers[m]...)
			sent := false
			for _, impl := range g.impls[m] {
				sent = sent || len(g.sends[g.r.name(impl)]) > 0
			}
			if s, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); sent && ok {
				client := lost
				for i := range f.Signature().Params().Len() {
					if object(b.pkg.TypesInfo, s.X) == types.Object(f.Signature().Params().At(i)) && i < len(by.Args) {
						client = g.w.follow(origin{info: info, expr: by.Args[i]}, never)
					}
				}
				impl := g.clientOf(client, m)
				if silent = silent || impl == nil; impl != nil {
					ops = append(ops, g.sends[g.r.name(impl)]...)
				}
			}
		})
	})
	slices.Sort(ops)
	return slices.Compact(ops), silent
}

// clientOf gives the method that a call of m runs on a client. If the code of `NewItemsClient` is not read, then the generated type has the name `itemsClient`.
func (g *routing) clientOf(o origin, m *types.Func) *types.Func {
	c, ok := o.expr.(*ast.CallExpr)
	if !ok {
		return g.w.methodOf(o, m)
	}
	made := function(o.info, c.Fun)
	if made == nil {
		return nil
	}
	for _, impl := range g.impls[m] {
		n := named(receiverType(impl))
		if n != nil && n.Obj().Pkg() == made.Pkg() && len(n.Obj().Name()) > 0 && made.Name() == "New"+strings.ToUpper(n.Obj().Name()[:1])+n.Obj().Name()[1:] {
			return impl
		}
	}
	return nil
}
