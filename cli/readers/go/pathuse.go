package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"regexp"
)

// What a function that gets a request does with its path. If it changes the path before it hands the request on, nobody here knows what a router behind it gets. If it compares
// the path, it can answer a request that no router knows.

// pathUse says both. `turns` is for the path that chi keeps beside the request for a router in a router, and `strips` is for `http.StripPrefix`, which `find` can follow.
type pathUse struct{ changes, decides, strips, turns bool }

// movers are the functions of libraries that change the path, by a word in their names.
var movers = regexp.MustCompile(`Rewrite|StripPrefix|AddPrefix|ReplacePath`)

// usesPath looks into a function. `text` is a parameter that has the path, if it does not get it with the request.
func (g *routing) usesPath(of any, text *types.Var) pathUse {
	key := [2]any{of, text}
	if u, ok := g.looked[key]; ok {
		return u
	}
	g.looked[key] = pathUse{} // a function that calls itself does nothing more
	var body ast.Node
	info := g.w.infos[of]
	switch f := of.(type) {
	case *types.Func:
		if g.outer(f) {
			u := pathUse{changes: movers.MatchString(f.Name())}
			g.looked[key] = u
			return u
		}
		if b, ok := g.r.bodies[f]; ok && b.decl.Body != nil {
			body, info = b.decl.Body, b.pkg.TypesInfo
		}
	case *ast.FuncLit:
		body = f.Body
	}
	if body == nil || info == nil {
		return pathUse{}
	}
	u, from := pathUse{}, map[types.Object]bool{}
	if text != nil {
		from[text] = true
	}
	// isPath says that an expression is made of the path.
	isPath := func(e ast.Expr) bool {
		found := false
		if e != nil {
			ast.Inspect(e, func(x ast.Node) bool {
				switch x := x.(type) {
				case *ast.Ident:
					found = found || from[info.Uses[x]]
				case *ast.SelectorExpr:
					found = found || ofURL(info, x)
				}
				return !found
			})
		}
		return found
	}
	for news := true; news; { // variables that have it
		news = false
		ast.Inspect(body, func(x ast.Node) bool {
			if a, ok := x.(*ast.AssignStmt); ok {
				for i, e := range a.Lhs {
					o := object(info, e)
					if id, ok := e.(*ast.Ident); ok && info.Defs[id] != nil {
						o = info.Defs[id]
					}
					if v, ok := o.(*types.Var); ok && !v.IsField() && !from[v] && isPath(a.Rhs[min(i, len(a.Rhs)-1)]) {
						from[v], news = true, true
					}
				}
			}
			return true
		})
	}
	ast.Inspect(body, func(x ast.Node) bool {
		switch x := x.(type) {
		case *ast.AssignStmt:
			for _, e := range x.Lhs {
				if s, ok := ast.Unparen(e).(*ast.SelectorExpr); ok && (ofURL(info, s) || s.Sel.Name == "URL" && isType(typeIn(info, s.X), "net/http", "Request")) {
					u.changes = true
				} else if ok && s.Sel.Name == "RoutePath" {
					u.turns = true
				}
			}
		case *ast.BinaryExpr:
			if x.Op != token.ADD && x.Op != token.LAND && x.Op != token.LOR {
				u.decides = u.decides || isPath(x.X) || isPath(x.Y)
			}
		case *ast.SwitchStmt:
			u.decides = u.decides || isPath(x.Tag)
		case *ast.IndexExpr:
			u.decides = u.decides || isPath(x.Index)
		case *ast.CallExpr:
			f := function(info, x.Fun)
			if f == nil {
				return true
			}
			if g.outer(f) {
				if isFunc(f, "net/http", "StripPrefix") {
					u.strips = true
				} else {
					u.changes = u.changes || movers.MatchString(f.Name())
				}
				if b, ok := typeIn(info, x).Underlying().(*types.Basic); ok && b.Info()&types.IsBoolean != 0 { // `strings.HasPrefix(r.URL.Path, "/a")`
					for _, a := range x.Args {
						u.decides = u.decides || isPath(a)
					}
				}
				return true
			}
			sig := f.Origin().Signature()
			for i, a := range x.Args {
				if i >= sig.Params().Len() {
					break
				}
				var inner pathUse
				if t := typeIn(info, a); isType(t, "net/http", "Request") || isType(t, "net/url", "URL") {
					inner = g.usesPath(f.Origin(), nil)
				} else if isPath(a) {
					inner = g.usesPath(f.Origin(), sig.Params().At(i))
				}
				u.changes, u.decides, u.strips = u.changes || inner.changes, u.decides || inner.decides, u.strips || inner.strips
				u.turns = u.turns || inner.turns
			}
		}
		return true
	})
	g.looked[key] = u
	return u
}

// ofURL says that this is the path of a request, or a part of a URL that has it.
func ofURL(info *types.Info, s *ast.SelectorExpr) bool {
	switch s.Sel.Name {
	case "Path", "RawPath", "EscapedPath", "JoinPath", "RequestURI":
		return isType(typeIn(info, s.X), "net/url", "URL") || isType(typeIn(info, s.X), "net/http", "Request")
	}
	return false
}

// moved makes the path that comes to these routers not known, if one of the functions in front of them changes it.
func (g *routing) moved(to *answers, by []server) {
	for _, s := range by {
		u := g.usesPath(s.of, nil)
		for i := range to.routers {
			if u.changes || u.turns {
				to.routers[i].strip = another
			}
			to.routers[i].lost = to.routers[i].lost || u.turns
		}
	}
}

// decides makes a hole of each function that compares the path by itself, for all paths that this route or this server gives it. It is true if there is one.
func (g *routing) decides(by []server, s taken) (some bool) {
	for _, f := range by {
		if of, ok := f.of.(interface{ Pos() token.Pos }); ok && g.usesPath(f.of, nil).decides {
			some = true
			g.keep(f)
			s.below = true
			ops := s.names()
			g.r.hole("serves", f.name, ops[len(ops)-1], g.r.at(of.Pos())+" looks at the path of a request by itself")
		}
	}
	return some
}
