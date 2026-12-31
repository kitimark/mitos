package main

import (
	"cmp"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"path"
	"slices"
	"strings"
)

// The parts of values, and the values of calls and texts. See whence.go.

// text gives the text of an expression, with `unknown` for what is not known of it.
func (w *whence) text(o origin) string {
	if !w.enter() {
		return unknown
	}
	defer w.leave()
	for range mostSteps {
		if o.expr == nil {
			if o.zero != nil && isText(o.zero) {
				return ""
			}
			return unknown
		}
		o.expr = ast.Unparen(o.expr)
		if t, ok := text(o.info, o.expr); ok && o.part < 2 {
			return t
		}
		part := func(e ast.Expr) string { return w.text(origin{info: o.info, expr: e, frame: o.frame}) }
		switch e := o.expr.(type) {
		case *ast.BinaryExpr:
			if e.Op == token.ADD {
				return joined(part(e.X), part(e.Y))
			}
			return unknown
		case *ast.Ident, *ast.SelectorExpr, *ast.IndexExpr, *ast.StarExpr:
			o = w.once(o)
		case *ast.CallExpr:
			if o.info.Types[e.Fun].IsType() && len(e.Args) == 1 && isText(typeIn(o.info, e.Args[0])) {
				o.expr = e.Args[0]
				continue
			}
			if f := function(o.info, e.Fun); f != nil && f.Pkg() != nil && o.part == 0 {
				if t, ok := w.textFrom(o.info, f, e, part); ok {
					return t
				}
			}
			return unknown
		default:
			return unknown
		}
	}
	return unknown
}

// once goes back over one variable, field or entry.
func (w *whence) once(o origin) origin {
	k := o.place()
	if w.walking[k] {
		return lost
	}
	w.walking[k] = true
	defer delete(w.walking, k)
	if v, ok := object(o.info, o.expr).(*types.Var); ok && !v.IsField() {
		return w.value(v, o.expr.Pos(), o.frame)
	}
	return lost
}

// textFrom knows a few functions of Go's library that make a path.
func (w *whence) textFrom(info *types.Info, f *types.Func, c *ast.CallExpr, part func(ast.Expr) string) (string, bool) {
	make1 := map[string]func(a string) string{"path.Dir": path.Dir, "path.Base": path.Base, "path.Clean": path.Clean, "strings.ToLower": strings.ToLower, "strings.ToUpper": strings.ToUpper, "strings.TrimSpace": strings.TrimSpace}
	make2 := map[string]func(a, b string) string{"strings.Trim": strings.Trim, "strings.TrimPrefix": strings.TrimPrefix, "strings.TrimSuffix": strings.TrimSuffix, "strings.TrimRight": strings.TrimRight, "strings.TrimLeft": strings.TrimLeft}
	name := f.FullName()
	if c.Ellipsis.IsValid() {
		return "", false
	}
	if name == "fmt.Sprintf" {
		if format, ok := text(info, first(c.Args)); ok {
			return w.sprintf(info, format, c.Args[1:], part), true
		}
		return unknown, true
	}
	if make1[name] == nil && make2[name] == nil && name != "path.Join" {
		return "", false
	}
	var args []string
	for _, a := range c.Args {
		t := part(a)
		if strings.Contains(t, unknown) {
			return unknown, true
		}
		args = append(args, t)
	}
	switch {
	case name == "path.Join":
		return path.Join(args...), true
	case make1[name] != nil:
		return make1[name](args[0]), true
	}
	return make2[name](args[0], args[1]), true
}

func (w *whence) sprintf(info *types.Info, format string, args []ast.Expr, part func(ast.Expr) string) string {
	all := ""
	for {
		before, after, found := strings.Cut(format, "%")
		all += before
		if !found {
			return all
		}
		if after != "" && after[0] == '%' {
			all, format = all+"%", after[1:]
			continue
		}
		// A width, or an argument by its number, moves what comes after it.
		if after == "" || len(args) == 0 || !strings.ContainsRune("svdxq", rune(after[0])) {
			return joined(all, unknown)
		}
		one := unknown
		if v := info.Types[args[0]].Value; v != nil && v.Kind() == constant.Int && (after[0] == 'd' || after[0] == 'v') {
			one = v.ExactString()
		} else if (after[0] == 's' || after[0] == 'v') && isText(typeIn(info, args[0])) && types.NewMethodSet(typeIn(info, args[0])).Len() == 0 {
			one = part(args[0])
		}
		all, args, format = joined(all, one), args[1:], after[1:]
	}
}

// joined puts two texts together. Two unknown parts next to each other are one.
func joined(a, b string) string {
	if strings.HasSuffix(a, unknown) && strings.HasPrefix(b, unknown) {
		b = strings.TrimPrefix(b, unknown)
	}
	return a + b
}

// typeIn gives the type of an expression, or the one that says that it is not known.
func typeIn(info *types.Info, e ast.Expr) types.Type {
	if t := info.TypeOf(e); t != nil {
		return t
	}
	return types.Typ[types.Invalid]
}

// leftBefore says that the code of a function leaves a block before this place in it, as with `if h == nil { continue }`. It is not sure if it is not known.
func (w *whence) leftBefore(at token.Pos, in *ast.BlockStmt, f *frame) (out, sure bool) {
	sure = true
	for _, x := range w.exits[w.owner(at)] {
		if x.of.End() > at || in != nil && !around(in, x.of.Pos()) || !around(x.block, at) {
			continue
		}
		is, known := w.truth(x.info, x.cond, f)
		if known && is != x.not {
			return true, true
		}
		sure = sure && known
	}
	return false, sure
}

// reached says that a call can run with the answers that hold now. If nobody knows, it can.
func (w *whence) reached(c *ast.CallExpr, f *frame) bool {
	before := w.question
	defer func() { w.question = before }()
	in := f.in(w.owner(c.Pos()))
	if out, _ := w.leftBefore(c.Pos(), nil, in); out {
		return false
	}
	for _, s := range w.stands[c] {
		w.question = nil
		if s.loops {
			continue
		} else if s.cond != nil {
			if is, known := w.truth(s.info, s.cond, in); known && is == s.not {
				return false
			}
		} else if is, known := w.inCase(s, in); known && !is {
			return false
		}
	}
	return true
}

// happens says that each call on the way to this one can run too.
func (w *whence) happens(c *ast.CallExpr) bool {
	if !w.reached(c, nil) {
		return false
	}
	return true
}

// owner gives the innermost function around a place.
func (w *whence) owner(at token.Pos) any {
	i, _ := slices.BinarySearchFunc(w.functions, at+1, func(f funcAt, p token.Pos) int { return cmp.Compare(f.node.Pos(), p) })
	for i--; i >= 0; i-- {
		if f := w.functions[i]; at < f.node.End() {
			return f.of
		} else if _, ok := f.node.(*ast.FuncDecl); ok {
			break
		}
	}
	return nil
}

// funcAt is a function in the order of the code.
type funcAt struct {
	node ast.Node
	of   any
}
