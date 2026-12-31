package main

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"path"
	"slices"
	"strings"
)

// The parts of values, and the values of calls and texts. See whence.go.

// list gives the rows of a loop.
func (w *whence) list(l *loop, f *frame) ([]origin, bool) {
	if l.stops() { // then it is not known which rows it still has
		return nil, false
	}
	return w.elements(origin{info: l.info, expr: l.stmt.X, frame: f})
}

// stops says that a loop can end before its last row. An `if err != nil` counts for nothing, as in `truth`.
func (l *loop) stops() (ends bool) {
	var look func(n ast.Node, inner bool)
	look = func(n ast.Node, inner bool) { // inner: a `break` ends something in this loop, and not the loop
		ast.Inspect(n, func(x ast.Node) bool {
			switch x := x.(type) {
			case *ast.FuncLit:
				return false
			case *ast.ReturnStmt:
				ends = true
			case *ast.BranchStmt:
				ends = ends || x.Tok == token.GOTO || x.Label != nil || x.Tok == token.BREAK && !inner
			case *ast.IfStmt:
				if b, ok := ast.Unparen(x.Cond).(*ast.BinaryExpr); ok && b.Op == token.NEQ && types.Identical(typeIn(l.info, b.X), types.Universe.Lookup("error").Type()) {
					if x.Else != nil {
						look(x.Else, inner)
					}
					return false
				}
			case *ast.ForStmt, *ast.RangeStmt, *ast.SwitchStmt, *ast.TypeSwitchStmt, *ast.SelectStmt:
				if x != n && !inner {
					look(x, true)
					return false
				}
			}
			return !ends
		})
	}
	look(l.stmt.Body, false)
	return ends
}

// isMixed says that the places of the rows of a list say nothing.
func (w *whence) isMixed(o origin) bool {
	if !w.enter() {
		return true
	}
	defer w.leave()
	o = w.quiet(o)
	if c, ok := o.expr.(*ast.CallExpr); ok && !o.mixed && o.info.Types[c.Fun].IsBuiltin() && types.ExprString(c.Fun) == "append" {
		return w.isMixed(origin{info: o.info, expr: c.Args[0], frame: o.frame}) || c.Ellipsis.IsValid() && w.isMixed(origin{info: o.info, expr: c.Args[len(c.Args)-1], frame: o.frame})
	}
	return o.mixed || o.grown != nil && w.mixed[o.at]
}

// elements gives what is in a list or a map, and whether that is all. An entry of a map is a pair with its key.
func (w *whence) elements(o origin) ([]origin, bool) {
	if !w.enter() {
		return nil, false
	}
	defer w.leave()
	if o.expr != nil { // `s.list = append(s.list, x)` is made of itself
		k := "in " + o.place()
		if w.walking[k] {
			return nil, false
		}
		w.walking[k] = true
		defer delete(w.walking, k)
	}
	o = w.follow(o, never)
	var all []origin
	switch {
	case o.unknown:
		return nil, false
	case o.isList:
		for _, e := range o.list {
			all = append(all, origin{info: o.info, expr: e, frame: o.frame})
		}
		return all, true
	case o.zero != nil:
		_, array := o.zero.Underlying().(*types.Array)
		return nil, !array
	case o.filled:
		return w.entries(o)
	case o.grown != nil:
		return w.longer(o)
	}
	switch x := o.expr.(type) {
	case *ast.CompositeLit:
		_, isArray := typeIn(o.info, x).Underlying().(*types.Array)
		for _, e := range x.Elts {
			if _, keyed := e.(*ast.KeyValueExpr); (keyed || isArray) && !isMap(typeIn(o.info, x)) { // `[...]T{2: a}`
				if keyed {
					return nil, false
				}
			}
			all = append(all, origin{info: o.info, expr: e, frame: o.frame})
		}
		return all, true
	case *ast.CallExpr:
		if !o.info.Types[x.Fun].IsBuiltin() {
			return nil, false
		}
		switch types.ExprString(ast.Unparen(x.Fun)) {
		case "make":
			return nil, len(x.Args) < 2 || isMap(typeIn(o.info, x)) || w.isZero(origin{info: o.info, expr: x.Args[1], frame: o.frame})
		case "append":
			return w.appended(o, x, func(e ast.Expr) ([]origin, bool) { return w.elements(origin{info: o.info, expr: e, frame: o.frame}) })
		}
	}
	return nil, false
}

func (w *whence) isZero(o origin) bool {
	v := w.constant(o)
	return v != nil && v.ExactString() == "0"
}

// appended gives what `append` gives. `first` gives the list that it starts with.
func (w *whence) appended(o origin, c *ast.CallExpr, first func(ast.Expr) ([]origin, bool)) ([]origin, bool) {
	all, known := first(c.Args[0])
	for _, a := range c.Args[1:] {
		if c.Ellipsis.IsValid() {
			more, ok := w.elements(origin{info: o.info, expr: a, frame: o.frame})
			all, known = append(all, more...), known && ok
		} else {
			all = append(all, origin{info: o.info, expr: a, frame: o.frame})
		}
	}
	return all, known
}

// entries gives a map with what statements put into it.
func (w *whence) entries(o origin) ([]origin, bool) {
	var made []put
	for _, p := range w.puts[o.at] {
		if !p.adds {
			made = append(made, p)
		}
	}
	first := w.scan(o.at, made, o.pos, o.frame)
	if first.filled {
		return nil, false
	}
	all, known := w.elements(first)
	for _, p := range w.puts[o.at] {
		if !p.adds || p.to > o.pos {
			continue
		}
		switch w.runs(p.steps, o.pos, o.frame, true) {
		case yes:
			p.origin.frame = o.frame
			all = append(all, p.origin)
		case no:
		default:
			return nil, false
		}
	}
	// The last one with a key is there.
	var last []origin
	keys := map[string]int{}
	for _, e := range all {
		kv, ok := e.expr.(*ast.KeyValueExpr)
		if !ok {
			return nil, false
		}
		k := w.constant(origin{info: e.info, expr: kv.Key, frame: e.frame})
		if k == nil {
			return nil, false
		}
		if i, ok := keys[k.ExactString()]; ok {
			last[i] = e
			continue
		}
		keys[k.ExactString()] = len(last)
		last = append(last, e)
	}
	return last, known
}

// longer gives a list that a loop over a known list made longer in each turn.
func (w *whence) longer(o origin) ([]origin, bool) {
	p := o.grown
	var over []step // the loops that are over
	for _, s := range p.steps {
		if s.loops && !around(s.node, o.pos) {
			over = append(over, s)
		}
	}
	if len(over) != 1 {
		return nil, false
	}
	l := w.loopOf(over[0].of.(*ast.RangeStmt))
	rows, known := w.list(l, o.frame)
	if !known {
		return nil, false
	}
	var before []put
	for _, q := range w.puts[o.at] {
		if q.to <= l.stmt.Pos() {
			before = append(before, q)
		} else if q.from != p.from && around(l.stmt, q.from) {
			return nil, false
		}
	}
	all, known := w.elements(w.scan(o.at, before, l.stmt.Pos(), o.frame))
	for i, r := range rows {
		if known {
			known = !r.unknown
		}
		f := &frame{up: o.frame, of: l, binds: l.row(r, i), path: fmt.Sprintf("%s#%d.%d", o.frame.name(), l.stmt.Pos(), i), depth: o.frame.deep() + 1}
		var inner []step
		for _, s := range p.steps {
			if around(l.stmt, s.node.Pos()) && !s.loops {
				inner = append(inner, s)
			}
		}
		out, sure := w.leftBefore(p.from, l.stmt.Body, f)
		if !sure {
			return nil, false
		} else if out {
			continue
		}
		switch w.runs(inner, token.NoPos, f, true) {
		case no:
			continue
		case yes:
		default:
			return nil, false
		}
		more, ok := w.appended(origin{info: p.info, frame: f}, ast.Unparen(p.expr).(*ast.CallExpr), func(ast.Expr) ([]origin, bool) { return nil, true })
		all, known = append(all, more...), known && ok
	}
	return all, known
}

func (f *frame) deep() int {
	if f == nil {
		return 0
	}
	return f.depth
}

func (w *whence) loopOf(s *ast.RangeStmt) *loop {
	return w.ranges[s]
}

// at gives one entry of a list or a map.
func (w *whence) at(info *types.Info, x *ast.IndexExpr, f *frame) origin {
	if _, generic := info.Types[x.X].Type.(*types.Signature); generic {
		return origin{info: info, expr: x.X, frame: f}
	}
	k := w.constant(origin{info: info, expr: x.Index, frame: f})
	if k == nil {
		return lost
	}
	all, known := w.elements(origin{info: info, expr: x.X, frame: f})
	if !known || !isMap(typeIn(info, x.X)) && w.isMixed(origin{info: info, expr: x.X, frame: f}) {
		return lost
	}
	for i, e := range all {
		if kv, ok := e.expr.(*ast.KeyValueExpr); ok {
			has := w.constant(origin{info: e.info, expr: kv.Key, frame: e.frame})
			if has == nil {
				return lost
			}
			if has.ExactString() == k.ExactString() {
				e.expr = kv.Value
				return e
			}
		} else if k.ExactString() == fmt.Sprint(i) {
			return e
		}
	}
	if isMap(typeIn(info, x.X)) {
		return origin{zero: typeIn(info, x)}
	}
	return lost
}

// selected gives a field. One that is reached through embedded structs is a field of a field.
func (w *whence) selected(info *types.Info, s *ast.SelectorExpr, f *frame) origin {
	o := w.follow(origin{info: info, expr: s.X, frame: f}, never)
	sel := info.Selections[s]
	if sel == nil || w.question != nil {
		return lost
	}
	return w.field(o, sel.Recv(), sel.Index(), s.Sel.Pos(), f)
}

// field goes down from a struct by the numbers of the fields.
func (w *whence) field(o origin, t types.Type, index []int, at token.Pos, f *frame) origin {
	for i, n := range index {
		st := structOf(t)
		if st == nil || n >= st.NumFields() {
			return lost
		}
		if i > 0 {
			o = w.follow(o, never)
		}
		v := st.Field(n)
		o = w.ofStruct(o, v.Origin(), at, f)
		t = v.Type()
	}
	return o
}

// own is a struct that is there by itself, in a variable or in a field of another one.
type own struct {
	*types.Var
	in string
}

// structAt names the struct that a value is: its literal, its `new` or its variable, with the calls on the way.
func structAt(o origin) (id any, ok bool) {
	switch {
	case o.unknown:
		return nil, false
	case o.zero != nil && o.at != nil && structOf(o.zero) != nil:
		if _, pointer := o.zero.Underlying().(*types.Pointer); !pointer {
			return own{o.at, o.path}, true
		}
	case o.expr != nil:
		switch x := o.expr.(type) {
		case *ast.CompositeLit:
			return x, true
		case *ast.CallExpr:
			if o.info.Types[x.Fun].IsBuiltin() && types.ExprString(x.Fun) == "new" {
				return x, true
			}
		}
	}
	return nil, false
}

// ofStruct gives a field of a struct: what its literal says, or nothing if that leaves it out, unless somebody sets it later. `at` and `f` are the place that reads it.
func (w *whence) ofStruct(o origin, v *types.Var, at token.Pos, f *frame) origin {
	exact, puts := isExact(v.Type()), w.puts[v]
	if exact && w.leaked[v] || !w.v.read[v.Pkg()] && (isText(v.Type()) || !exact && o.unknown) {
		return origin{unknown: true, at: v}
	}
	id, ok := structAt(o)
	if !ok {
		// Which struct it is is not known. If only one place gives the field a value, that is it.
		if len(puts) == 0 {
			return empty(v)
		}
		if len(puts) > 1 || puts[0].adds || v.Exported() || isText(v.Type()) && (puts[0].in == nil || w.without[v]) || exact && !isText(v.Type()) && !isList(v.Type()) {
			return origin{unknown: true, at: v}
		}
		return w.anyCall(puts[0], o.frame)
	}
	made := origin{zero: v.Type(), at: v, path: fmt.Sprint(w.posOf(id)), frame: o.frame}
	var later []put
	here, all := w.owner(at), true // all are set in the function that reads it
	copied := false
	for _, p := range puts {
		if p.in != nil {
			if any(p.in) == id {
				made = p.origin
				made.frame = o.frame
			}
			continue
		}
		its, ok := any(nil), false
		if p.base != nil {
			b := lost
			if p.of == here { // it can be the same one, so it has to be known
				b = w.follow(origin{info: p.info, expr: p.base, frame: f.in(p.of)}, never)
				if w.question != nil {
					return lost
				}
			} else {
				b = w.quiet(origin{info: p.info, expr: p.base, frame: o.frame.in(p.of)})
			}
			if is, known := w.isNil(b); known && is { // then this statement does not run
				continue
			} else if b.at != nil && b.at.IsField() && !w.v.read[b.at.Pkg()] && len(w.puts[b.at]) == 0 { // a struct that a library made for itself
				continue
			}
			if its, ok = structAt(b); ok && its == id && (b.copy != o.copy || b.frame.name() != o.frame.name()) { // which one is changed first is not known
				ok, copied = false, true
			}
		}
		if ok && its != id {
			continue
		}
		all = all && ok && !p.adds && here != nil && p.of == here
		later = append(later, p)
	}
	if len(puts) == 0 && empty(v).unknown { // something else gives it a value, if anything does
		return origin{unknown: true, at: v}
	} else if len(later) == 0 {
		return made
	}
	if all {
		if got, ok := w.last(v, later, at, f.in(here)); ok {
			return got
		}
		return made
	}
	p := &later[0]
	if len(later) > 1 || copied || p.adds || exact && !w.atOnce(id, p) || !exact && made.zero == nil {
		return origin{unknown: true, at: v}
	}
	return w.anyCall(*p, o.frame)
}

// anyCall gives what a statement puts into a field, if it is not known which call of its function ran it. Then what depends on the call is not known:
// `func (b *B) To(h T) *B { b.h = h; return b }`.
func (w *whence) anyCall(p put, f *frame) origin {
	o := p.origin
	if o.expr == nil || o.frame != nil {
		return o
	}
	if o.frame = f.in(p.of); o.frame == nil && len(w.callers[p.of]) > 1 {
		o.frame = &frame{of: p.of, binds: map[*types.Var]origin{}, path: "any call"}
		for v, of := range w.params {
			if of == p.of {
				o.frame.binds[v] = lost
			}
		}
	}
	return o
}

func (w *whence) posOf(id any) token.Pos {
	if n, ok := id.(interface{ Pos() token.Pos }); ok {
		return n.Pos()
	}
	return token.NoPos
}

// empty gives a field that nobody sets: it is there by itself if it is no pointer.
func empty(v *types.Var) origin {
	switch v.Type().Underlying().(type) {
	case *types.Struct, *types.Array:
		return origin{zero: v.Type(), at: v}
	}
	return origin{unknown: true, at: v}
}

// quiet looks at a value without asking for anything.
func (w *whence) quiet(o origin) origin {
	before := w.question
	w.question = nil
	r := w.follow(o, never)
	if w.question != nil {
		r = lost
	}
	w.question = before
	return r
}

// atOnce says that a field is set in each run of the function that makes the struct, and that nothing is called in between.
func (w *whence) atOnce(id any, p *put) bool {
	var body *ast.BlockStmt
	switch f := p.of.(type) {
	case *types.Func:
		body = w.v.r.bodies[f].decl.Body
	case *ast.FuncLit:
		body = f.Body
	}
	start := w.posOf(id)
	if e, ok := id.(ast.Expr); ok {
		start = e.End()
	}
	if body == nil || len(p.steps) > 0 || !around(body, start) || start > p.from {
		return false
	}
	calls := false
	ast.Inspect(body, func(x ast.Node) bool {
		switch x := x.(type) {
		case *ast.CallExpr:
			calls = calls || x.Pos() > start && x.End() < p.from
		case *ast.ForStmt, *ast.RangeStmt:
			calls = calls || around(x, start) && around(x, p.from)
		}
		return !calls
	})
	return !calls
}

// result gives what the function in a call returns. `read` is false if its code is not read, or if it is not known which function it is.
func (w *whence) result(o origin) (_ origin, read bool) {
	c := o.expr.(*ast.CallExpr)
	call := caller{origin: origin{info: o.info, expr: c, frame: o.frame}}
	var of any
	f := function(o.info, c.Fun)
	switch {
	case f == nil:
		g := w.follow(origin{info: o.info, expr: c.Fun, frame: o.frame}, never)
		if l, ok := g.expr.(*ast.FuncLit); ok {
			of, call.closed = l, g.frame
		} else if g.expr != nil {
			if m := function(g.info, g.expr); m != nil && !types.IsInterface(receiverType(m)) {
				of = m.Origin()
				call.method = g
			}
		}
	case types.IsInterface(receiverType(f)):
		s, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
		if !ok {
			return lost, false
		}
		recv := w.follow(origin{info: o.info, expr: s.X, frame: o.frame}, never)
		m := w.methodOf(recv, f)
		if m == nil && len(w.v.impls[f.Origin()]) == 1 {
			m = w.v.impls[f.Origin()][0]
		}
		if m == nil {
			return lost, !w.v.outer(f)
		}
		of = m
	default:
		of = f.Origin()
	}
	if of == nil {
		return lost, true
	}
	if w.infos[of] == nil {
		return lost, false
	}
	if o.frame.deep() > mostCalls {
		return lost, true
	}
	k := fmt.Sprintf("%s/%d", o.frame.name(), c.Pos())
	in := w.entered[k]
	if in == nil || in.of != of || in.from != o.frame {
		up := o.frame
		if _, ok := of.(*ast.FuncLit); ok {
			up = call.closed // what it has from the function around it
		}
		in = &frame{up: up, of: of, binds: w.bind(of, call), path: k, depth: o.frame.deep() + 1, call: c, from: o.frame}
		w.entered[k] = in
	}
	for _, r := range w.returns[of] {
		switch w.runs(r.steps, token.NoPos, in, true) {
		case no:
			continue
		case yes:
		default:
			return lost, true
		}
		i := max(o.part-1, 0)
		switch {
		case len(r.stmt.Results) == 1 && isTuple(typeIn(r.info, r.stmt.Results[0])):
			return origin{info: r.info, expr: r.stmt.Results[0], part: i + 1, frame: in}, true
		case i < len(r.stmt.Results):
			return origin{info: r.info, expr: r.stmt.Results[i], frame: in}, true
		}
		return lost, true
	}
	return lost, true
}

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
			r, read := w.result(o)
			if !read {
				return unknown
			}
			o = r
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
	switch x := o.expr.(type) {
	case *ast.StarExpr:
		return lost
	case *ast.IndexExpr:
		return w.at(o.info, x, o.frame)
	case *ast.SelectorExpr:
		if v, ok := object(o.info, x).(*types.Var); ok && v.IsField() {
			return w.selected(o.info, x, o.frame)
		}
	}
	if v, ok := object(o.info, o.expr).(*types.Var); ok {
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

func isList(t types.Type) bool {
	switch t.Underlying().(type) {
	case *types.Slice, *types.Map, *types.Array:
		return true
	}
	return false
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
			if l, ok := s.of.(*ast.RangeStmt); ok {
				if w.empty[turn{w.loopOf(l), in.base().name()}] {
					return false
				}
				if rows, known := w.list(w.loopOf(l), in); known && len(rows) == 0 && w.question == nil {
					return false
				}
			}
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
	for _, by := range w.calls {
		if call, ok := by.expr.(*ast.CallExpr); ok && !w.reached(call, by.frame) {
			return false
		}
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
