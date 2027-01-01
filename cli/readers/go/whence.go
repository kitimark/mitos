package main

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// Where a value comes from: the way back from a place in the code to the expression that made what is there. `flow.go` goes forward, for functions and for
// nothing else. This goes back, for the few values that a route is made of: a router, a path and a handler.
//
// These three have to come from one run of the code. So nothing here gives a list of what a value can be. It gives one value, or says that it is not known, or asks if a
// condition is true. `each` tries each answer, and all three values are read with the same one. Only what stands in the function of the route is looked at: a parameter, a
// row of a loop, an entry of a list, a field and what a call gives are not known.
//
//   - A condition is worked out if it is about texts, numbers or nil that are known, and no error happens. If it is about a setting that is not known, both ways are tried.
//     If all that it is about is known, but not what it says, the value is not known.
//   - A statement counts where it stands: a later one that surely runs hides what was before.
//   - What is changed through a pointer, by a closure or in an earlier turn of a loop is not known.

// Above these numbers of steps back and of ways to try, a value counts as not known.
const mostSteps, mostWays = 60, 4000

// These stop what goes in circles: how deep one value can stand in others, and how much one route can cost. Then it is a hole.
const mostDeep, mostWork = 300, 400000

// origin is an expression in one frame. With `part` it is one of the values that it gives, counted from 1.
type origin struct {
	info  *types.Info
	expr  ast.Expr
	part  int
	frame *frame
	// Without an expression it is one of these.
	zero    types.Type // nil, or what a variable is that nobody gave a value
	at      *types.Var // that variable
	unknown bool
	// It is a parameter of a function that nothing calls or keeps.
	uncalled bool
}

func (o origin) typeOf() types.Type {
	if o.expr == nil {
		return o.zero
	}
	return typeIn(o.info, o.expr)
}

// place names this expression in this frame.
func (o origin) place() string {
	return fmt.Sprintf("%d-%d %s", o.expr.Pos(), o.expr.End(), o.frame.name())
}

var lost = origin{unknown: true}

// frame is a function that was entered to see what it returns, with what the call gives to its parameters. The places where nobody entered anything have none.
type frame struct {
	up    *frame
	of    any // a function, or a function without a name
	binds map[*types.Var]origin
	path  string // the calls on the way
	depth int
	call  *ast.CallExpr
	from  *frame // where the call stands
}

// in gives the frame of a function, or none if it was not entered.
func (f *frame) in(of any) *frame {
	for ; f != nil && f.of != of; f = f.up {
	}
	return f
}

func (f *frame) name() string {
	if f == nil {
		return ""
	}
	return f.path
}

// put is a value that a variable gets.
type put struct {
	origin
	in       *ast.CompositeLit // the struct whose field gets it
	base     ast.Expr          // the struct before the dot, if a statement sets its field
	adds     bool              // `m[k] = v` of a map
	from, to token.Pos         // the statement
	steps    []step
	of       any // the function
}

// step is something around a statement that decides if it runs.
type step struct {
	node  ast.Node // the part of it that has the statement
	cond  ast.Expr // of an `if`
	not   bool     // it stands behind `else`
	of    ast.Stmt // the switch or the loop
	loops bool
	info  *types.Info
}

// need is what a value needs to be known.
type need struct {
	choice string // which of two ways
}

type whence struct {
	v         *values
	puts      map[*types.Var][]put
	leaked    map[*types.Var]bool // what else can change it is not seen
	callers   map[*types.Func][]*ast.CallExpr
	homes     map[*types.Var]any // the function of each of its variables
	params    map[*types.Var]any
	loops     map[*types.Var]bool
	infos     map[any]*types.Info
	drives    []origin // those that get a request which the program made
	within    map[any][]*ast.FuncLit
	exits     map[any][]exit
	stands    map[*ast.CallExpr][]step // what stands around each call
	functions []funcAt
	walking   map[string]bool
	question  *need // what the last value needed and did not have
	// The answers that hold now.
	chosen map[string]bool
	ways   int
	deep   int
	work   int
}

// each calls `try` with each set of answers that it asks for. It is false if there are too many, or if there was nothing to try.
func (w *whence) each(try func()) bool {
	w.ways, w.work, w.deep = 0, 0, 0
	w.chosen = map[string]bool{}
	some := false
	return w.answer(try, &some) && some
}

// ask notes what a value needs. The first one counts: what is read after it can only guess.
func (w *whence) ask(n need) {
	if w.question == nil {
		w.question = &n
	}
}

// enter counts one step more on the way to a value. It is false if this value goes too deep or costs too much. Each enter has its leave.
func (w *whence) enter() bool {
	w.work++
	if w.deep > mostDeep || w.work > mostWork {
		return false
	}
	w.deep++
	return true
}

func (w *whence) leave() { w.deep-- }

func (w *whence) answer(try func(), some *bool) bool {
	if w.ways++; w.ways > mostWays || w.work > mostWork {
		return false
	}
	w.question = nil
	if try(); w.work > mostWork {
		return false
	} else if w.question == nil {
		*some = true
		return true
	}
	q := w.question
	w.question = nil
	for _, way := range []bool{true, false} {
		w.chosen[q.choice] = way
		if !w.answer(try, some) {
			return false
		}
	}
	delete(w.chosen, q.choice)
	return true
}

func around(n ast.Node, p token.Pos) bool {
	if d, ok := n.(*ast.FuncDecl); n == nil || ok && d == nil {
		return false
	}
	return n.Pos() <= p && p < n.End()
}

func never(*types.Info, *ast.CallExpr) bool  { return false }
func always(*types.Info, *ast.CallExpr) bool { return true }

// follow goes back over variables, fields, lists and the results of functions to the expression that made a value: a literal, a function, a call of code that is not
// read, or one that `stop` wants to see.
func (w *whence) follow(o origin, stop func(*types.Info, *ast.CallExpr) bool) origin {
	if !w.enter() {
		return lost
	}
	defer w.leave()
	for range mostSteps {
		if o.expr == nil {
			return o
		}
		o.expr = ast.Unparen(o.expr)
		if o.info.Types[o.expr].Value != nil { // `true`
			return o
		}
		if o.info.Types[o.expr].IsNil() {
			return origin{zero: types.Typ[types.UntypedNil]}
		}
		if function(o.info, o.expr) != nil {
			return o
		}
		switch x := o.expr.(type) {
		case *ast.UnaryExpr:
			if x.Op != token.AND {
				return lost
			}
			o.expr = x.X
		case *ast.StarExpr:
			o.expr = x.X
		case *ast.TypeAssertExpr:
			if o.part > 1 {
				return lost
			}
			o.expr, o.part = x.X, 0
		case *ast.Ident, *ast.SelectorExpr:
			v, _ := object(o.info, x).(*types.Var)
			if v == nil {
				return lost
			}
			k := o.place()
			if w.walking[k] { // it is made of itself
				return lost
			}
			w.walking[k] = true
			defer delete(w.walking, k)
			if v.IsField() {
				return origin{unknown: true, at: v}
			}
			o = w.value(v, x.Pos(), o.frame)
		case *ast.CallExpr:
			if tv := o.info.Types[x.Fun]; tv.IsType() && len(x.Args) == 1 {
				o.expr = x.Args[0]
				continue
			} else if tv.IsBuiltin() || stop(o.info, x) {
				return o
			}
			return o
		default:
			return o
		}
	}
	return lost
}

func isExact(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return true
	case *types.Slice, *types.Map, *types.Array:
		return u != nil
	}
	return false
}

func isMap(t types.Type) bool { _, ok := t.Underlying().(*types.Map); return ok }

// value gives what a variable has at a place. `f` is the frame of the code that reads it.
func (w *whence) value(v *types.Var, at token.Pos, f *frame) origin {
	v = v.Origin()
	exact := isExact(v.Type())
	if w.leaked[v] && routerOf(v.Type()) == nil {
		return origin{unknown: true, at: v}
	}
	home := w.homes[v]
	f = f.in(home)
	var puts []put
	set := 0
	for _, p := range w.puts[v] {
		if p.adds { // a map
			return lost
		}
		if puts = append(puts, p); p.zero == nil {
			set++
		}
	}
	if home == nil { // a variable of a package
		if !w.v.read[v.Pkg()] {
			return origin{unknown: true, at: v}
		}
		if set == 1 {
			for _, p := range puts {
				if p.zero == nil && (p.of == nil || !exact) {
					return p.origin
				}
			}
			return lost
		}
		if set == 0 {
			return origin{zero: v.Type(), at: v}
		}
		return lost
	}
	outside := func(p put) bool { return p.of != home }
	if slices.ContainsFunc(w.puts[v], outside) { // a function without a name sets it, and that can run at any time
		if set == 1 && !exact {
			for _, p := range puts {
				if p.zero == nil {
					return p.origin
				}
			}
		}
		return lost
	}
	if l := w.litAround(home, at); l != nil { // it is read in a function without a name, which can run later
		for _, p := range w.puts[v] {
			if p.to > l.Pos() && !around(l, p.from) || slices.ContainsFunc(p.steps, func(s step) bool { return s.loops && around(s.node, l.Pos()) && p.to > l.Pos() }) {
				return lost
			}
		}
		at = l.Pos()
	}
	return w.scan(v, puts, at, f)
}

// litAround gives the outermost function without a name in this one that has a place.
func (w *whence) litAround(of any, at token.Pos) *ast.FuncLit {
	for _, l := range w.within[of] {
		if around(l, at) {
			return l
		}
	}
	return nil
}

// scan looks for the last statement before a place that gives a variable its value.
func (w *whence) scan(v *types.Var, puts []put, at token.Pos, f *frame) origin {
	if o, ok := w.last(v, puts, at, f); ok {
		return o
	}
	if of := w.params[v]; of != nil { // who calls it is not looked for
		f, named := of.(*types.Func)
		return origin{unknown: true, uncalled: named && len(w.callers[f]) == 0 && !w.v.r.stored[w.v.r.name(f)]}
	}
	if w.loops[v] {
		return lost
	}
	return origin{zero: v.Type(), at: v, frame: f}
}

// last is `scan` without what a variable has at the start of the function.
func (w *whence) last(v *types.Var, puts []put, at token.Pos, f *frame) (_ origin, ok bool) {
	exact := isExact(v.Type())
	var found *put
	for i := len(puts) - 1; i >= 0; i-- { // they are in the order of the code
		p := &puts[i]
		if p.to > at {
			continue
		}
		switch w.runs(p.steps, at, f, exact) {
		case yes:
			found = p
		case no:
			continue
		default:
			return lost, true
		}
		break
	}
	// A later statement of a loop around this place gave it another value in the last turn.
	for _, p := range puts {
		if p.to <= at || !exact && p.from <= at {
			continue
		}
		for _, s := range p.steps {
			if s.loops && around(s.node, at) && !(found != nil && around(s.node, found.from)) {
				return lost, true
			}
		}
	}
	if found != nil {
		o := found.origin
		if o.frame == nil {
			o.frame = f
		}
		return o, true
	}
	return origin{}, false
}

type ran int

const (
	yes ran = iota
	no
	maybe
)

// runs says whether a statement ran before a place that it does not have around it.
func (w *whence) runs(steps []step, at token.Pos, f *frame, exact bool) ran {
	for _, s := range steps {
		if around(s.node, at) {
			continue
		}
		if at.IsValid() && leavesFrom(s.node) {
			return no
		}
		switch {
		case s.loops:
			return maybe
		case s.cond != nil:
			is, known := w.decide(s, f)
			if !known {
				return maybe
			} else if is == s.not {
				return no
			}
		case s.of != nil:
			is, known := w.inCase(s, f)
			if !known {
				return maybe
			} else if !is {
				return no
			}
		}
	}
	return yes
}

// leavesFrom is for the part of an `if` or a `switch`.
func leavesFrom(n ast.Node) bool {
	switch n := n.(type) {
	case *ast.BlockStmt:
		return leaves(n.List)
	case *ast.CaseClause:
		return leaves(n.Body)
	}
	return false
}

// leaves says that some statements end with one that does not go on behind them.
func leaves(list []ast.Stmt) bool {
	if len(list) == 0 {
		return false
	}
	switch s := list[len(list)-1].(type) {
	case *ast.ReturnStmt:
		return true
	case *ast.BranchStmt:
		return s.Tok != token.FALLTHROUGH && s.Tok != token.BREAK
	case *ast.ExprStmt:
		if c, ok := s.X.(*ast.CallExpr); ok {
			id, ok := c.Fun.(*ast.Ident)
			return ok && id.Name == "panic"
		}
	}
	return false
}

// decide works out the condition of a step, or asks for it.
func (w *whence) decide(s step, f *frame) (is, known bool) {
	if is, known = w.truth(s.info, s.cond, f); known || w.question != nil {
		return is, known
	}
	// If all that it is about is known, then it has one answer, and only this program does not see which one.
	hidden := false
	ast.Inspect(s.cond, func(x ast.Node) bool {
		if c, ok := x.(*ast.CallExpr); ok && !s.info.Types[c.Fun].IsType() {
			for _, a := range c.Args {
				hidden = hidden || isText(typeIn(s.info, a)) && s.info.Types[a].Value == nil && w.constant(origin{info: s.info, expr: a, frame: f}) != nil
			}
		}
		return !hidden
	})
	if !hidden && w.question == nil {
		w.ask(need{choice: w.key(s.info, s.cond, f)})
	}
	return false, false
}

// key names a condition. The same words about the same variables are the same condition, if nobody changes them.
func (w *whence) key(info *types.Info, e ast.Expr, f *frame) string {
	k, same := f.name()+"|"+types.ExprString(e), true
	ast.Inspect(e, func(x ast.Node) bool {
		switch x := x.(type) {
		case *ast.CallExpr:
			same = same && info.Types[x.Fun].IsBuiltin()
		case *ast.Ident:
			if v, ok := info.Uses[x].(*types.Var); ok {
				k += fmt.Sprintf(" %d", v.Pos())
				same = same && len(w.puts[v.Origin()]) < 2
			}
		}
		return true
	})
	if !same {
		k += fmt.Sprintf(" at %d", e.Pos())
	}
	return k
}

// truth works out a condition from what is known.
func (w *whence) truth(info *types.Info, e ast.Expr, f *frame) (is, known bool) {
	if !w.enter() {
		return false, false
	}
	defer w.leave()
	e = ast.Unparen(e)
	if v := info.Types[e].Value; v != nil && v.Kind() == constant.Bool {
		return constant.BoolVal(v), true
	}
	if is, known = w.chosen[w.key(info, e, f)]; known {
		return is, true
	}
	switch x := e.(type) {
	case *ast.UnaryExpr:
		if x.Op == token.NOT {
			is, known = w.truth(info, x.X, f)
			return !is, known
		}
	case *ast.BinaryExpr:
		switch x.Op {
		case token.LAND, token.LOR:
			a, aKnown := w.truth(info, x.X, f)
			if aKnown && a == (x.Op == token.LOR) {
				return a, true
			}
			b, bKnown := w.truth(info, x.Y, f)
			if bKnown && (aKnown || b == (x.Op == token.LOR)) {
				return b, true
			}
			return false, false
		case token.EQL, token.NEQ, token.LSS, token.GTR, token.LEQ, token.GEQ:
			if info.Types[x.Y].IsNil() || info.Types[x.X].IsNil() {
				y := x.X
				if info.Types[x.X].IsNil() {
					y = x.Y
				}
				if types.Identical(typeIn(info, y), types.Universe.Lookup("error").Type()) { // with an error the program does something else
					return x.Op == token.EQL, true
				}
				is, known = w.isNil(origin{info: info, expr: y, frame: f})
				return is == (x.Op == token.EQL), known
			}
			a, b := w.constant(origin{info: info, expr: x.X, frame: f}), w.constant(origin{info: info, expr: x.Y, frame: f})
			if a != nil && b != nil && a.Kind() == b.Kind() {
				return constant.Compare(a, x.Op, b), true
			}
		}
	case *ast.Ident, *ast.SelectorExpr:
		if v := w.constant(origin{info: info, expr: e, frame: f}); v != nil && v.Kind() == constant.Bool {
			return constant.BoolVal(v), true
		}
	case *ast.CallExpr:
		if g := function(info, x.Fun); g != nil && g.Pkg() != nil && g.Pkg().Path() == "strings" && len(x.Args) == 2 {
			does := map[string]func(a, b string) bool{"HasPrefix": strings.HasPrefix, "HasSuffix": strings.HasSuffix, "Contains": strings.Contains}[g.Name()]
			if does != nil {
				a, b := w.text(origin{info: info, expr: x.Args[0], frame: f}), w.text(origin{info: info, expr: x.Args[1], frame: f})
				if !strings.Contains(a+b, unknown) {
					return does(a, b), true
				}
			}
		}
	}
	return false, false
}

func (w *whence) isNil(o origin) (is, known bool) {
	o = w.follow(o, never)
	switch {
	case o.unknown:
		return false, false
	case o.zero != nil:
		switch o.zero.Underlying().(type) {
		case *types.Basic, *types.Pointer, *types.Interface, *types.Signature, *types.Slice, *types.Map, *types.Chan:
			return true, true
		}
		return false, true
	case o.expr != nil:
		c, ok := o.expr.(*ast.CallExpr)
		if !ok || o.info.Types[c.Fun].IsBuiltin() || routerOf(typeIn(o.info, c)) != nil {
			return false, true
		}
	}
	return false, false
}

// constant gives the text, the number or the truth of an expression, or nil.
func (w *whence) constant(o origin) constant.Value {
	if o.expr != nil {
		if v := o.info.Types[o.expr].Value; v != nil {
			return v
		}
		t := typeIn(o.info, o.expr)
		if isText(t) {
			if s := w.text(o); !strings.Contains(s, unknown) {
				return constant.MakeString(s)
			}
			return nil
		}
		if o = w.follow(o, always); o.expr != nil {
			return o.info.Types[o.expr].Value
		}
	}
	if o.zero != nil {
		if b, ok := o.zero.Underlying().(*types.Basic); ok && b.Info()&types.IsBoolean != 0 {
			return constant.MakeBool(false)
		} else if ok && b.Info()&types.IsInteger != 0 {
			return constant.MakeInt64(0)
		}
	}
	return nil
}

// inCase says whether a switch runs one of its clauses.
func (w *whence) inCase(s step, f *frame) (is, known bool) {
	if sw, ok := s.of.(*ast.SwitchStmt); ok {
		falling := slices.ContainsFunc(sw.Body.List, func(c ast.Stmt) bool { return falls(c.(*ast.CaseClause)) })
		start, sure := w.starts(s.info, sw, f) // the first clause that it takes
		me := slices.Index(sw.Body.List, s.node.(ast.Stmt))
		if sure {
			for start >= 0 && start < me && falls(sw.Body.List[start].(*ast.CaseClause)) {
				start++
			}
			return start == me, true
		}
		if falling { // then more than one can run
			return false, false
		}
		if is, known := w.takes(s.info, sw, s.node.(*ast.CaseClause), f); known && !is && s.node.(*ast.CaseClause).List != nil {
			return false, true
		}
	}
	if w.question != nil {
		return false, false
	}
	// One of them runs, and the question is about the clause.
	key := func(c ast.Node) string { return fmt.Sprintf("%s|%d", f.name(), c.Pos()) }
	if body, ok := bodyOf(s.of); ok {
		for _, c := range body.List {
			if c != s.node && w.chosen[key(c)] {
				return false, true
			}
		}
	}
	if is, known = w.chosen[key(s.node)]; !known {
		w.ask(need{choice: key(s.node)})
	}
	return is, known
}

// starts gives the clause that a switch takes first, or -1 if it takes none.
func (w *whence) starts(info *types.Info, sw *ast.SwitchStmt, f *frame) (at int, known bool) {
	other := -1
	for i, c := range sw.Body.List {
		c := c.(*ast.CaseClause)
		if c.List == nil {
			other = i
		} else if is, known := w.takes(info, sw, c, f); !known {
			return -1, false
		} else if is {
			return i, true
		}
	}
	return other, true
}

// takes says whether the value of a switch is one of those of a clause.
func (w *whence) takes(info *types.Info, sw *ast.SwitchStmt, c *ast.CaseClause, f *frame) (is, known bool) {
	known = true
	for _, e := range c.List {
		var one, sure bool
		if sw.Tag == nil {
			one, sure = w.truth(info, e, f)
		} else if a, b := w.constant(origin{info: info, expr: sw.Tag, frame: f}), w.constant(origin{info: info, expr: e, frame: f}); a != nil && b != nil && a.Kind() == b.Kind() {
			one, sure = constant.Compare(a, token.EQL, b), true
		}
		if one && sure {
			return true, true
		}
		known = known && sure
	}
	return false, known
}

func bodyOf(s ast.Stmt) (*ast.BlockStmt, bool) {
	switch s := s.(type) {
	case *ast.SwitchStmt:
		return s.Body, true
	case *ast.TypeSwitchStmt:
		return s.Body, true
	case *ast.SelectStmt:
		return s.Body, true
	}
	return nil, false
}

func falls(c *ast.CaseClause) bool {
	if len(c.Body) == 0 {
		return false
	}
	b, ok := c.Body[len(c.Body)-1].(*ast.BranchStmt)
	return ok && b.Tok == token.FALLTHROUGH
}
