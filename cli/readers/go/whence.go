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
// These three have to come from one run of the code. So nothing here gives a list of what a value can be. It gives one value, or says that it is not known, or
// asks: who calls this function, which row does the loop have now, is this condition true, which of these functions is it. `each` tries each answer, and all three
// values are read with the same one. So a table of routes, a helper `handle(path, h)` and `if old { p, h = "/old", a }` give the pairs that can really happen and no other.
//
//   - A caller, a row and a function are asked for only if a value needs them.
//   - A condition is worked out if it is about texts, numbers, lists or nil that are known, and no error happens. If it is about a setting that is not known, both ways are
//     tried. If all that it is about is known, but not what it says, the value is not known.
//   - A statement counts where it stands: a later one that surely runs hides what was before.
//   - A field belongs to one struct, which is a literal, a `new` or a variable. If somebody sets it later, it is known only if that is done at once.
//   - What is changed through a pointer, by a closure, by another function or in an earlier turn of a loop is not known.

// Above these numbers of calls around a place, of steps back and of ways to try, a value counts as not known.
const mostCalls, mostSteps, mostWays = 12, 60, 40000

// These stop what goes in circles: how deep one value can stand in others, and how much one route can cost. Then it is a hole.
const mostDeep, mostWork = 300, 4000000

// origin is an expression in one frame. With `part` it is one of the values that it gives, counted from 1.
type origin struct {
	info  *types.Info
	expr  ast.Expr
	part  int
	frame *frame
	// Without an expression it is one of these.
	list    []ast.Expr // with isList: the last arguments of a call
	isList  bool
	number  constant.Value // the place of a row in a list
	zero    types.Type     // nil, or what a variable is that nobody gave a value
	at      *types.Var     // that variable, or a map that is filled after it was made, read at pos
	filled  bool
	grown   *put // a list that a loop made longer
	pos     token.Pos
	path    string     // of a router in a struct: which struct
	copy    *types.Var // the variable that has its own copy of a struct
	mixed   bool       // somebody sorted this list, so the place of a row says nothing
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
	of    any // a function, a function without a name, or a loop
	binds map[*types.Var]origin
	path  string // the calls on the way
	depth int
	call  *ast.CallExpr
	from  *frame // where the call stands
}

// isTurn says that this is only one turn of a loop in the function above.
func (f *frame) isTurn() bool { _, ok := f.of.(*loop); return ok }

// base gives the frame of the function.
func (f *frame) base() *frame {
	for f != nil && f.isTurn() {
		f = f.up
	}
	return f
}

func (f *frame) get(v *types.Var) (origin, bool) {
	for ; f != nil; f = f.up {
		if o, ok := f.binds[v]; ok {
			return o, true
		}
	}
	return origin{}, false
}

// in gives the frame of a function, or none if it was not entered. A turn of a loop in it is kept.
func (f *frame) in(of any) *frame {
	var inner *frame
	for ; f != nil; f = f.up {
		if f.isTurn() {
			if inner == nil {
				inner = f
			}
			continue
		}
		if f.of == of {
			break
		}
		inner = nil
	}
	if inner != nil {
		return inner
	}
	return f
}

// has says that this is a turn of a loop.
func (f *frame) has(l *loop) bool {
	for ; f != nil; f = f.up {
		if f.of == any(l) {
			return true
		}
	}
	return false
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
	of     any    // who calls this function
	loop   *loop  // which row it has now, in this frame
	choice string // which of two ways
	frame  *frame
}

type caller struct {
	origin
	closed *frame   // of a function without a name: the frame around it
	method origin   // the method that is called, if a variable has it
	passed ast.Expr // a router calls this function with a part of itself: `r.Route("/a", f)`
	guess  bool     // the call does not name the function
}

type loop struct {
	info *types.Info
	stmt *ast.RangeStmt
	in   any
}

type turn struct {
	loop *loop
	path string
}

type whence struct {
	v         *values
	puts      map[*types.Var][]put
	leaked    map[*types.Var]bool // what else can change it is not seen
	without   map[*types.Var]bool // some struct leaves this field out
	nested    map[*types.Var]bool // see filled
	mixed     map[*types.Var]bool // lists that somebody sorts
	blind     []origin            // calls of functions that nobody knows
	ranges    map[*ast.RangeStmt]*loop
	homes     map[*types.Var]any // the function of each of its variables
	params    map[*types.Var]any
	loops     map[*types.Var]*loop
	callers   map[any][]caller
	returns   map[any][]result
	infos     map[any]*types.Info
	serving   map[any][]origin // each value whose ServeHTTP a function calls
	drives    []origin         // those that get a request which the program made
	within    map[any][]*ast.FuncLit
	exits     map[any][]exit
	stands    map[*ast.CallExpr][]step // what stands around each call
	functions []funcAt
	entered   map[string]*frame
	walking   map[string]bool
	question  *need // what the last value needed and did not have
	// The answers that hold now.
	bound  map[*types.Var]origin
	chain  []any
	calls  map[any]caller // for each function in the chain
	rows   map[turn]map[*types.Var]origin
	turns  map[turn]int
	empty  map[turn]bool
	chosen map[string]bool
	ways   int
	deep   int
	work   int
	// how many ways and how much work the caller that is tried now has, and whether nothing behind it is looked for
	mostWays, mostWork int
	near               bool
}

// each calls `try` with each set of answers that it asks for. It is false if there are too many, or if there was nothing to try.
func (w *whence) each(try func()) bool {
	w.ways, w.work, w.deep, w.mostWays, w.mostWork, w.near = 0, 0, 0, mostWays, mostWork, false
	w.bound, w.chain, w.calls, w.rows, w.empty, w.chosen = map[*types.Var]origin{}, nil, map[any]caller{}, map[turn]map[*types.Var]origin{}, map[turn]bool{}, map[string]bool{}
	w.turns = map[turn]int{}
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
	if w.deep > mostDeep || w.work > w.mostWork {
		return false
	}
	w.deep++
	return true
}

func (w *whence) leave() { w.deep-- }

func (w *whence) answer(try func(), some *bool) bool {
	if w.ways++; w.ways > w.mostWays || w.work > w.mostWork {
		return false
	}
	w.question = nil
	for of, c := range w.calls {
		if c.guess && !w.agrees(c, of) && w.question == nil {
			*some = true
			return true // this call is one of another function
		}
	}
	if w.question == nil {
		if try(); w.work > w.mostWork {
			return false
		} else if w.question == nil {
			*some = true
			return true
		}
	}
	q := w.question
	for q.loop != nil { // the list can need an answer first
		w.question = nil
		if w.list(q.loop, q.frame); w.question == nil {
			break
		}
		if q = w.question; w.ways > w.mostWays {
			return false
		}
		w.ways++
	}
	w.question = nil
	switch {
	case q.loop != nil:
		return w.eachRow(q, try, some)
	case q.of != nil:
		return w.eachCall(q.of, try, some)
	}
	for _, way := range []bool{true, false} {
		w.chosen[q.choice] = way
		if !w.answer(try, some) {
			return false
		}
	}
	delete(w.chosen, q.choice)
	return true
}

func (w *whence) eachRow(q *need, try func(), some *bool) bool {
	rows, known := w.list(q.loop, q.frame)
	mixed := w.isMixed(origin{info: q.loop.info, expr: q.loop.stmt.X, frame: q.frame})
	k := turn{q.loop, q.frame.base().name()}
	defer func() { delete(w.rows, k); delete(w.empty, k) }()
	if known && len(rows) == 0 {
		w.empty[k] = true
		w.rows[k] = q.loop.row(lost, 0)
		return w.answer(try, some)
	}
	if !known {
		rows = append(rows, lost)
	}
	defer delete(w.turns, k)
	for i, r := range rows {
		if w.rows[k], w.turns[k] = q.loop.row(r, i), i; mixed && q.loop.stmt.Key != nil && !isMap(typeIn(q.loop.info, q.loop.stmt.X)) {
			for v := range q.loop.keyed() {
				w.rows[k][v] = lost
			}
		}
		if !w.answer(try, some) {
			return false
		}
	}
	return true
}

// keyed gives the variable that has the place of a row.
func (l *loop) keyed() map[*types.Var]bool {
	all := map[*types.Var]bool{}
	for v := range (&loop{l.info, &ast.RangeStmt{Key: l.stmt.Key}, l.in}).row(lost, 0) {
		all[v] = true
	}
	return all
}

// row gives the variables of a loop in one turn.
func (l *loop) row(o origin, i int) map[*types.Var]origin {
	b := map[*types.Var]origin{}
	set := func(e ast.Expr, o origin) {
		if id, ok := e.(*ast.Ident); ok {
			v, _ := l.info.Defs[id].(*types.Var)
			if v == nil {
				v, _ = l.info.Uses[id].(*types.Var)
			}
			if v != nil {
				b[v] = o
			}
		}
	}
	key := origin{number: constant.MakeInt64(int64(i))}
	if kv, ok := o.expr.(*ast.KeyValueExpr); ok {
		key = origin{info: o.info, expr: kv.Key, frame: o.frame}
		o.expr = kv.Value
	} else if o.unknown {
		key = lost
	}
	set(l.stmt.Key, key)
	set(l.stmt.Value, o)
	return b
}

func (w *whence) eachCall(of any, try func(), some *bool) bool {
	if slices.Contains(w.chain, of) {
		return false
	}
	var calls, itself []caller
	all := w.callers[of]
	if len(w.chain) >= mostCalls || w.near && len(w.chain) > 0 { // too far away: what this function gets is not known, and what stands nearer still is
		calls, all = append(calls, caller{origin: lost}), nil
	}
	for _, c := range all {
		switch {
		case w.isIn(c, of):
			itself = append(itself, c)
		case slices.ContainsFunc(w.chain, func(f any) bool { return w.isIn(c, f) }): // two functions that call each other
			calls = append(calls, caller{origin: lost})
		default:
			calls = append(calls, c)
		}
	}
	if len(calls) == 0 { // nobody here calls it
		f, named := of.(*types.Func)
		calls = append(calls, caller{origin: origin{unknown: true, uncalled: named && !w.v.r.stored[w.v.r.name(f)]}})
	}
	w.chain = append(w.chain, of)
	defer func() { w.chain = w.chain[:len(w.chain)-1]; delete(w.calls, of) }()
	for _, c := range calls {
		binds := []map[*types.Var]origin{w.bind(of, c)}
		if len(itself) > 0 { // it has any value where it changes one, and the same value where it does not
			again := map[*types.Var]origin{}
			for v, o := range binds[0] {
				again[v] = o
				for _, c := range itself {
					if o := w.bind(of, c)[v]; o.expr == nil || object(o.info, o.expr) != v {
						again[v] = lost
					}
				}
			}
			binds = append(binds, again)
		}
		for _, b := range binds {
			for v, o := range b {
				w.bound[v] = o
			}
			w.calls[of] = c
			first := len(w.chain) == 1
			if first { // each caller has its own share, so one that is hard to follow does not make the others a hole
				n := len(calls) * len(binds)
				w.ways, w.work, w.mostWays, w.mostWork = 0, 0, max(mostWays/n, 2000), max(mostWork/n, 200000)
			}
			whole := w.answer(try, some)
			if !whole && first {
				w.ways, w.work, w.deep, w.near = 0, 0, 0, true
				whole = w.answer(try, some)
				w.near = false
			}
			for v := range b {
				delete(w.bound, v)
			}
			if !whole {
				return false
			}
		}
	}
	return true
}

// agrees says that a call which does not name its function can be one of this function, with the answers that hold now.
func (w *whence) agrees(c caller, of any) bool {
	call := c.expr.(*ast.CallExpr)
	f, _ := of.(*types.Func)
	if m := function(c.info, call.Fun); m != nil { // a method of an interface
		s, ok := ast.Unparen(call.Fun).(*ast.SelectorExpr)
		if !ok {
			return true
		}
		g := w.methodOf(w.follow(origin{info: c.info, expr: s.X}, never), m)
		return g == nil || g == f
	}
	o := w.follow(origin{info: c.info, expr: call.Fun}, never)
	if l, ok := o.expr.(*ast.FuncLit); ok {
		return any(l) == of
	} else if o.expr != nil {
		if g := function(o.info, o.expr); g != nil && !types.IsInterface(receiverType(g)) {
			return g.Origin() == f
		}
	}
	return true
}

// methodOf gives the method that a call of m runs on a value, or nil if the type of the value is not known.
func (w *whence) methodOf(o origin, m *types.Func) *types.Func {
	t := o.typeOf()
	if o.unknown || t == nil || types.IsInterface(t) {
		return nil
	}
	x, _, _ := types.LookupFieldOrMethod(t, true, m.Pkg(), m.Name())
	f, ok := x.(*types.Func)
	if !ok || types.IsInterface(receiverType(f)) {
		return nil
	}
	return f.Origin()
}

// isIn says that a call stands inside of a function.
func (w *whence) isIn(c caller, of any) bool {
	switch f := of.(type) {
	case *types.Func:
		return around(w.v.r.bodies[f].decl, c.expr.Pos())
	case *ast.FuncLit:
		return around(f, c.expr.Pos())
	}
	return false
}

func around(n ast.Node, p token.Pos) bool {
	if d, ok := n.(*ast.FuncDecl); n == nil || ok && d == nil {
		return false
	}
	return n.Pos() <= p && p < n.End()
}

// bind gives each parameter of a function what this call has for it.
func (w *whence) bind(of any, c caller) map[*types.Var]origin {
	b := map[*types.Var]origin{}
	var sig *types.Signature
	switch f := of.(type) {
	case *types.Func:
		sig = f.Signature()
	case *ast.FuncLit:
		if info := w.infos[of]; info != nil {
			sig, _ = typeIn(info, f).(*types.Signature)
		}
	}
	if sig == nil {
		return b
	}
	call, _ := c.expr.(*ast.CallExpr)
	last := sig.Params().Len() - 1
	for i := range sig.Params().Len() {
		o := origin{unknown: true, uncalled: c.uncalled}
		switch {
		case c.passed != nil:
			if routerOf(sig.Params().At(i).Type()) != nil {
				o = origin{info: c.info, expr: call, frame: c.frame}
			}
		case call == nil:
		case len(call.Args) == 1 && last > 0 && isTuple(typeIn(c.info, call.Args[0])): // `f(g())`
			o = origin{info: c.info, expr: call.Args[0], part: i + 1, frame: c.frame}
		case sig.Variadic() && i == last && !call.Ellipsis.IsValid() && len(call.Args) >= last:
			o = origin{info: c.info, list: call.Args[last:], isList: true, frame: c.frame}
		case i < len(call.Args):
			o = origin{info: c.info, expr: call.Args[i], frame: c.frame}
		}
		b[sig.Params().At(i)] = o
	}
	if sig.Recv() != nil {
		b[sig.Recv()] = lost
		if call != nil {
			info, f, at := c.info, call.Fun, c.frame
			if c.passed != nil {
				f = c.passed
			} else if c.method.expr != nil {
				info, f, at = c.method.info, c.method.expr, c.method.frame
			}
			if s, ok := ast.Unparen(f).(*ast.SelectorExpr); ok && info.Selections[s] != nil && info.Selections[s].Kind() == types.MethodVal {
				b[sig.Recv()] = origin{info: info, expr: s.X, frame: at}
			}
		}
	}
	return b
}

func isTuple(t types.Type) bool { _, ok := t.(*types.Tuple); return ok }

func never(*types.Info, *ast.CallExpr) bool  { return false }
func always(*types.Info, *ast.CallExpr) bool { return true }

// follow goes back over variables, fields, lists and the results of functions to the expression that made a value: a literal, a function, a call of code that is not
// read, or one that `stop` wants to see.
func (w *whence) follow(o origin, stop func(*types.Info, *ast.CallExpr) bool) (r origin) {
	if !w.enter() {
		return lost
	}
	defer w.leave()
	copied, mixed := o.copy, o.mixed
	defer func() { r.copy, r.mixed = copied, mixed }()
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
		case *ast.IndexExpr:
			if o.part > 1 {
				return lost
			}
			o = w.at(o.info, x, o.frame)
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
			if s, ok := x.(*ast.SelectorExpr); ok && v.IsField() {
				o = w.selected(o.info, s, o.frame)
			} else {
				o = w.value(v, x.Pos(), o.frame)
			}
			mixed = mixed || o.mixed || w.mixed[v.Origin()]
			if _, ok := v.Type().Underlying().(*types.Struct); ok && copied == nil && o.expr != nil {
				if _, own := ast.Unparen(o.expr).(*ast.CompositeLit); !own || w.params[v.Origin()] != nil || w.loops[v.Origin()] != nil {
					copied = v
				}
			}
		case *ast.CallExpr:
			if tv := o.info.Types[x.Fun]; tv.IsType() && len(x.Args) == 1 {
				o.expr = x.Args[0]
				continue
			} else if tv.IsBuiltin() || stop(o.info, x) {
				return o
			}
			r, read := w.result(o)
			if !read {
				return o
			}
			o = r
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
	adds, set := false, 0
	for _, p := range w.puts[v] {
		if p.adds {
			adds = true
			continue
		}
		if puts = append(puts, p); p.zero == nil {
			set++
		}
	}
	if home == nil { // a variable of a package
		if !w.v.read[v.Pkg()] {
			return origin{unknown: true, at: v}
		}
		if set == 1 && !adds {
			for _, p := range puts {
				if p.zero == nil && (p.of == nil || !exact) {
					return p.origin
				}
			}
			return lost
		}
		if set == 0 && !adds {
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
	if adds {
		return origin{at: v, filled: true, pos: at, frame: f}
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
	if o, ok := f.get(v); ok {
		return o
	}
	if of := w.params[v]; of != nil {
		if o, ok := w.bound[v]; ok {
			return o
		}
		if f.base() != nil {
			return lost
		}
		w.ask(need{of: of})
		return lost
	}
	if l := w.loops[v]; l != nil {
		if o, ok := w.rows[turn{l, f.base().name()}][v]; ok {
			return o
		}
		w.ask(need{loop: l, frame: f})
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
		case grows:
			if c, ok := ast.Unparen(p.expr).(*ast.CallExpr); ok && appendsTo(p.info, c, v) {
				return origin{grown: p, at: v, pos: at, frame: f}, true
			}
			return lost, true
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

// appendsTo says that a call is `append(v, …)`.
func appendsTo(info *types.Info, c *ast.CallExpr, v *types.Var) bool {
	id, ok := ast.Unparen(c.Fun).(*ast.Ident)
	return ok && id.Name == "append" && info.Types[c.Fun].IsBuiltin() && len(c.Args) > 0 && object(info, c.Args[0]) == types.Object(v)
}

type ran int

const (
	yes ran = iota
	no
	grows // it is in a loop that is over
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
			r, ok := s.of.(*ast.RangeStmt)
			if !ok {
				return maybe
			}
			l := w.loopOf(r)
			if l == nil {
				return maybe
			}
			k := turn{l, f.base().name()}
			if _, ok := w.rows[k]; !ok && !f.has(l) {
				w.ask(need{loop: l, frame: f})
				return maybe
			}
			if w.empty[k] {
				return no
			}
			if exact {
				return grows
			}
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
	case o.isList:
		return len(o.list) == 0, true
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
		if c, ok := ast.Unparen(o.expr).(*ast.CallExpr); ok && o.info.Types[c.Fun].IsBuiltin() && len(c.Args) == 1 && types.ExprString(c.Fun) == "len" {
			arg := origin{info: o.info, expr: c.Args[0], frame: o.frame}
			if isText(typeIn(o.info, c.Args[0])) {
				if s := w.text(arg); !strings.Contains(s, unknown) {
					return constant.MakeInt64(int64(len(s)))
				}
			} else if all, ok := w.elements(arg); ok {
				return constant.MakeInt64(int64(len(all)))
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
	return o.number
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
