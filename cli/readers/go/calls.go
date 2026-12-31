package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

// call prints a call as it is written. A function that is named and not called has no arguments.
func (r *reader) call(info *types.Info, from string, f *types.Func, at token.Pos, args []ast.Expr) {
	if r.inTests[info] { // it is not for the extensions, which speak of the program
		return
	}
	where := r.at(at)
	i := strings.LastIndexByte(where, ':')
	l := line{Unit: r.unit, Call: true, From: from, To: r.name(f), Path: where[:i], Line: r.fset.PositionFor(at, false).Line, Args: []arg{}}
	for _, a := range args {
		l.Args = append(l.Args, r.arg(info, from, a))
	}
	r.lines = append(r.lines, l)
}

func (r *reader) arg(info *types.Info, from string, e ast.Expr) arg {
	if t, ok := text(info, e); ok {
		return arg{Text: &t}
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.FuncLit:
		return arg{Name: from} // what its body names belongs to the function around it
	case *ast.CallExpr:
		if info.Types[x.Fun].IsType() && len(x.Args) == 1 { // a conversion
			return r.arg(info, from, x.Args[0])
		}
	case *ast.UnaryExpr:
		return r.arg(info, from, x.X)
	}
	if f := function(info, e); f != nil {
		return arg{Name: r.name(f)}
	}
	if v, ok := object(info, e).(*types.Var); ok && !v.IsField() && v.Pkg() != nil && v.Parent() == v.Pkg().Scope() {
		return arg{Name: r.name(v)}
	}
	return arg{}
}

// lostCall says that a call of a wanted function can be missing. Only an extension knows what it makes of a call, so the
// line has no ends.
func (r *reader) lostCall(wanted, why string) {
	r.emit(line{Call: true, To: wanted, Hole: why})
}

// lostCalls says which wanted calls can be missing in a broken package: its text has the name of the function, and it can
// use a package that has one, or that is not read whole itself.
func (r *reader) lostCalls(b *broken, words set, reach []*packages.Package, known bool, wantedIn func(*packages.Package) set) {
	for _, w := range r.wants {
		if b.tests {
			break
		}
		if hasAny(words, last(w)) && (!known || slices.ContainsFunc(reach, func(q *packages.Package) bool {
			return r.broken[q] != nil && r.broken[q].types || wantedIn(q)[w]
		})) {
			r.lostCall(w, b.why)
		}
	}
}

// storedWanted says whether a function that an extension asked for is kept as a value somewhere.
func (r *reader) storedWanted(w string) bool {
	for n := range r.stored {
		if isNamed(n, w) {
			return true
		}
	}
	return false
}
