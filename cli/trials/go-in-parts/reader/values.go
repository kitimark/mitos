package main

import (
	"go/ast"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/types/typeutil"
)

// use says that the functions around a place run what is in a spot.
type use struct {
	by []string
	s  *spot
	at token.Pos
}

// site is a call whose function is not named there: it is in a variable, or behind an interface.
type site struct {
	info *types.Info
	by   []string
	fun  []*spot
	call *ast.CallExpr // nil for a loop over a function, and for one that code outside of the repository gets
	sig  *types.Signature
	at   token.Pos
}

type values struct {
	sites   []*site
	clients map[ast.Expr]*spot
	impls   map[*types.Func][]*types.Func // for a method of an interface, those that it can be
	r       *reader
	info    *types.Info
	read    map[string]bool
	raw     *rawOut
	modules map[string]string
	vars    map[*types.Var]*spot
	names   map[*types.Var]string
	scanned map[*types.Package]bool
	funcs   map[*types.Func]*spot
	exprs   map[*types.Func]*spot
	lits    map[ast.Node]*spot
	results map[*ast.CallExpr][]*spot
	hubs    map[string]*hub
	holding typeutil.Map
	aligned map[[2]types.Type]bool
	edges   map[[2]*spot]int    // where each one is in `in`
	broken  []*packages.Package // those that do not compile and matter here
	lib     *library
	todo    [][2]*spot // a function that is news for a spot
	uses    []use
	around  []string // the names of the functions around the place that is read now
	outside map[*spot]bool
	others  map[*types.Named]bool // types of functions outside of the repository whose values are kept in an interface
	made    map[*ast.CompositeLit]*spot
	unknown map[ast.Expr]*spot // see unfollowed
	shapes  typeutil.Map       // see shape
	lost    *spot              // what code that does not compile can put into a place, if there is such code
	full    map[string]bool    // type parameters that are a function somewhere
	params  map[*spot]*spot    // the named function or the method that a parameter belongs to
	written map[*spot]bool     // places of what a call hands over
	given   []*call            // each call that hands something over
	about   map[*spot][]string // the names of the functions around a function without a name, and its own
	told    map[*spot]bool     // arguments of a call that an extension reads
}

// typeOf gives the type of an expression, or the type that says that it is not known.
func (v *values) typeOf(e ast.Expr) types.Type {
	if t := v.info.TypeOf(e); t != nil {
		return t
	}
	return types.Typ[types.Invalid]
}

// outer says that the body of a function is not read.
func (v *values) outer(f *types.Func) bool { return f.Pkg() == nil || !v.read[f.Pkg().Path()] }

// who names the code that a package is part of: a package of Go itself, or a module.
func (v *values) who(p *types.Package) string {
	if p == nil {
		return "builtin"
	}
	if m := v.modules[p.Path()]; m != "" {
		return m
	}
	return p.Path()
}
