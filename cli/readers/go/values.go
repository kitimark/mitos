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
	sites      []*site
	clients    map[ast.Expr]*spot
	impls      map[*types.Func][]*types.Func // for a method of an interface, those that it can be
	r          *reader
	info       *types.Info
	read       map[*types.Package]bool
	modules    map[*types.Package]string
	vars       map[*types.Var]*spot
	names      map[*types.Var]string
	scanned    map[*types.Package]bool
	funcs      map[*types.Func]*spot
	exprs      map[*types.Func]*spot
	lits       map[ast.Node]*spot
	results    map[*ast.CallExpr][]*spot
	hubs       map[string]*hub
	holding    typeutil.Map
	aligned    map[[2]types.Type]bool
	edges      map[[2]*spot]int    // where each one is in `in`
	broken     []*packages.Package // those that do not compile and matter here
	lib        *library
	todo       [][2]*spot // a function that is news for a spot
	uses       []use
	around     []string // the names of the functions around the place that is read now
	outside    map[*spot]bool
	others     map[*types.Named]bool // types of functions outside of the repository whose values are kept in an interface
	made       map[*ast.CompositeLit]*spot
	unknown    map[ast.Expr]*spot        // see unfollowed
	shapes     typeutil.Map              // see shape
	lost       *spot                     // what code that does not compile can put into a place, if there is such code
	full       map[*types.TypeParam]bool // type parameters that are a function somewhere
	params     map[*spot]*spot           // the named function or the method that a parameter belongs to
	written    map[*spot]bool            // places of what a call hands over
	given      []*call                   // each call that hands something over
	about      map[*spot][]string        // the names of the functions around a function without a name, and its own
	told       map[*spot]bool            // arguments of a call that an extension reads
	remote     remote
	reach      map[*types.Package][]*packages.Package // see canUse
	twins      map[*types.Var]bool                    // see hasTwin
	pools      map[*types.Var]*spot                   // see pools.go
	poolLits   map[*ast.CompositeLit]*types.Var
	poolCopied bool
	options    []option
	pkg        *packages.Package     // the one that is read now
	rest       map[*spot]string      // a parameter with the rest of a call, and its function
	within     map[*types.Var]string // see together
	routed     []*ast.FuncLit        // what serves a route and has no name
}

// typeOf gives the type of an expression, or the type that says that it is not known.
func (v *values) typeOf(e ast.Expr) types.Type {
	if t := v.info.TypeOf(e); t != nil {
		return t
	}
	return types.Typ[types.Invalid]
}

// outer says that the body of a function is not read.
func (v *values) outer(f *types.Func) bool { return f.Pkg() == nil || !v.read[f.Pkg()] }

// who names the code that a package is part of: a package of Go itself, or a module.
func (v *values) who(p *types.Package) string {
	if p == nil {
		return "builtin"
	}
	if m := v.modules[p]; m != "" {
		return m
	}
	return p.Path()
}

// functions reads what the code does with functions as values, and implements links the methods of interfaces too, because
// functions go through both.
func (r *reader) functions() {
	v := &values{r: r, read: map[*types.Package]bool{}, modules: map[*types.Package]string{}, vars: map[*types.Var]*spot{},
		names: map[*types.Var]string{}, scanned: map[*types.Package]bool{}, funcs: map[*types.Func]*spot{}, exprs: map[*types.Func]*spot{},
		lits: map[ast.Node]*spot{}, results: map[*ast.CallExpr][]*spot{}, hubs: map[string]*hub{},
		aligned: map[[2]types.Type]bool{}, edges: map[[2]*spot]int{}, outside: map[*spot]bool{}, others: map[*types.Named]bool{},
		made: map[*ast.CompositeLit]*spot{}, full: map[*types.TypeParam]bool{}}
	v.reach = map[*types.Package][]*packages.Package{}
	v.pools, v.poolLits = map[*types.Var]*spot{}, map[*ast.CompositeLit]*types.Var{}
	v.rest, v.within = map[*spot]string{}, map[*types.Var]string{}
	v.params, v.written, v.unknown = map[*spot]*spot{}, map[*spot]bool{}, map[ast.Expr]*spot{}
	v.about, v.told = map[*spot][]string{}, map[*spot]bool{}
	v.clients, v.impls = map[ast.Expr]*spot{}, map[*types.Func][]*types.Func{}
	v.broken, _ = r.brokenHere()
	if len(v.broken) > 0 {
		v.lost = single(&spot{unknown: "code that does not compile"})
	}
	v.instances()
	for _, p := range r.pkgs {
		v.read[p.Types] = true
	}
	for _, p := range r.all {
		if p.Module != nil {
			v.modules[p.Types] = p.Module.Path
		}
	}
	v.lib = newLibrary(v)
	v.findPools(r.pkgs)
	r.each(func(p *packages.Package, node ast.Node, owner types.Object) {
		var sig *types.Signature
		if f, ok := owner.(*types.Func); ok {
			sig = f.Signature()
			for i := range sig.Params().Len() {
				if s := v.param(v.function(f, false), i); handlerOf(sig.Params().At(i).Type()) {
					v.rest[s] = r.name(f)
				}
			}
		}
		v.pkg = p
		v.declaration(p.TypesInfo, node, r.name(owner), sig)
	})
	for _, p := range r.pkgs {
		for _, f := range p.Syntax {
			for _, d := range f.Decls {
				if d, ok := d.(*ast.GenDecl); ok && d.Tok == token.VAR {
					for _, s := range d.Specs {
						s := s.(*ast.ValueSpec)
						v.info = p.TypesInfo
						var lhs []ast.Expr
						for i, n := range s.Names {
							lhs = append(lhs, n)
							v.around = []string{r.name(types.NewVar(n.Pos(), p.Types, n.Name, nil))}
							if len(s.Values) == len(s.Names) {
								v.assignment(lhs[i:], s.Values[i:i+1])
							}
						}
						if len(s.Values) != len(s.Names) {
							v.assignment(lhs, s.Values)
						}
					}
				}
			}
		}
	}
	if v.lost != nil {
		// A value of a function type can become an interface in the code that does not compile.
		for _, p := range r.all {
			for _, n := range p.Types.Scope().Names() {
				if t, ok := p.Types.Scope().Lookup(n).(*types.TypeName); ok && !t.IsAlias() && v.holds(t.Type()) {
					if n := named(t.Type()); n != nil && n.NumMethods() > 0 {
						v.hub("any", n, false)
					}
				}
			}
		}
	}
	v.lib.settle()
	v.setByReflection()
	v.linked()
	v.leftOut()
	r.implementations(v)
	v.strangers()
	if v.lost != nil {
		v.loseAll()
	}
	v.solve()
	v.serveRoutes()
	v.links()
	v.together()
	v.typeUses()
}
