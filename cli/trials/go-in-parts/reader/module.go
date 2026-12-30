package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"sync"

	"golang.org/x/tools/go/packages"
)

type reader struct {
	root, unit string
	deps       []string  // the folders of dependencies
	folders    *sync.Map // whether the package in a folder names gRPC
	fset       *token.FileSet
	dirs       pkgDirs
	raw        *rawOut
	pkgs       []*packages.Package // those that are read
	out        map[link]int        // where each one is in `lines`
	lines      []line
	wants      []string
	// uses of interface methods and the bodies of functions, for the later steps
	dynamic map[*types.Func]bool
	bodies  map[*types.Func]body
	modules map[string][]string // the folders in this repository of each module, by its path
	// each service that is read, and those that a function registers for its caller, by the name of the function
	all    []*packages.Package // with those that are not read
	lits   map[ast.Node]literal
	led    map[*types.Func]bool // methods of interfaces that some type here has
	kept   map[ast.Node]bool    // those whose uses are printed
	count  map[string]int
	sent   map[ast.Node][]line // what a function without a name sends with Connect, or a method that is kept
	stored map[string]bool     // functions that are named and not called, in any module
	// names that something general leads to, by what that is, in any module
	general map[string]set
	tests   set // see testOnly
}

// literal is a function without a name, or the body of a loop over a function.
type literal struct {
	pkg   *packages.Package
	owner types.Object
	name  string
}

type body struct {
	pkg  *packages.Package
	decl *ast.FuncDecl
}

// each visits every declaration with the function or variable that it belongs to.
func (r *reader) each(visit func(*packages.Package, ast.Node, types.Object)) {
	for _, p := range r.pkgs {
		for _, f := range p.Syntax {
			for _, d := range f.Decls {
				switch d := d.(type) {
				case *ast.FuncDecl:
					if o := p.TypesInfo.Defs[d.Name]; o != nil {
						visit(p, d, o)
					}
				case *ast.GenDecl:
					for _, s := range d.Specs {
						if s, ok := s.(*ast.ValueSpec); ok && d.Tok == token.VAR {
							for i, n := range s.Names {
								o := p.TypesInfo.Defs[n]
								if o == nil && len(s.Values) > 0 { // `var _ = f()`
									o = types.NewVar(n.Pos(), p.Types, "_", nil)
								}
								if len(s.Values) == len(s.Names) {
									visit(p, s.Values[i], o)
								} else if len(s.Values) == 1 {
									visit(p, s.Values[0], o)
								}
							}
						}
					}
				}
			}
		}
	}
}
