package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"path"
	"path/filepath"
	"strings"
	"sync"

	"golang.org/x/tools/go/packages"
)

type reader struct {
	root, unit string
	deps       []string  // the folders of dependencies
	folders    *sync.Map // whether the package in a folder names gRPC
	fset       *token.FileSet
	dirs       map[*types.Package]string
	pkgs       []*packages.Package // those that are read
	out        map[link]int        // where each one is in `lines`
	lines      []line
	wants      []string
	// uses of interface methods and the bodies of functions, for the later steps
	dynamic map[*types.Func]bool
	bodies  map[*types.Func]body
	broken  map[*packages.Package]*broken
	modules map[string][]string // the folders in this repository of each module, by its path
	// each service that is read, and those that a function registers for its caller, by the name of the function
	descs  map[types.Object]*service
	passes map[string]map[*service]bool
	all    []*packages.Package // with those that are not read
	lits   map[ast.Node]literal
	led    map[*types.Func]bool // methods of interfaces that some type here has
	kept   map[ast.Node]bool    // those whose uses are printed
	count  map[string]int
	sent   map[ast.Node][]line    // what a function without a name sends with Connect, or a method that is kept
	stored map[string]bool        // functions that are named and not called, in any module
	types  map[string][]candidate // see having
	// names that something general leads to, by what that is, in any module
	general  map[string]set
	tests    set // see testOnly
	programs *programs
	work     *workspace // the same one for each module
	asks     map[*types.Package][]ask
	// what sends with gRPC, and what is registered: see aroundCalls
	sendings     []sending
	registerings []registering
	instances    map[string]*types.Func // see instanceName
	routes       bool                   // some code registers a route of HTTP
	gateway      bool                   // some route leads to an operation of gRPC
	// see tests.go
	withTests bool
	testless  string               // why the tests are left out
	unnamed   set                  // the names of functions without a name
	inTests   map[*types.Info]bool // what is known of the code of a version that only a test has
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

// module reads one module. It stops before that if a package is not found and gives says that Go could find it.
func (r *reader) module(dir string, with packages.Config, gives func(name string) bool) error {
	with.Dir, with.Fset, with.Mode, with.ParseFile = filepath.Join(r.root, dir), r.fset, packages.LoadAllSyntax|packages.NeedModule, r.parse
	pkgs, ok := r.fromWorkspace(dir, with)
	var err error
	if !ok {
		pkgs, err = r.load(with)
	}
	if err != nil {
		return err
	}
	packages.Visit(pkgs, nil, func(p *packages.Package) {
		if missing(p) && err == nil && gives(p.PkgPath) {
			err = fmt.Errorf("%s is not found", p.PkgPath)
			if len(p.Errors) > 0 {
				err = fmt.Errorf("%w: %s", err, p.Errors[0].Msg)
			}
		}
	})
	if err != nil {
		return err
	}
	packages.Visit(pkgs, nil, func(p *packages.Package) {
		if missing(p) {
			return
		}
		r.all = append(r.all, p)
		inside := false
		if len(p.GoFiles) > 0 {
			if rel, err := filepath.Rel(r.root, filepath.Dir(p.GoFiles[0])); err == nil && !strings.HasPrefix(rel, "..") && !r.elsewhere(p.GoFiles[0]) {
				if inside = true; rel == "." {
					rel = path.Base(p.PkgPath)
				} else if outsideTest(p) {
					rel += "_test"
				}
				r.dirs[p.Types] = filepath.ToSlash(rel)
			}
		}
		if inside || generated(p) || usesConnect(p) {
			r.pkgs = append(r.pkgs, p)
		}
	})
	r.programs.note(r, pkgs)
	r.readAsks()
	r.findBroken(pkgs)
	r.forget()
	r.ownTrees()
	r.each(func(p *packages.Package, node ast.Node, o types.Object) {
		if d, ok := node.(*ast.FuncDecl); ok {
			r.bodies[o.(*types.Func)] = body{p, d}
		}
	})
	r.places()
	r.each(r.code)
	r.each(r.loops)
	r.descs = r.services()
	r.registrations(r.descs)
	r.functions()
	r.beforeMain()
	r.brokenHoles()
	r.unsure()
	return nil
}
