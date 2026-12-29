package main

import (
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
	out        map[link]bool
	lines      []line
	wants      []string
	// uses of interface methods and the bodies of functions, for the later steps
	dynamic map[*types.Func]bool
	bodies  map[*types.Func]body
	broken  map[*packages.Package]*broken
	modules map[string]string // the folder of each module in this repository
	// each service that is read, and those that a function registers for its caller, by the name of the function
	descs  map[types.Object]*service
	passes map[string]map[*service]bool
	all    []*packages.Package // with those that are not read
	lits   map[*ast.FuncLit]literal
	led    map[*types.Func]bool  // methods of interfaces that some type here has
	kept   map[*ast.FuncLit]bool // those whose uses are printed
	count  map[string]int
	sent   map[ast.Node][]line // what a function without a name sends with Connect, or a method that is kept
	stored map[string]bool     // functions that are named and not called, in any module
}

// literal is a function without a name.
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

func (r *reader) module(dir string) error {
	cfg := &packages.Config{Dir: filepath.Join(r.root, dir), Fset: r.fset, Mode: packages.LoadAllSyntax | packages.NeedModule, ParseFile: r.parse}
	pkgs, err := packages.Load(cfg, "./...")
	if err != nil {
		return err
	}
	packages.Visit(pkgs, nil, func(p *packages.Package) {
		if missing(p) {
			return
		}
		if m := p.Module; m != nil {
			if rel, err := filepath.Rel(r.root, m.Dir); err == nil && !strings.HasPrefix(rel, "..") {
				r.modules[m.Path] = filepath.ToSlash(rel)
			}
		}
		r.all = append(r.all, p)
		inside := false
		if len(p.GoFiles) > 0 {
			if rel, err := filepath.Rel(r.root, filepath.Dir(p.GoFiles[0])); err == nil && !strings.HasPrefix(rel, "..") {
				if inside = true; rel == "." {
					rel = path.Base(p.PkgPath)
				}
				r.dirs[p.Types] = filepath.ToSlash(rel)
			}
		}
		if inside || generated(p) || usesConnect(p) {
			r.pkgs = append(r.pkgs, p)
		}
	})
	r.findBroken(pkgs)
	r.each(func(p *packages.Package, node ast.Node, o types.Object) {
		if d, ok := node.(*ast.FuncDecl); ok {
			r.bodies[o.(*types.Func)] = body{p, d}
		}
	})
	r.each(r.code)
	r.descs = r.services()
	r.registrations(r.descs)
	r.functions()
	r.brokenHoles()
	return nil
}
