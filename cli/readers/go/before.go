package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/packages"
)

// beforeMain links each program to what Go runs before its `main`: the start of every package that the program imports, maybe through
// others, and of no other package. The start of a package is `app.init`. It is each function with this name, and it makes each variable
// of the package that is made with a call.
//
// The first link is `takes`, since nobody calls `main`. So only a question that starts there needs it.
func (r *reader) beforeMain() {
	starts := map[*packages.Package]line{}
	for _, p := range r.pkgs {
		dir, inside := r.dirs[p.Types]
		if !inside {
			continue
		}
		name := dir + ".init"
		start := func(at token.Pos) {
			if old := starts[p]; old.At == "" || comparePlaces(r.at(at), old.At) < 0 {
				starts[p] = line{Rel: "takes", To: name, At: r.at(at)}
			}
		}
		for _, f := range p.Syntax {
			for _, d := range f.Decls {
				switch d := d.(type) {
				case *ast.FuncDecl:
					if d.Name.Name == "init" && d.Recv == nil {
						start(d.Pos())
					}
				case *ast.GenDecl:
					for _, s := range d.Specs {
						if s, ok := s.(*ast.ValueSpec); ok && d.Tok == token.VAR && slices.ContainsFunc(s.Values, func(e ast.Expr) bool { return r.runsCode(p.TypesInfo, e) }) {
							start(s.Pos())
							r.emit(line{Rel: "uses", Name: name})
							for _, n := range s.Names {
								r.emit(line{Rel: "uses", From: name, To: dir + "." + n.Name, At: r.at(n.Pos())})
							}
						}
					}
				}
			}
		}
	}
	for _, p := range r.pkgs {
		main, _ := p.Types.Scope().Lookup("main").(*types.Func)
		if _, inside := r.dirs[p.Types]; !inside || p.Name != "main" || main == nil {
			continue
		}
		packages.Visit([]*packages.Package{p}, nil, func(q *packages.Package) {
			if l, ok := starts[q]; ok {
				l.From = r.name(main)
				r.emit(l)
			}
		})
	}
}

// runsCode says that a value is made with a call, and that it names something of this repository. `errors.New("…")` leads nowhere.
func (r *reader) runsCode(info *types.Info, e ast.Expr) bool {
	calls, ours := false, false
	ast.Inspect(e, func(x ast.Node) bool {
		switch x := x.(type) {
		case *ast.CallExpr:
			calls = calls || !info.Types[x.Fun].IsType()
		case *ast.Ident:
			if o := info.Uses[x]; o != nil && o.Pkg() != nil {
				_, inside := r.dirs[o.Pkg()]
				ours = ours || inside
			}
		}
		return true
	})
	return calls && ours
}
