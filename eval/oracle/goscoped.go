package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// scopedFile is one Go file with what go/types says about its names. No other file of the package and
// no import is read, so a name that they declare has no object.
type scopedFile struct {
	file *ast.File
	pkg  *types.Package
	info types.Info
	// around holds the parent of each node.
	around map[ast.Node]ast.Node
	// uses holds, for each object of this file, its uses in the order of the file.
	uses map[types.Object][]*ast.Ident
	// jumps holds the code that a goto back to a label runs again.
	jumps []ast.Node
}

// noImports gives each import an empty package. Its name is no identifier, because the file does not say
// the real one: a use of it finds nothing, unless the file declares the name.
type noImports struct{}

func (noImports) Import(path string) (*types.Package, error) {
	pkg := types.NewPackage(path, "import of "+path)
	pkg.MarkComplete()
	return pkg, nil
}

func scopeGo(path string) (*scopedFile, error) {
	files := token.NewFileSet()
	f, err := parseGoIn(files, path)
	if err != nil {
		return nil, err
	}
	s := &scopedFile{
		file:   f,
		info:   types.Info{Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{}},
		around: map[ast.Node]ast.Node{},
		uses:   map[types.Object][]*ast.Ident{},
	}
	// Every unknown name is an error, and the names that are known have their objects all the same.
	config := types.Config{Importer: noImports{}, FakeImportC: true, Error: func(error) {}}
	s.pkg, _ = config.Check("case", files, []*ast.File{f}, &s.info)
	var stack []ast.Node
	ast.Inspect(f, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		if len(stack) > 0 {
			s.around[n] = stack[len(stack)-1]
		}
		stack = append(stack, n)
		return true
	})
	s.resolveUnchecked()
	ast.Inspect(f, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.Ident:
			if o := s.info.Uses[n]; o != nil {
				s.uses[o] = append(s.uses[o], n)
			}
		case *ast.BranchStmt:
			if n.Tok == token.GOTO && n.Label.Obj != nil && n.Label.Obj.Pos() < n.Pos() {
				s.jumps = append(s.jumps, &ast.BlockStmt{Lbrace: n.Label.Obj.Pos(), Rbrace: n.End() - 1})
			}
		}
		return true
	})
	return s, nil
}

// resolveUnchecked gives an object to the names in code that go/types skips, such as the values of a map
// literal with a key that it cannot type. go/parser finds their declarations in the scopes of the file.
func (s *scopedFile) resolveUnchecked() {
	at := map[token.Pos]types.Object{}
	for id, o := range s.info.Defs {
		if o != nil {
			at[id.Pos()] = o
		}
	}
	ast.Inspect(s.file, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok || id.Obj == nil || s.info.Uses[id] != nil || s.nameOnly(id) {
			return true
		}
		if _, ok := s.info.Defs[id]; ok {
			return true
		}
		declared := id.Obj.Pos()
		if at[declared] == nil {
			at[declared] = types.NewVar(declared, s.pkg, id.Name, nil)
			if id.Obj.Kind == ast.Typ {
				at[declared] = types.NewTypeName(declared, s.pkg, id.Name, nil)
			}
		}
		if declared == id.Pos() {
			s.info.Defs[id] = at[declared]
		} else {
			s.info.Uses[id] = at[declared]
		}
		return true
	})
}

// object gives what this file declares under the name id, or its import, and nil when the file does not
// say it.
func (s *scopedFile) object(id *ast.Ident) types.Object {
	o := s.info.Uses[id]
	// The file does not declare a predeclared name. An import may, when its package has such a name.
	if o == nil || o.Parent() == types.Universe {
		return nil
	}
	return o
}

// nameOnly says that no scope gives the meaning of id: the name after a dot, a label, the package's name,
// or a key T{id: ...} of a type T that this file does not say, which is the name of a field.
func (s *scopedFile) nameOnly(id *ast.Ident) bool {
	switch n := s.around[id].(type) {
	case *ast.SelectorExpr:
		return n.Sel == id
	case *ast.BranchStmt, *ast.LabeledStmt, *ast.File:
		return true
	case *ast.KeyValueExpr:
		return n.Key == id
	}
	return false
}

// imported says that x is the name of an imported package. The file may not say so, because the last
// part of an import's path need not be its package's name.
func (s *scopedFile) imported(x ast.Expr) (string, bool) {
	id, ok := x.(*ast.Ident)
	if !ok {
		return "", false
	}
	switch s.object(id).(type) {
	case nil, *types.PkgName:
		return id.Name, true
	}
	return "", false
}

// callee gives the function that a call names, as f or x.f, and its name. It gives nothing for another
// form, such as (f), and for a type, because T(x) is a conversion.
func (s *scopedFile) callee(call *ast.CallExpr) (string, ast.Expr) {
	switch fun := call.Fun.(type) {
	case *ast.SelectorExpr:
		return fun.Sel.Name, fun
	case *ast.Ident:
		if _, ok := s.object(fun).(*types.TypeName); !ok {
			return fun.Name, fun
		}
	}
	return "", nil
}

// called says that e is what a call calls, with nothing around it.
func (s *scopedFile) called(e ast.Expr) bool {
	call, ok := s.around[e].(*ast.CallExpr)
	if !ok || call.Fun != e {
		return false
	}
	_, fun := s.callee(call)
	return fun != nil
}

// declared gives the variable that a statement x := e of a block or a clause body declares, and nothing for
// one in the header of an if, for or switch.
func (s *scopedFile) declared(set *ast.AssignStmt) *types.Var {
	if len(set.Lhs) != 1 || len(set.Rhs) != 1 || !s.inList(set) {
		return nil
	}
	id, ok := set.Lhs[0].(*ast.Ident)
	if !ok {
		return nil
	}
	x, _ := s.info.Defs[id].(*types.Var)
	return x
}

func (s *scopedFile) inList(n ast.Stmt) bool {
	switch around := s.around[n].(type) {
	case *ast.LabeledStmt:
		return s.inList(around)
	case *ast.BlockStmt:
		return true
	case *ast.CaseClause:
		return true
	case *ast.CommClause:
		return around.Comm != n
	}
	return false
}

// change is code that may give a variable another value: an assignment, which does so at its end, or &x,
// which lets later code do so.
type change struct {
	node ast.Node
	at   token.Pos
}

func (s *scopedFile) changes(x types.Object) []change { return changesOf(s, s.uses[x]) }

// changesOf gives the changes of what stands at the places, such as the uses of a variable.
func changesOf[E ast.Expr](s *scopedFile, places []E) []change {
	var changes []change
	for _, place := range places {
		var e ast.Expr = place
		for {
			p, ok := s.around[e].(*ast.ParenExpr)
			if !ok {
				break
			}
			e = p
		}
		switch n := s.around[e].(type) {
		case *ast.UnaryExpr:
			if n.Op == token.AND {
				changes = append(changes, change{n, n.End()})
			}
		case *ast.IncDecStmt:
			changes = append(changes, change{n, n.End()})
		case *ast.AssignStmt:
			if slices.Contains(n.Lhs, e) {
				changes = append(changes, change{n, n.End()})
			}
		case *ast.RangeStmt:
			if e == n.Key || e == n.Value {
				changes = append(changes, change{n, n.Body.Pos()})
			}
		}
	}
	return changes
}

func within(n ast.Node, at token.Pos) bool { return n.Pos() <= at && at < n.End() }

// mayChange says that a change of x, a parameter of the method that holds the call, may run before the call
// does. A change does when it stands before the call. One that stands after it does too, when a loop or a
// goto runs both, or when the call is in a function literal that may run later or again.
func (s *scopedFile) mayChange(x types.Object, call *ast.CallExpr) bool {
	changes := s.changes(x)
	var again []ast.Node
	for n := s.around[call]; n != nil; n = s.around[n] {
		switch n := n.(type) {
		case *ast.ForStmt, *ast.RangeStmt:
			again = append(again, n)
		case *ast.FuncLit:
			if !s.runsInPlace(n) && len(changes) > 0 {
				return true
			}
		}
	}
	for _, j := range s.jumps {
		if within(j, call.Pos()) {
			again = append(again, j)
		}
	}
	return slices.ContainsFunc(changes, func(c change) bool {
		return c.at < call.End() || slices.ContainsFunc(again, func(n ast.Node) bool { return within(n, c.node.Pos()) })
	})
}

// runsInPlace says that a function literal is called where it stands, as in func() { ... }().
func (s *scopedFile) runsInPlace(lit *ast.FuncLit) bool {
	call, ok := s.around[lit].(*ast.CallExpr)
	if !ok || call.Fun != lit {
		return false
	}
	switch s.around[call].(type) {
	case *ast.GoStmt, *ast.DeferStmt:
		return false
	}
	return true
}

// method gives the method declaration that holds n, and nil when a function declaration or none does.
func (s *scopedFile) method(n ast.Node) *ast.FuncDecl {
	for ; n != nil; n = s.around[n] {
		if fn, ok := n.(*ast.FuncDecl); ok && fn.Recv != nil && len(fn.Recv.List) == 1 && len(fn.Recv.List[0].Names) <= 1 {
			return fn
		}
	}
	return nil
}

// receiverType gives T for a receiver T or *T, and "" for a generic one.
func receiverType(fn *ast.FuncDecl) string {
	t := fn.Recv.List[0].Type
	if star, ok := t.(*ast.StarExpr); ok {
		t = star.X
	}
	if id, ok := t.(*ast.Ident); ok {
		return id.Name
	}
	return ""
}
