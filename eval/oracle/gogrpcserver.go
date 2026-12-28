package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

func goGrpcServer(file string) ([]Observation, error) {
	s, err := scopeGo(file)
	if err != nil {
		return nil, err
	}
	var observations []Observation
	ast.Inspect(s.file, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.CallExpr:
			if name, fun := s.callee(n); between(name, "Register", "Server") {
				observations = append(observations, s.registration(fun, name), s.handler(n, name))
			}
		case *ast.SelectorExpr:
			name := n.Sel.Name
			if (between(name, "Register", "Server") && !s.called(n) || name == "RegisterService" && s.registersService(n)) && !s.isType(n) {
				observations = append(observations, registrationGap(name))
			}
		case *ast.Ident:
			if between(n.Name, "Register", "Server") && s.isUse(n) && !s.called(n) {
				observations = append(observations, registrationGap(n.Name))
			}
		case *ast.FuncDecl:
			observations = append(observations, s.goMethod(n)...)
		}
		return true
	})
	return observations, nil
}

func registrationGap(register string) Observation {
	return Observation{"grpc.registration-gap", []Field{{"register", register}}}
}

// isUse says that id uses what it names, and neither declares it nor names a field, a label or a type.
func (s *scopedFile) isUse(id *ast.Ident) bool {
	if _, declares := s.info.Defs[id]; declares {
		return false
	}
	if _, key := s.around[id].(*ast.KeyValueExpr); key {
		// A key of a type that go/types knows, such as a map.
		if x, ok := s.info.Uses[id].(*types.Var); s.info.Uses[id] != nil && !(ok && x.IsField()) {
			return true
		}
	}
	return !s.nameOnly(id) && !s.isType(id)
}

// isType says that e, a name x or q.x, stands for a type. Where the file does not declare it, the place
// says so: a type is written there, or an operand that a function cannot be, such as the T of *T.
func (s *scopedFile) isType(e ast.Expr) bool {
	switch x := e.(type) {
	case *ast.Ident:
		switch s.object(x).(type) {
		case nil, *types.TypeName:
		default:
			return false
		}
	case *ast.SelectorExpr:
		if _, ok := s.imported(x.X); !ok {
			return false
		}
	}
	return s.inTypePlace(e)
}

func (s *scopedFile) inTypePlace(e ast.Expr) bool {
	switch n := s.around[e].(type) {
	case *ast.Field, *ast.TypeSpec, *ast.ArrayType, *ast.MapType, *ast.ChanType, *ast.Ellipsis,
		*ast.StarExpr, *ast.IndexListExpr:
		return true
	case *ast.ValueSpec:
		return n.Type == e
	case *ast.CompositeLit:
		return n.Type == e
	case *ast.TypeAssertExpr:
		return n.Type == e
	case *ast.SelectorExpr:
		return n.X == e
	case *ast.IndexExpr:
		return n.Index == e || s.inTypePlace(n)
	case *ast.ParenExpr:
		return s.inTypePlace(n)
	case *ast.UnaryExpr:
		return n.Op == token.TILDE || s.inTypePlace(n)
	case *ast.BinaryExpr:
		return s.inTypePlace(n)
	case *ast.CaseClause:
		_, ok := s.around[s.around[n]].(*ast.TypeSwitchStmt)
		return ok && slices.Contains(n.List, e)
	case *ast.CallExpr:
		// new(T), make(T) and the conversion T(x) of a type of this file.
		fun, _ := n.Fun.(*ast.Ident)
		if fun == e {
			_, ok := s.object(fun).(*types.TypeName)
			return ok
		}
		builtin, ok := s.info.Uses[fun].(*types.Builtin)
		return ok && (builtin.Name() == "new" || builtin.Name() == "make")
	}
	return false
}

func (s *scopedFile) registration(fun ast.Expr, name string) Observation {
	var fields []Field
	switch fun := fun.(type) {
	case *ast.SelectorExpr:
		pkg, ok := s.imported(fun.X)
		if !ok {
			return registrationGap(name)
		}
		fields = append(fields, Field{"package", pkg})
	case *ast.Ident:
		// A call through a variable, such as a parameter, says no more than one through a field.
		switch s.object(fun).(type) {
		case *types.Var, *types.Const:
			return registrationGap(name)
		}
	}
	return Observation{"grpc.registration", append(fields, Field{"register", name})}
}

// registersService says that x.RegisterService is a value, or a call with an argument that does not only
// pass on the descriptor of the RegisterService method that holds it.
func (s *scopedFile) registersService(fun *ast.SelectorExpr) bool {
	if !s.called(fun) {
		return true
	}
	call := s.around[fun].(*ast.CallExpr)
	if len(call.Args) == 0 {
		return false
	}
	method := s.method(call)
	if method == nil || method.Name.Name != "RegisterService" {
		return true
	}
	params := method.Type.Params.List
	id, ok := call.Args[0].(*ast.Ident)
	if !ok || len(params) == 0 || len(params[0].Names) == 0 {
		return true
	}
	first := s.info.Defs[params[0].Names[0]]
	return first == nil || s.object(id) != first || s.mayChange(first, call)
}

// handler reads the type of the second argument of a call of a Register...Server.
func (s *scopedFile) handler(call *ast.CallExpr, register string) Observation {
	if len(call.Args) == 2 && !call.Ellipsis.IsValid() {
		if t := s.handlerType(call); t != nil {
			return Observation{"grpc.handler", append([]Field{{"register", register}}, t...)}
		}
	}
	return Observation{"grpc.handler-gap", []Field{{"register", register}}}
}

// handlerType reads the static type of the second argument. A variable keeps its type whatever is assigned
// to it, so only the declaration that the name means counts.
func (s *scopedFile) handlerType(call *ast.CallExpr) []Field {
	id, ok := call.Args[1].(*ast.Ident)
	if !ok {
		return s.literalType(call.Args[1])
	}
	x, ok := s.object(id).(*types.Var)
	if !ok {
		return nil
	}
	if method := s.method(call); method != nil {
		names := method.Recv.List[0].Names
		if t := receiverType(method); len(names) == 1 && s.info.Defs[names[0]] == types.Object(x) && t != "" {
			return []Field{{"type", t}}
		}
	}
	if set := s.statementOf(x); set != nil && s.declared(set) == x {
		return s.literalType(set.Rhs[0])
	}
	return nil
}

// statementOf gives the statement := that declares x.
func (s *scopedFile) statementOf(x *types.Var) *ast.AssignStmt {
	for id, o := range s.info.Defs {
		if o == types.Object(x) {
			set, _ := s.around[id].(*ast.AssignStmt)
			return set
		}
	}
	return nil
}

// literalType gives the type of T{...}, &T{...}, p.T{...} and &p.T{...}, for a type T of this package and
// an imported package p.
func (s *scopedFile) literalType(e ast.Expr) []Field {
	if ref, ok := e.(*ast.UnaryExpr); ok && ref.Op == token.AND {
		e = ref.X
	}
	lit, ok := e.(*ast.CompositeLit)
	if !ok {
		return nil
	}
	switch t := lit.Type.(type) {
	case *ast.Ident:
		// A type that this file does not declare is one of another file of the package.
		if o := s.object(t); o == nil || o.Parent() == s.pkg.Scope() {
			return []Field{{"type", t.Name}}
		}
	case *ast.SelectorExpr:
		if pkg, ok := s.imported(t.X); ok {
			return []Field{{"package", pkg}, {"type", t.Sel.Name}}
		}
	}
	return nil
}

// goMethod reads a method that an RPC can call by its name and its last result.
func (s *scopedFile) goMethod(fn *ast.FuncDecl) []Observation {
	if s.method(fn) != fn {
		return nil
	}
	name, results := fn.Name.Name, fn.Type.Results
	if name[0] < 'A' || 'Z' < name[0] || results == nil || len(results.List) == 0 {
		return nil
	}
	last, ok := results.List[len(results.List)-1].Type.(*ast.Ident)
	t := receiverType(fn)
	if !ok || last.Name != "error" || t == "" {
		return nil
	}
	return []Observation{{"go.method", []Field{{"package", s.file.Name.Name}, {"type", t}, {"method", name}}}}
}
