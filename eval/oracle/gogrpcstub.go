package main

import (
	"go/ast"
	"go/token"
	"strconv"
	"strings"
)

// stubFile is what the declarations of a file say about gRPC stubs.
type stubFile struct {
	file *ast.File
	// constructors holds, for a type T, each New...Client function that returns &T{...}.
	constructors map[string][]string
	// assigned holds each package-level name that a statement of the file sets.
	assigned map[*ast.Object]bool
}

func goGrpcStub(file string) ([]Observation, error) {
	f, err := parseGo(file)
	if err != nil {
		return nil, err
	}
	stub := stubFile{f, map[string][]string{}, map[*ast.Object]bool{}}
	var funcs []*ast.FuncDecl
	for _, decl := range f.Decls {
		if fn, ok := decl.(*ast.FuncDecl); ok && fn.Body != nil {
			funcs = append(funcs, fn)
		}
	}
	for _, fn := range funcs {
		stub.readConstructor(fn)
		stub.readAssignments(fn)
	}
	var observations []Observation
	for _, fn := range funcs {
		if fn.Recv != nil {
			observations = append(observations, stub.method(fn)...)
		} else if between(fn.Name.Name, "Register", "Server") {
			observations = append(observations, stub.service(fn)...)
		}
	}
	return observations, nil
}

// between says that name is prefix, at least one more character, and suffix.
func between(name, prefix, suffix string) bool {
	return len(name) > len(prefix)+len(suffix) && strings.HasPrefix(name, prefix) && strings.HasSuffix(name, suffix)
}

// inBody visits the code that a call of fn runs itself. A function literal is another function, which
// may run later, more than once or never.
func inBody(fn *ast.FuncDecl, visit func(ast.Node)) {
	ast.Inspect(fn.Body, func(n ast.Node) bool {
		if _, ok := n.(*ast.FuncLit); ok {
			return false
		}
		if n != nil {
			visit(n)
		}
		return true
	})
}

func (s stubFile) readConstructor(fn *ast.FuncDecl) {
	if fn.Recv != nil || !between(fn.Name.Name, "New", "Client") {
		return
	}
	inBody(fn, func(n ast.Node) {
		ret, ok := n.(*ast.ReturnStmt)
		if !ok || len(ret.Results) == 0 {
			return
		}
		if t := s.addressOfLiteral(ret.Results[0]); t != "" {
			s.constructors[t] = append(s.constructors[t], fn.Name.Name)
		}
	})
}

// addressOfLiteral gives T for &T{...}, and nothing for another expression.
func (s stubFile) addressOfLiteral(e ast.Expr) string {
	if ref, ok := ast.Unparen(e).(*ast.UnaryExpr); ok && ref.Op == token.AND {
		if lit, ok := ast.Unparen(ref.X).(*ast.CompositeLit); ok {
			if t, ok := lit.Type.(*ast.Ident); ok {
				return t.Name
			}
		}
	}
	return ""
}

func (s stubFile) readAssignments(fn *ast.FuncDecl) {
	ast.Inspect(fn.Body, func(n ast.Node) bool {
		if set, ok := n.(*ast.AssignStmt); ok && set.Tok != token.DEFINE {
			for _, left := range set.Lhs {
				if id, ok := ast.Unparen(left).(*ast.Ident); ok && id.Obj != nil {
					s.assigned[id.Obj] = true
				}
			}
		}
		return true
	})
}

func (s stubFile) method(fn *ast.FuncDecl) []Observation {
	recv := fn.Recv.List[0]
	star, ok := recv.Type.(*ast.StarExpr)
	if !ok || len(recv.Names) != 1 {
		return nil
	}
	client, ok := star.X.(*ast.Ident)
	if !ok || len(s.constructors[client.Name]) != 1 {
		return nil
	}
	fields := []Field{
		{"package", s.file.Name.Name},
		{"constructor", s.constructors[client.Name][0]},
		{"client", client.Name},
		{"method", fn.Name.Name},
	}
	var names []ast.Expr
	inBody(fn, func(n ast.Node) {
		if call, ok := n.(*ast.CallExpr); ok {
			if name := wireArgument(call, recv.Names[0]); name != nil {
				names = append(names, name)
			}
		}
	})
	if len(names) == 1 {
		if operation := stringLiteral(names[0]); operation != "" {
			return []Observation{{"grpc.stub-method", append(fields, Field{"operation", operation})}}
		}
		if constant, ok := ast.Unparen(names[0]).(*ast.Ident); ok {
			if operation := stringLiteral(s.packageValue(constant, ast.Con)); operation != "" {
				return []Observation{{"grpc.stub-method",
					append(fields, Field{"constant", constant.Name}, Field{"operation", operation})}}
			}
		}
	}
	return []Observation{{"grpc.stub-gap", fields}}
}

// wireArgument gives the argument of c.cc.Invoke or c.cc.NewStream that is the wire name, for the
// receiver c: the second of Invoke(ctx, method, ...) and the third of NewStream(ctx, desc, method, ...),
// as grpc.ClientConnInterface declares them.
func wireArgument(call *ast.CallExpr, recv *ast.Ident) ast.Expr {
	fun, ok := ast.Unparen(call.Fun).(*ast.SelectorExpr)
	if !ok {
		return nil
	}
	conn, ok := ast.Unparen(fun.X).(*ast.SelectorExpr)
	if !ok || conn.Sel.Name != "cc" {
		return nil
	}
	if c, ok := ast.Unparen(conn.X).(*ast.Ident); !ok || c.Obj == nil || c.Obj != recv.Obj {
		return nil
	}
	at, ok := map[string]int{"Invoke": 1, "NewStream": 2}[fun.Sel.Name]
	if !ok || len(call.Args) <= at {
		return nil
	}
	return call.Args[at]
}

// packageValue gives the expression that a package-level declaration of this file gives to id, when
// id is a constant or a variable, as kind says, and nothing else in the file sets it.
func (s stubFile) packageValue(id *ast.Ident, kind ast.ObjKind) ast.Expr {
	if id.Obj == nil || id.Obj.Kind != kind || s.file.Scope.Lookup(id.Name) != id.Obj || s.assigned[id.Obj] {
		return nil
	}
	spec, ok := id.Obj.Decl.(*ast.ValueSpec)
	if !ok {
		return nil
	}
	for i, name := range spec.Names {
		if name.Name == id.Name && len(spec.Values) == len(spec.Names) {
			return spec.Values[i]
		}
	}
	return nil
}

// stringLiteral gives the value of a string literal, and "" for another expression or none.
func stringLiteral(e ast.Expr) string {
	if e == nil {
		return ""
	}
	lit, ok := ast.Unparen(e).(*ast.BasicLit)
	if !ok || lit.Kind != token.STRING {
		return ""
	}
	// go/parser has read the literal, so it unquotes.
	value, _ := strconv.Unquote(lit.Value)
	return value
}

func (s stubFile) service(fn *ast.FuncDecl) []Observation {
	var descriptors []*ast.Ident
	inBody(fn, func(n ast.Node) {
		call, ok := n.(*ast.CallExpr)
		if !ok || len(call.Args) != 2 {
			return
		}
		fun, ok := ast.Unparen(call.Fun).(*ast.SelectorExpr)
		if !ok || fun.Sel.Name != "RegisterService" {
			return
		}
		if ref, ok := ast.Unparen(call.Args[0]).(*ast.UnaryExpr); ok && ref.Op == token.AND {
			if id, ok := ast.Unparen(ref.X).(*ast.Ident); ok {
				descriptors = append(descriptors, id)
			}
		}
	})
	if len(descriptors) != 1 {
		return nil
	}
	name := serviceName(s.packageValue(descriptors[0], ast.Var))
	if name == "" {
		return nil
	}
	return []Observation{{"grpc.stub-service", []Field{
		{"package", s.file.Name.Name},
		{"register", fn.Name.Name},
		{"descriptor", descriptors[0].Name},
		{"service", name},
	}}}
}

// serviceName gives the ServiceName that a composite literal grpc.ServiceDesc{...} sets.
func serviceName(e ast.Expr) string {
	lit, ok := e.(*ast.CompositeLit)
	if !ok {
		return ""
	}
	if t, ok := lit.Type.(*ast.SelectorExpr); !ok || t.Sel.Name != "ServiceDesc" {
		return ""
	}
	for _, element := range lit.Elts {
		if pair, ok := element.(*ast.KeyValueExpr); ok {
			if key, ok := pair.Key.(*ast.Ident); ok && key.Name == "ServiceName" {
				return stringLiteral(pair.Value)
			}
		}
	}
	return ""
}
