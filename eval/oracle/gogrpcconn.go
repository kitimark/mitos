package main

import (
	"go/ast"
	"go/scanner"
	"go/token"
	"go/types"
	"os"
	"slices"
	"strconv"
)

func goGrpcConn(file string) ([]Observation, error) {
	s, err := scopeGo(file)
	if err != nil {
		return nil, err
	}
	src, err := os.ReadFile(file)
	if err != nil {
		return nil, err
	}
	var observations []Observation
	if s.file.Name.Name == "main" {
		observations = append(observations, Observation{"go.main", []Field{{"package", "main"}}})
	}
	grpc := s.importNames("google.golang.org/grpc", "grpc")
	if len(grpc) == 0 {
		return observations, nil
	}
	dials := s.dials(grpc, s.importNames("os", "os"))
	// use reads a use of the connection e, whose text is the last of the fields.
	use := func(e ast.Expr, fields ...Field) {
		kind := "grpc.connection-gap"
		for _, d := range dials {
			if s.connects(d, e) {
				kind = "grpc.connection"
				fields = append([]Field{{"dial", d.dial}, {"conn", d.conn.Name()}, {"key", d.key}}, fields...)
			}
		}
		observations = append(observations, Observation{kind, fields})
	}
	ast.Inspect(s.file, func(n ast.Node) bool {
		call, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		if name, _ := s.callee(call); between(name, "New", "Client") && len(call.Args) == 1 {
			e := call.Args[0]
			use(e, Field{"constructor", name}, Field{"use", firstToken(src[e.Pos()-s.file.FileStart:])})
		}
		// A raw call has two fields when its receiver has a name.
		for _, raw := range rawCall(call) {
			if len(raw.Fields) == 2 {
				use(call.Fun.(*ast.SelectorExpr).X, Field{"use", raw.Fields[0].Text})
			}
		}
		return true
	})
	return observations, nil
}

func firstToken(src []byte) string {
	var s scanner.Scanner
	s.Init(token.NewFileSet().AddFile("", -1, len(src)), src, nil, 0)
	_, tok, text := s.Scan()
	if tok.IsOperator() {
		return tok.String()
	}
	return text
}

// importNames gives the name of each import of the path in the file: its own name when the import gives no
// other, and _ and . too, which no expression can use.
func (s *scopedFile) importNames(path, own string) []string {
	var names []string
	for _, spec := range s.file.Imports {
		if p, _ := strconv.Unquote(spec.Path.Value); p != path {
			continue
		}
		if spec.Name != nil {
			names = append(names, spec.Name.Name)
		} else {
			names = append(names, own)
		}
	}
	return names
}

// packageCall gives F and the call when e is exactly a call g.F(...) of the package that has the names.
func (s *scopedFile) packageCall(e ast.Expr, names []string) (string, *ast.CallExpr) {
	call, ok := e.(*ast.CallExpr)
	if !ok {
		return "", nil
	}
	fun, ok := call.Fun.(*ast.SelectorExpr)
	if !ok {
		return "", nil
	}
	if g, ok := s.imported(fun.X); !ok || !slices.Contains(names, g) {
		return "", nil
	}
	return fun.Sel.Name, call
}

// dial is a statement conn, err := grpc.NewClient(os.Getenv("KEY"), ...).
type dial struct {
	set       *ast.AssignStmt
	conn      *types.Var
	dial, key string
}

// targetAt holds the functions that dial, with the place of the target in their arguments.
var targetAt = map[string]int{"NewClient": 0, "Dial": 0, "DialContext": 1}

func (s *scopedFile) dials(grpc, os []string) []dial {
	var dials []dial
	ast.Inspect(s.file, func(n ast.Node) bool {
		set, ok := n.(*ast.AssignStmt)
		if !ok || set.Tok != token.DEFINE || len(set.Lhs) != 2 || len(set.Rhs) != 1 || !s.inList(set) {
			return true
		}
		f, call := s.packageCall(set.Rhs[0], grpc)
		at, ok := targetAt[f]
		if !ok || len(call.Args) <= at || call.Ellipsis.IsValid() {
			return true
		}
		for _, option := range call.Args[at+1:] {
			if f, _ := s.packageCall(option, grpc); f != "WithTransportCredentials" {
				return true
			}
		}
		key := s.envKey(call.Args[at], os)
		if id, ok := set.Lhs[0].(*ast.Ident); ok && key != "" {
			conn, _ := s.info.ObjectOf(id).(*types.Var)
			dials = append(dials, dial{set, conn, f, key})
		}
		return true
	})
	return dials
}

// envKey gives KEY when e is exactly os.Getenv("KEY"), and "" otherwise.
func (s *scopedFile) envKey(e ast.Expr, os []string) string {
	f, call := s.packageCall(e, os)
	if f != "Getenv" || len(call.Args) != 1 {
		return ""
	}
	lit, ok := call.Args[0].(*ast.BasicLit)
	if !ok || lit.Kind != token.STRING {
		return ""
	}
	key, _ := strconv.Unquote(lit.Value)
	return key
}

// connects says that e is the variable that d sets, after d, and that nothing else can have set it.
// The variable's scope is the block or the clause body of d, because := sets no variable of an outer one.
func (s *scopedFile) connects(d dial, e ast.Expr) bool {
	id, ok := e.(*ast.Ident)
	if !ok || s.object(id) != types.Object(d.conn) || id.Pos() < d.set.End() {
		return false
	}
	// A function literal can run after a return has set a named result, or a goto has led back to code
	// before d that sets the variable. No code before d knows a variable that d declares.
	if s.info.Defs[d.set.Lhs[0].(*ast.Ident)] == nil && s.inOtherLiteral(id, d.set) {
		return false
	}
	return !slices.ContainsFunc(s.connChanges(d.conn), func(n ast.Node) bool {
		// d overwrites what the code before it sets, unless that code can run later: through a pointer,
		// or in a function literal.
		_, pointer := n.(*ast.UnaryExpr)
		return pointer || n.Pos() >= d.set.End() || s.inOtherLiteral(n, d.set)
	})
}

// connChanges gives the changes of x, with those through it, as in *x = y.
func (s *scopedFile) connChanges(x types.Object) []ast.Node {
	var through []*ast.StarExpr
	ast.Inspect(s.file, func(n ast.Node) bool {
		if star, ok := n.(*ast.StarExpr); ok {
			if id, ok := ast.Unparen(star.X).(*ast.Ident); ok && s.object(id) == x {
				through = append(through, star)
			}
		}
		return true
	})
	var changes []ast.Node
	for _, c := range s.changes(x) {
		changes = append(changes, c.node)
	}
	for _, c := range changesOf(s, through) {
		// &*x is x, and not a pointer to it.
		if _, ok := c.node.(*ast.UnaryExpr); !ok {
			changes = append(changes, c.node)
		}
	}
	return changes
}

// inOtherLiteral says that n stands in a function literal that does not hold the statement set.
func (s *scopedFile) inOtherLiteral(n, set ast.Node) bool {
	for ; n != nil; n = s.around[n] {
		if lit, ok := n.(*ast.FuncLit); ok && !within(lit, set.Pos()) {
			return true
		}
	}
	return false
}
