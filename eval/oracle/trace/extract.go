package trace

import (
	"go/ast"
	"go/parser"
	"go/token"
	"path"
	"regexp"
	"strconv"
	"strings"
)

type found struct {
	kind   string
	fields map[string]span
}

var (
	clientMaker = regexp.MustCompile(`^New\w+Client$`)
	registrar   = regexp.MustCompile(`^Register\w+Server$`)
	workloadDoc = regexp.MustCompile(`^environment: (\S+)\nworkload: (\S+)\nprogram: (\S+)\n$`)
	bindingDoc  = regexp.MustCompile(`^environment: (\S+)\nworkload: (\S+)\nenv:\n  - name: (\S+)\n    service: ([\w-]+)\n$`)
)

// extractGo reads the gRPC occurrences of one file with go/parser, without the labels. An RPC name
// used outside gRPC comes back as "unrelated".
// An import is read only when a client or a registration goes through it.
func extractGo(src string, methods map[string]bool) ([]found, error) {
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "case", src, 0)
	if err != nil {
		return nil, err
	}
	at := func(n ast.Node) span {
		start := fset.Position(n.Pos()).Offset
		return span{start, fset.Position(n.End()).Offset - start}
	}
	var out []found
	used := map[string]bool{}
	use := func(e ast.Expr) {
		if sel, ok := e.(*ast.SelectorExpr); ok {
			if pkg, ok := sel.X.(*ast.Ident); ok {
				used[pkg.Name] = true
			}
		}
	}
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok {
			continue
		}
		if fn.Recv != nil && methods[fn.Name.Name] {
			t := fn.Recv.List[0].Type
			if star, ok := t.(*ast.StarExpr); ok {
				t = star.X
			}
			if fn.Type.Params.NumFields() == 2 {
				out = append(out, found{"handler", map[string]span{"receiver": at(t), "method": at(fn.Name)}})
			} else {
				out = append(out, found{"unrelated", map[string]span{"text": at(fn.Name)}})
			}
		}
		if fn.Body == nil {
			continue
		}
		clients, connections := map[string]bool{}, map[string]bool{}
		ast.Inspect(fn.Body, func(n ast.Node) bool {
			assign, ok := n.(*ast.AssignStmt)
			if !ok || len(assign.Rhs) != 1 {
				return true
			}
			call, ok := assign.Rhs[0].(*ast.CallExpr)
			if !ok {
				return true
			}
			sel, ok := call.Fun.(*ast.SelectorExpr)
			name, named := assign.Lhs[0].(*ast.Ident)
			if !ok || !named {
				return true
			}
			pkg, _ := sel.X.(*ast.Ident)
			switch {
			case pkg != nil && pkg.Name == "grpc" && (sel.Sel.Name == "NewClient" || sel.Sel.Name == "DialContext"):
				target := call.Args[0]
				if sel.Sel.Name == "DialContext" {
					target = call.Args[1]
				}
				fields := map[string]span{"function": at(fn.Name), "name": at(name), "dial": at(sel)}
				if key, ok := envKey(target); ok {
					s := at(key)
					fields["key"] = span{s.byte + 1, s.length - 2}
				} else {
					fields["target"] = at(target)
				}
				connections[name.Name] = true
				out = append(out, found{"connection", fields})
			case clientMaker.MatchString(sel.Sel.Name):
				clients[name.Name] = true
				use(sel)
				out = append(out, found{"client", map[string]span{"function": at(fn.Name), "name": at(name),
					"constructor": at(sel), "connection": at(call.Args[0])}})
			}
			return true
		})
		ast.Inspect(fn.Body, func(n ast.Node) bool {
			call, ok := n.(*ast.CallExpr)
			if !ok {
				return true
			}
			sel, ok := call.Fun.(*ast.SelectorExpr)
			if !ok {
				return true
			}
			receiver, _ := sel.X.(*ast.Ident)
			site := map[string]span{"function": at(fn.Name), "receiver": at(sel.X), "method": at(sel.Sel)}
			switch {
			case registrar.MatchString(sel.Sel.Name) && len(call.Args) == 2:
				handler := handlerOf(call.Args[1])
				use(sel)
				use(handler)
				out = append(out, found{"registration", map[string]span{"register": at(sel), "handler": at(handler)}})
			case methods[sel.Sel.Name] && receiver != nil && clients[receiver.Name]:
				out = append(out, found{"call", site})
			case methods[sel.Sel.Name]:
				out = append(out, found{"unrelated", map[string]span{"text": at(sel)}})
			case sel.Sel.Name == "Invoke" && receiver != nil && connections[receiver.Name]:
				site["method"] = at(call.Args[1])
				out = append(out, found{"invoke", site})
			}
			return true
		})
	}
	for _, spec := range file.Imports {
		s := at(spec.Path)
		fields := map[string]span{"package": {s.byte + 1, s.length - 2}}
		name := path.Base(strings.Trim(spec.Path.Value, `"`))
		if spec.Name != nil {
			name, fields["alias"] = spec.Name.Name, at(spec.Name)
		}
		if used[name] {
			out = append(out, found{"import", fields})
		}
	}
	return out, nil
}

func envKey(e ast.Expr) (*ast.BasicLit, bool) {
	call, ok := e.(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return nil, false
	}
	sel, ok := call.Fun.(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != "Getenv" {
		return nil, false
	}
	lit, ok := call.Args[0].(*ast.BasicLit)
	if !ok {
		return nil, false
	}
	value, err := strconv.Unquote(lit.Value)
	return lit, err == nil && `"`+value+`"` == lit.Value
}

func handlerOf(e ast.Expr) ast.Expr {
	if ref, ok := e.(*ast.UnaryExpr); ok {
		e = ref.X
	}
	if lit, ok := e.(*ast.CompositeLit); ok {
		return lit.Type
	}
	return e
}

// extractYAML reads the one supported form as whole-file text, and calls everything else unsupported.
func extractYAML(src string) found {
	names, m := []string{"environment", "workload", "program"}, workloadDoc.FindStringSubmatchIndex(src)
	kind := "workload"
	if m == nil {
		kind, names, m = "binding", []string{"environment", "workload", "key", "service"}, bindingDoc.FindStringSubmatchIndex(src)
	}
	if m == nil || strings.Contains(src, "\r") {
		return found{kind: "unsupported-binding"}
	}
	fields := map[string]span{}
	for i, name := range names {
		fields[name] = span{m[2*i+2], m[2*i+3] - m[2*i+2]}
	}
	return found{kind, fields}
}
