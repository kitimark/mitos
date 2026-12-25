import concurrent.futures
import os
import pathlib
import re
import shutil
import subprocess
import stat
import sys
import threading

src = pathlib.Path(sys.argv[1])
work = pathlib.Path(sys.argv[2])

mutants = [
    ("goenv ignores shadowing", "goenv.go", "return ok && !declaredInFile(x) && imp.names[x.Name]", "return ok && imp.names[x.Name]"),
    ("goenv ignores aliases", "goenv.go", "\t\t\timp.names[spec.Name.Name] = true\n", ""),
    ("goenv drops dot imports", "goenv.go", "\t\treturn imp.dot && !declaredInFile(fun) && envReaders[fun.Name]", "\t\treturn false"),
    ("goenv keeps parentheses", "goenv.go", "lit, ok := ast.Unparen(call.Args[0]).(*ast.BasicLit)", "lit, ok := call.Args[0].(*ast.BasicLit)"),
    ("gogrpcstub takes a constructor of any name", "gogrpcstub.go", "if fn.Recv != nil || !between(fn.Name.Name, \"New\", \"Client\") {", "if fn.Recv != nil {"),
    ("gogrpcstub takes a method as a constructor", "gogrpcstub.go", "if fn.Recv != nil || !between(", "if !between("),
    ("gogrpcstub lets nothing stand between prefix and suffix", "gogrpcstub.go", "len(name) > len(prefix)+len(suffix) && ", ""),
    ("gogrpcstub takes the first of two constructors", "gogrpcstub.go", "len(s.constructors[client.Name]) != 1", "len(s.constructors[client.Name]) == 0"),
    ("gogrpcstub takes the first of two calls", "gogrpcstub.go", "if len(names) == 1 {", "if len(names) > 0 {"),
    ("gogrpcstub drops a method with no name", "gogrpcstub.go", "\treturn []Observation{{\"grpc.stub-gap\", fields}}\n", "\treturn nil\n"),
    ("gogrpcstub reads a function literal as the function around it", "gogrpcstub.go", "if _, ok := n.(*ast.FuncLit); ok {", "if false {"),
    ("gogrpcstub takes a call of another value", "gogrpcstub.go", "!ok || c.Obj == nil || c.Obj != recv.Obj {", "!ok || c == nil {"),
    ("gogrpcstub takes a call of a shadowed receiver", "gogrpcstub.go", "c.Obj == nil || c.Obj != recv.Obj", "c.Name != recv.Name"),
    ("gogrpcstub takes a call of another field", "gogrpcstub.go", "if !ok || conn.Sel.Name != \"cc\" {", "if !ok {"),
    ("gogrpcstub reads the descriptor of a stream as its name", "gogrpcstub.go", "\"NewStream\": 2}", "\"NewStream\": 1}"),
    ("gogrpcstub reads a variable as a constant", "gogrpcstub.go", "s.packageValue(constant, ast.Con)", "s.packageValue(constant, ast.Var)"),
    ("gogrpcstub reads a local constant", "gogrpcstub.go", " || s.file.Scope.Lookup(id.Name) != id.Obj", ""),
    ("gogrpcstub ignores a second assignment", "gogrpcstub.go", " || s.assigned[id.Obj] {", " {"),
    ("gogrpcstub reads the first name of a declaration", "gogrpcstub.go", "return spec.Values[i]", "return spec.Values[i*0]"),
    ("gogrpcstub keeps the source text", "gogrpcstub.go", "value, _ := strconv.Unquote(lit.Value)", "value := strconv.Itoa(0) + lit.Value"),
    ("gogrpcstub loses the constant's name", "gogrpcstub.go", "Field{\"constant\", constant.Name}, ", ""),
    ("gogrpcstub takes the first of two registrations", "gogrpcstub.go", "if len(descriptors) != 1 {", "if len(descriptors) == 0 {"),
    ("gogrpcstub takes any Register function", "gogrpcstub.go", "between(fn.Name.Name, \"Register\", \"Server\")", "true"),
    ("gogrpcstub takes any descriptor type", "gogrpcstub.go", "!ok || t.Sel.Name != \"ServiceDesc\"", "!ok || t == nil"),
    ("gogrpcstub reads another field as the service name", "gogrpcstub.go", "ok && key.Name == \"ServiceName\"", "ok && key != nil"),
    ("goscoped gives an import the last part of its path as its name", "goscoped.go", "types.NewPackage(path, \"import of \"+path)", "types.NewPackage(path, path[max(0, len(path)-len(\"client\")):])"),
    ("goscoped drops the names of code that go/types skips", "goscoped.go", "\ts.resolveUnchecked()\n", ""),
    ("goscoped forgets that skipped code declares names", "goscoped.go", "\t\t\ts.info.Defs[id] = at[declared]\n", "\t\t\t_ = id\n"),
    ("goscoped reads a predeclared name as the file's own", "goscoped.go", "if o == nil || o.Parent() == types.Universe {", "if o == nil {"),
    ("goscoped reads the field name of an unknown type as a variable", "goscoped.go", "\t\treturn n.Key == id\n", "\t\treturn false\n"),
    ("goscoped takes any variable for a package", "goscoped.go", "\tcase nil, *types.PkgName:\n", "\tcase nil, *types.PkgName, *types.Var:\n"),
    ("goscoped takes a conversion for a call", "goscoped.go", "if _, ok := s.object(fun).(*types.TypeName); !ok {", "if fun != nil {"),
    ("goscoped takes one of two declared variables", "goscoped.go", "len(set.Lhs) != 1 || len(set.Rhs) != 1 || ", ""),
    ("goscoped takes a variable of a header", "goscoped.go", " || !s.inList(set) {", " {"),
    ("goscoped misses a statement with a label", "goscoped.go", "\t\treturn s.inList(around)\n", "\t\treturn false\n"),
    ("goscoped misses a statement of a case", "goscoped.go", "\tcase *ast.CaseClause:\n\t\treturn true\n", ""),
    ("goscoped misses a statement of a select", "goscoped.go", "return around.Comm != n", "return false"),
    ("goscoped ignores &x", "goscoped.go", "if n.Op == token.AND {\n\t\t\t\tchanges", "if false {\n\t\t\t\tchanges"),
    ("goscoped ignores an assignment", "goscoped.go", "if slices.Contains(n.Lhs, e) {", "if false {"),
    ("goscoped ignores the variable of a range", "goscoped.go", "if e == n.Key || e == n.Value {", "if false {"),
    ("goscoped ignores parentheses around an assigned variable", "goscoped.go", "\t\t\tp, ok := s.around[e].(*ast.ParenExpr)\n\t\t\tif !ok {", "\t\t\tp, ok := s.around[e].(*ast.ParenExpr)\n\t\t\tif true || !ok {"),
    ("goscoped puts an assignment before its right side", "goscoped.go", "if slices.Contains(n.Lhs, e) {\n\t\t\t\tchanges = append(changes, change{n, n.End()})", "if slices.Contains(n.Lhs, e) {\n\t\t\t\tchanges = append(changes, change{n, n.Pos()})"),
    ("goscoped ignores a change before the call", "goscoped.go", "return c.at < call.End() || slices", "return slices"),
    ("goscoped counts a change after the call", "goscoped.go", "return c.at < call.End() ||", "return c.at != 0 ||"),
    ("goscoped ignores a loop around the call", "goscoped.go", "\t\t\tagain = append(again, n)\n", ""),
    ("goscoped ignores a function literal that runs later", "goscoped.go", "if !s.runsInPlace(n) && len(changes) > 0 {", "if false {"),
    ("goscoped says that every function literal runs later", "goscoped.go", "if !s.runsInPlace(n) && len(changes) > 0 {", "if len(changes) > 0 {"),
    ("goscoped runs a deferred function in place", "goscoped.go", "case *ast.GoStmt, *ast.DeferStmt:", "case *ast.GoStmt:"),
    ("goscoped ignores a goto", "goscoped.go", "if n.Tok == token.GOTO && ", "if false && "),
    ("goscoped reads a generic receiver as T", "goscoped.go", "\tif id, ok := t.(*ast.Ident); ok {\n\t\treturn id.Name", "\tif ix, ok := t.(*ast.IndexExpr); ok {\n\t\tt = ix.X\n\t}\n\tif id, ok := t.(*ast.Ident); ok {\n\t\treturn id.Name"),
    ("gogrpcclient reads a constructor of two arguments", "gogrpcclient.go", " && len(n.Args) == 1 {", " && len(n.Args) > 0 {"),
    ("gogrpcclient reads a constructor of no argument", "gogrpcclient.go", " && len(n.Args) == 1 {", " && len(n.Args) < 2 {"),
    ("gogrpcclient drops a constructor used as a value", "gogrpcclient.go", "observations = append(observations, clientGap(n.Sel.Name))", "_ = n"),
    ("gogrpcclient takes a constructor of a variable", "gogrpcclient.go", "\tpkg, ok := s.imported(fun.X)\n\tif !ok {\n\t\treturn gap\n\t}", "\tpkg, ok := s.imported(fun.X)\n\tif !ok {\n\t\tpkg = \"pb\"\n\t}"),
    ("gogrpcclient ignores another value of the client", "gogrpcclient.go", "x == nil || len(s.changes(x)) > 0", "x == nil"),
    ("gogrpcclient matches the client by its name", "gogrpcclient.go", "for _, id := range s.uses[types.Object(x)] {", "var ids []*ast.Ident\n\tfor o, uses := range s.uses {\n\t\tif _, ok := o.(*types.Var); ok && o.Name() == x.Name() {\n\t\t\tids = append(ids, uses...)\n\t\t}\n\t}\n\tfor _, id := range ids {"),
    ("gogrpcclient ignores other uses of the client", "gogrpcclient.go", "\t\t\tothers = true\n", "\t\t\tothers = false\n"),
    ("gogrpcclient drops the calls of a client that is passed on", "gogrpcclient.go", "\tif others || len(calls) == 0 {\n\t\tcalls = append(calls, gap...)", "\tif others || len(calls) == 0 {\n\t\tcalls = gap"),
    ("gogrpcclient reads a method value as a call", "gogrpcclient.go", "!ok || sel.X != x || !s.called(sel) {", "!ok || sel.X != x {"),
    ("gogrpcclient takes a raw call with fewer arguments", "gogrpcclient.go", "\"Invoke\": 4, \"NewStream\": 3}", "\"Invoke\": 3, \"NewStream\": 2}"),
    ("gogrpcclient takes a raw call with more arguments only", "gogrpcclient.go", "\"Invoke\": 4, \"NewStream\": 3}", "\"Invoke\": 5, \"NewStream\": 4}"),
    ("gogrpcclient loses the field that holds the connection", "gogrpcclient.go", "\tcase *ast.SelectorExpr:\n\t\tfields = append(fields, Field{\"receiver\", x.Sel.Name})\n", ""),
    ("gogrpcconn drops the package clause", "gogrpcconn.go", "if s.file.Name.Name == \"main\" {", "if false {"),
    ("gogrpcconn reads any package as main", "gogrpcconn.go", "if s.file.Name.Name == \"main\" {", "if s.file.Name.Name != \"\" {"),
    ("gogrpcconn reads a file that does not import grpc", "gogrpcconn.go", "if len(grpc) == 0 {", "if false {"),
    ("gogrpcconn ignores a blank import", "gogrpcconn.go", "\t\t\tnames = append(names, spec.Name.Name)\n", "\t\t\tif spec.Name.Name != \"_\" {\n\t\t\t\tnames = append(names, spec.Name.Name)\n\t\t\t}\n"),
    ("gogrpcconn ignores the name of an import", "gogrpcconn.go", "names = append(names, spec.Name.Name)", "names = append(names, own)"),
    ("gogrpcconn takes an import of another path", "gogrpcconn.go", "p != path {", "p[max(0, len(p)-len(own)):] != own {"),
    ("gogrpcconn reads a constructor of two arguments", "gogrpcconn.go", "&& len(call.Args) == 1 {", "&& len(call.Args) > 0 {"),
    ("gogrpcconn reads a raw call with no name before the dot", "gogrpcconn.go", "if len(raw.Fields) == 2 {", "if len(raw.Fields) > 0 {"),
    ("gogrpcconn loses a first token that is an operator", "gogrpcconn.go", "if tok.IsOperator() {", "if false {"),
    ("gogrpcconn takes a variable for a package", "gogrpcconn.go", "g, ok := s.imported(fun.X); !ok || !slices.Contains(names, g)", "g, ok := fun.X.(*ast.Ident); !ok || !slices.Contains(names, g.Name)"),
    ("gogrpcconn takes any package", "gogrpcconn.go", "!ok || !slices.Contains(names, g)", "!ok || g == \"\""),
    ("gogrpcconn reads x, y = as a dial", "gogrpcconn.go", "set.Tok != token.DEFINE || ", ""),
    ("gogrpcconn reads a dial of one variable", "gogrpcconn.go", "len(set.Lhs) != 2 || ", ""),
    ("gogrpcconn reads a dial beside another value", "gogrpcconn.go", "len(set.Rhs) != 1 || ", ""),
    ("gogrpcconn reads a dial of a header", "gogrpcconn.go", " || !s.inList(set) {", " {"),
    ("gogrpcconn reads the context as the target", "gogrpcconn.go", "\"DialContext\": 1}", "\"DialContext\": 0}"),
    ("gogrpcconn reads any function as a dial", "gogrpcconn.go", "if !ok || len(call.Args) <= at ||", "if call == nil || len(call.Args) <= at ||"),
    ("gogrpcconn takes spread options", "gogrpcconn.go", " || call.Ellipsis.IsValid()", ""),
    ("gogrpcconn takes any option of grpc", "gogrpcconn.go", "f != \"WithTransportCredentials\"", "f == \"\""),
    ("gogrpcconn reads the first option only", "gogrpcconn.go", "range call.Args[at+1:] {", "range call.Args[at+1 : min(at+2, len(call.Args))] {"),
    ("gogrpcconn reads any function of os", "gogrpcconn.go", "if f != \"Getenv\" || ", "if f == \"\" || "),
    ("gogrpcconn reads the first of two arguments of Getenv", "gogrpcconn.go", "len(call.Args) != 1", "len(call.Args) == 0"),
    ("gogrpcconn reads a key in parentheses", "gogrpcconn.go", "call.Args[0].(*ast.BasicLit)", "ast.Unparen(call.Args[0]).(*ast.BasicLit)"),
    ("gogrpcconn reads a key that is no string", "gogrpcconn.go", " || lit.Kind != token.STRING", ""),
    ("gogrpcconn takes an empty key", "gogrpcconn.go", "; ok && key != \"\" {", "; ok && key != \"x\" {"),
    ("gogrpcconn keeps the source text of a key", "gogrpcconn.go", "key, _ := strconv.Unquote(lit.Value)", "key := lit.Value[1 : len(lit.Value)-1]"),
    ("gogrpcconn matches the connection by its name", "gogrpcconn.go", "s.object(id) != types.Object(d.conn)", "id.Name != d.conn.Name()"),
    ("gogrpcconn reads a use before the dial", "gogrpcconn.go", " || id.Pos() < d.set.End()", ""),
    ("gogrpcconn ignores a pointer from before the dial", "gogrpcconn.go", "_, pointer := n.(*ast.UnaryExpr)", "pointer := false"),
    ("gogrpcconn ignores a change after the dial", "gogrpcconn.go", "n.Pos() >= d.set.End() || ", ""),
    ("gogrpcconn ignores a function literal from before the dial", "gogrpcconn.go", " || s.inOtherLiteral(n, d.set)", ""),
    ("gogrpcconn counts every change before the dial", "gogrpcconn.go", " || s.inOtherLiteral(n, d.set)", " || n != nil"),
    ("gogrpcconn counts a change beside the dial in a function literal", "gogrpcconn.go", "ok && !within(lit, set.Pos())", "ok && lit != nil"),
    ("gogrpcconn ignores an assignment through the connection", "gogrpcconn.go", "through = append(through, star)", "_ = star"),
    ("gogrpcconn ignores parentheses in *(x)", "gogrpcconn.go", "ast.Unparen(star.X).", "star.X."),
    ("gogrpcconn reads a use in a function literal that can run late", "gogrpcconn.go", "== nil && s.inOtherLiteral(id, d.set)", "== nil && false"),
    ("gogrpcconn reads no use in a function literal", "gogrpcconn.go", "== nil && s.inOtherLiteral(id, d.set)", "!= nil && s.inOtherLiteral(id, d.set)"),
    ("gogrpcconn takes &*x for a pointer to x", "gogrpcconn.go", "if _, ok := c.node.(*ast.UnaryExpr); !ok {", "if c.node != nil {"),
    ("gogrpcserver takes a registration of a variable", "gogrpcserver.go", "\t\tif !ok {\n\t\t\treturn registrationGap(name)\n", "\t\tif !ok {\n\t\t\tpkg = \"pb\"\n"),
    ("gogrpcserver drops a qualified registration used as a value", "gogrpcserver.go", "between(name, \"Register\", \"Server\") && !s.called(n) || ", "false || "),
    ("gogrpcserver drops a registration used as a value", "gogrpcserver.go", "between(n.Name, \"Register\", \"Server\") && s.isUse(n) && !s.called(n)", "false"),
    ("gogrpcserver takes a declaration for a use", "gogrpcserver.go", "\tif _, declares := s.info.Defs[id]; declares {\n\t\treturn false\n\t}\n", ""),
    ("gogrpcserver takes a field's name for a use", "gogrpcserver.go", "s.info.Uses[id] != nil && !(ok && x.IsField())", "s.info.Uses[id] != nil && (ok || x == nil)"),
    ("gogrpcserver takes the key of an unknown type for a use", "gogrpcserver.go", "return !s.nameOnly(id) && ", "return "),
    ("gogrpcserver drops RegisterService used as a value", "gogrpcserver.go", "\tif !s.called(fun) {\n\t\treturn true\n", "\tif !s.called(fun) {\n\t\treturn false\n"),
    ("gogrpcserver reads RegisterService with no argument", "gogrpcserver.go", "\tif len(call.Args) == 0 {\n\t\treturn false\n\t}\n", "\tif len(call.Args) == 0 {\n\t\treturn true\n\t}\n"),
    ("gogrpcserver skips a RegisterService of any method", "gogrpcserver.go", "method == nil || method.Name.Name != \"RegisterService\"", "method == nil"),
    ("gogrpcserver skips a RegisterService that passes on another value", "gogrpcserver.go", "first == nil || s.object(id) != first || ", "first == nil || id == nil || "),
    ("gogrpcserver skips a RegisterService that passes on a changed value", "gogrpcserver.go", " || s.mayChange(first, call)", ""),
    ("gogrpcserver never skips a RegisterService", "gogrpcserver.go", "return first == nil || s.object(id)", "return true || s.object(id)"),
    ("gogrpcserver reads the second of three arguments", "gogrpcserver.go", "if len(call.Args) == 2 && ", "if len(call.Args) >= 2 && "),
    ("gogrpcserver drops a handler whose variable gets another value", "gogrpcserver.go", "\tif !ok {\n\t\treturn nil\n\t}\n\tif method", "\tif !ok || s.mayChange(x, call) {\n\t\treturn nil\n\t}\n\tif method"),
    ("gogrpcserver takes a call of a variable for a registration", "gogrpcserver.go", "\t\tcase *types.Var, *types.Const:\n", "\t\tcase *types.Const:\n"),
    ("gogrpcserver takes a call of a constant for a registration", "gogrpcserver.go", "\t\tcase *types.Var, *types.Const:\n", "\t\tcase *types.Var:\n"),
    ("gogrpcserver takes a call of its own function for a gap", "gogrpcserver.go", "\t\tcase *types.Var, *types.Const:\n", "\t\tcase *types.Var, *types.Const, *types.Func:\n"),
    ("gogrpcserver reads a spread argument", "gogrpcserver.go", " && !call.Ellipsis.IsValid()", ""),
    ("gogrpcserver takes a type for a use", "gogrpcserver.go", "return !s.nameOnly(id) && !s.isType(id)", "return !s.nameOnly(id)"),
    ("gogrpcserver takes a type of a package for a use", "gogrpcserver.go", " && !s.isType(n) {", " {"),
    ("gogrpcserver takes a variable for a type", "gogrpcserver.go", "\t\tcase nil, *types.TypeName:\n", "\t\tcase nil, *types.TypeName, *types.Var:\n"),
    ("gogrpcserver takes a field for a type", "gogrpcserver.go", "if _, ok := s.imported(x.X); !ok {\n\t\t\treturn false", "if _, ok := s.imported(x.X); !ok {\n\t\t\treturn s.inTypePlace(e)"),
    ("gogrpcserver takes the case of any switch for a type", "gogrpcserver.go", "return ok && slices.Contains(n.List, e)", "return ok || slices.Contains(n.List, e)"),
    ("gogrpcserver takes the argument of any call for a type", "gogrpcserver.go", "return ok && (builtin.Name() == \"new\" || builtin.Name() == \"make\")", "return ok || builtin == nil"),
    ("gogrpcserver reads any receiver", "gogrpcserver.go", "s.info.Defs[names[0]] == types.Object(x) && t != \"\"", "t != \"\""),
    ("gogrpcserver misses the receiver", "gogrpcserver.go", "\t\t\treturn []Field{{\"type\", t}}\n", "\t\t\t_ = t\n"),
    ("gogrpcserver reads a variable of any declaration", "gogrpcserver.go", "set != nil && s.declared(set) == x {", "set != nil {"),
    ("gogrpcserver reads a type of a function", "gogrpcserver.go", "o == nil || o.Parent() == s.pkg.Scope()", "o == nil || t != nil"),
    ("gogrpcserver misses a type of another file", "gogrpcserver.go", "o == nil || o.Parent() == s.pkg.Scope()", "o != nil && o.Parent() == s.pkg.Scope()"),
    ("gogrpcserver reads &(T{}) as &T{}", "gogrpcserver.go", "ref.Op == token.AND {\n\t\te = ref.X", "ref.Op == token.AND {\n\t\te = ast.Unparen(ref.X)"),
    ("gogrpcserver takes a type of a variable's field", "gogrpcserver.go", "if pkg, ok := s.imported(t.X); ok {\n\t\t\treturn []Field{{\"package\", pkg}", "if pkg, ok := s.imported(t.X); ok || true {\n\t\t\treturn []Field{{\"package\", pkg + \"x\"[:0]}"),
    ("gogrpcserver reads a private method", "gogrpcserver.go", "name[0] < 'A' || 'Z' < name[0] || ", ""),
    ("gogrpcserver takes any capital", "gogrpcserver.go", "name[0] < 'A' || 'Z' < name[0] || ", "('a' <= name[0] && name[0] <= 'z') || "),
    ("gogrpcserver reads a method whose first result is an error", "gogrpcserver.go", "results.List[len(results.List)-1].Type", "results.List[0].Type"),
    ("gogrpcserver reads a method with any last result", "gogrpcserver.go", "!ok || last.Name != \"error\" || t == \"\"", "!ok || last == nil || t == \"\""),
    ("gogrpcserver reads a method of a generic type", "gogrpcserver.go", " || t == \"\" {\n\t\treturn nil", " {\n\t\tif t == \"\" {\n\t\t\tt = \"box\"\n\t\t}"),
    ("goimport keeps the source text", "goimport.go", "path, err := strconv.Unquote(spec.Path.Value)", "path, err := spec.Path.Value, error(nil)\n\t\t_ = strconv.Unquote"),
    ("render keeps duplicates", "expected.go", "\trows = slices.Compact(rows)\n", ""),
    ("render drops the header", "expected.go", '\tb.WriteString(header + "\\n")\n', ""),
    ("no control-character rule", "expected.go", "\t\t\t\tif r < 0x20 || r == 0x7f {", "\t\t\t\tif _ = r; false {"),
    ("empty fields pass", "expected.go", '\t\t\tif f.Text == "" && !mayBeEmpty[[2]string{o.Type, f.Name}] {', "\t\t\tif false {"),
    ("goimport drops the alias", "goimport.go", "\t\tif spec.Name != nil {", "\t\tif false {"),
    ("goimport puts the alias after the path", "goimport.go", 'fields = append(fields, Field{"package", path})', 'fields = append([]Field{{"package", path}}, fields...)'),
    ("a row drops the field names", "expected.go", 'f.Name+"="+f.Text', "f.Text"),
    ("a refused case does not stop the write", "refresh.go", "\tif len(refused) > 0 {", "\tif false {"),
    ("stray case files pass", "refresh.go", "\tif !slices.Equal(files, pinned) {", "\tif false {"),
    ("ghauses applies merge keys", "ghauses.lean", "if text? k = some key then", "if text? k = some key ∨ text? k = some \"<<\" then"),
    ("ghauses skips job-level uses", "ghauses.lean", "return (← direct job v) ++ (← gather", "return (← gather"),
    ("ghauses reads the last repeated key", "ghauses.lean", "  check doc.value\n", ""),
    ("check mode writes", "refresh.go", "\t\tif check {\n\t\t\tstate = \"differs\"\n\t\t}\n", ""),
    ("the summary drops the tool", "refresh.go", "state, tool)", "state, tool[:0])"),
    ("goenv ignores shadowing of a dot import", "goenv.go", "return imp.dot && !declaredInFile(fun) && envReaders[fun.Name]", "return imp.dot && envReaders[fun.Name]"),
    ("the control-character rule lets DEL pass", "expected.go", "\t\t\t\tif r < 0x20 || r == 0x7f {", "\t\t\t\tif r < 0x20 {"),
    ("ghauses refuses only a repeated uses", "ghauses.lean", "    if t ∈ ts then", "    if t = \"uses\" ∧ t ∈ ts then"),
    ("ghauses reads the first of two documents", "ghauses.lean", "  let #[doc] := docs | throw", "  let some doc := docs[0]? | throw"),
    ("ghauses leaves aliases unresolved", "ghauses.lean", "TokenParser.parseYaml src", "TokenParser.parseYamlRaw src"),
    ("a refusal of ghauses is lost", "ghauses.go", "reading{err: fmt.Errorf(\"%s refuses it: %s\", program, *answer.Refused)}", "reading{}"),
    ("leanheader keeps the offsets of the text with no CRLF", "leanheader.lean", "    | '\\r' :: '\\n' :: rest => raw := raw + 2; left := left - 1; cs := rest\n", ""),
    ("leanheader ignores a message about a modifier", "leanheader.lean", "messages.toList.head?", "(messages.toList.drop 9).head?"),
    ("leanheader ignores Lake", "leanheader.lean", "  if lake.error?.isNone && lean", "  if true || lake.error?.isNone && lean"),
    ("leanheader reads a file with a byte order mark", "leanheader.lean", "  if src.startsWith \"\\uFEFF\" then", "  if false then"),
    ("leanheader puts an open comment at its start", "leanheader.lean", "err.unexpected == \"unterminated comment\"", "err.unexpected == \"another error\""),
    ("leanheader drops all", "leanheader.lean", "          optional \"all\" a ++ s.token", "          s.token"),
    ("leanheader drops prelude", "leanheader.lean", " ++\n      (preludeTk.map (s.token \"prelude\")).getD []", ""),
    ("a refusal of leanheader is lost", "leanheader.go", "reading{err: fmt.Errorf(\"leanheader.lean refuses it: %s\", *answer.Refused)}", "reading{}"),
    ("an error at the end of the file is refused", "expected.go", "\t{\"lean.header-invalid\", \"at\"}: true,\n", ""),
    ("a header that ends nowhere is refused", "expected.go", "\t{\"lean.header\", \"end\"}:        true,\n", ""),
    ("refresh writes a new file and renames it", "refresh.go", "\t\tif err := os.WriteFile(path, want, 0o644); err != nil {", "\t\tif err := errors.Join(os.WriteFile(path+\".new\", want, 0o644), os.Rename(path+\".new\", path)); err != nil {"),
    ("refresh rewrites an unchanged file", "refresh.go", "\tcase \"written\":", "\tcase \"written\", \"unchanged\":"),
    ("refresh follows links", "refresh.go", "\tif !dir && !fi.Mode().IsRegular() {", "\tif !dir && fi.IsDir() {"),
    ("a linked directory passes", "refresh.go", "\tif dir && !fi.IsDir() {", "\tif false {"),
    ("non-regular case files pass", "refresh.go", "\t\tif !e.Type().IsRegular() {", "\t\tif false {"),
    ("a later argument may start with -", "refresh.go", "\t\tif strings.HasPrefix(a, \"-\") {", "\t\tif _ = a; false {"),
    ("trace reads a conflict as one answer", "trace/derive.go", '\t\to.outcome = "conflict"\n', '\t\to.outcome = "one"\n'),
    ("trace calls a provisional answer unique", "trace/derive.go", "len(reasons) == 0 && len(gaps) == 0", "len(reasons) == 0"),
    ("trace binds a key of another workload", "trace/derive.go", 'o.text("workload") == w.text("workload") && ', ""),
    ("trace binds across environments", "trace/derive.go", 'o.text("environment") == environment && o.text("workload") == w', 'o.text("workload") == w'),
    ("trace binds another key", "trace/derive.go", ' && o.text("key") == key', ""),
    ("trace counts a test double as a registration", "trace/derive.go", 'fs.pick("production", "registration"', 'fs.pick("", "registration"'),
    ("trace selects a registration of another program", "trace/derive.go", 'program != w.text("program")', "len(program) < 0"),
    ("trace ignores a withdrawal", "trace/derive.go", " && !slices.Contains(v.withdraw, o.id)", ""),
    ("trace ignores a skip", "trace/derive.go", "\t\t\t!slices.Contains(v.skip, o.file()) && ", "\t\t\t"),
    ("trace accepts a splice", "trace/labels.go", '\treturn "no-such-occurrence", nil', '\treturn "", nil'),
    ("trace accepts a target with no span", "trace/labels.go", "\t\tcase !f.anchored:", "\t\tcase false:"),
    ("trace accepts fields of two files", "trace/labels.go", "\t\tcase f.path != o.path:", "\t\tcase false:"),
    ("trace accepts any role", "trace/labels.go", "\tif roleOf(o.path, src) != o.role {", "\tif false {"),
    ("a trace label loses the conflicting target", "trace/testdata/status/answers.tsv", "conflicting-target\tcall-orders\tproduction\tdestination\tproduction/west\tcall-orders,client-ready,conn-ready,mod-checkout,production-checkout,bind-west\n", ""),
    ("a trace label loses one of two supports", "trace/testdata/status/answers.tsv", "duplicate-binding\tcall-orders\tproduction\tdestination\tproduction/north\tcall-orders,client-ready,conn-ready,mod-checkout,production-checkout,bind-copy\n", ""),
    ("a trace label calls the conflict's source unique", "trace/testdata/status/outcomes.tsv", "source\tone\tno\tdestination-conflict", "source\tone\tyes\tdestination-conflict"),
    ("a trace label closes the probe's destination", "trace/testdata/kubernetes/outcomes.tsv", "base\tcall-probe\t-\tdestination\tunresolved", "base\tcall-probe\t-\tdestination\tone"),
    ("a pinned Kubernetes file changes", "trace/testdata/kubernetes/repos/kubernetes/pkg/probe/grpc/grpc.go", "// New Prober for execute grpc probe", "// New prober for execute grpc probe"),
    ("a new call site has no label", "trace/testdata/status/repos/checkout/cmd/checkout/main.go", "\treturn nil\n}\n", "\tclient.Check(ctx, nil)\n\treturn nil\n}\n"),
    ("leanimport reads one level of nested comments", "leanimport/check.go", "depth, j = depth+1, j+2", "depth, j = depth, j+2"),
    ("leanimport ignores an import after the end", "leanimport/check.go", "\tif moreHeader.MatchString(src[i:]) {", "\tif false {"),
    ("leanimport splits an escaped name at its dots", "leanimport/check.go", "case r == '.' && !escaped:", "case r == '.' && (escaped || !escaped):"),
    ("leanimport maps an executable root for importers", "leanimport/lake.go", "\t\t\tif t.kind == \"exe\" {\n\t\t\t\tadd(", "\t\t\tif false {\n\t\t\t\tadd("),
    ("leanimport ignores srcDir", "leanimport/lake.go", "return path.Join(p.repo, p.dir, src)", "return path.Join(p.repo, p.dir, src[:0])"),
    ("leanimport lets A.+ hold A", "leanimport/lake.go", "isPrefix(root, module) && len(root) < len(module)", "isPrefix(root, module)"),
    ("leanimport calls an answer with unexamined packages unique", "leanimport/lake.go", "complete = complete && p.mapping == \"toml\"", "complete = true"),
    ("leanimport follows a .. component", "leanimport/lake.go", " && s != \"..\"", ""),
    ("leanimport hides a target with no file", "leanimport/lake.go", "\t\t\t\tadd(&reasons, \"no-file:\"+name)\n", ""),
    ("a leanimport label calls a cheat fixture source", "leanimport/testdata/mitos/files.tsv", "Plugins/ToyRequire.lean\tcheat", "Plugins/ToyRequire.lean\tsource"),
    ("a leanimport label loses the meta import of a repeated name", "leanimport/testdata/mitos/imports.tsv", "bench-4\tmitos\teval/score/GoImportBench.lean\t-\t77:meta\t82:import\t-\t89:Score.GoImport\tScore|GoImport\n", ""),
    ("a leanimport label calls a meta import ordinary", "leanimport/testdata/headers/imports.tsv", "repeated-2\tcases\trepeated.lean\t-\t22:meta\t", "repeated-2\tcases\trepeated.lean\t-\t-\t"),
    ("a leanimport span counts characters", "leanimport/testdata/headers/imports.tsv", "38:import\t-\t45:Δelta.x₁", "32:import\t-\t39:Δelta.x₁"),
    ("a leanimport label loses one of two providers", "leanimport/testdata/workspace/answers.tsv", "app\tapp-6\tright/Common\tright\tCommon/Both.lean\n", ""),
    ("a leanimport label merges the two Main modules", "leanimport/testdata/mitos/modules.tsv", "run\tmitos-run/mitos-run\tmitos\trun/Main.lean\tMain", "run\tmitos-run/mitos-run\tmitos\tgate/Main.lean\tMain"),
    ("a leanimport label closes the gap of the pinned packages", "leanimport/testdata/mitos/outcomes.tsv", "score\tbench-1\tone\tno", "score\tbench-1\tone\tyes"),
    ("a new pinned import has no label", "leanimport/testdata/mitos/repos/mitos/run/Main.lean", "import MitosRun\n", "import MitosRun\nimport MitosRun.Tables\n"),
    ("leandecl reads one level of nested comments", "leandecl/source.go", "depth, n = depth+1, n+2", "depth, n = depth, n+2"),
    ("leandecl calls the holes of a string text", "leandecl/source.go", "case src[i] == '{' && interpolated:", "case false:"),
    ("leandecl starts a body at the := of a binder", "leandecl/source.go", "if depth == 0 && body", "if body"),
    ("leandecl misses the metadata of an old import", "leandecl/check.go", "\t\t\tif c {\n\t\t\t\twhy", "\t\t\tif c && false {\n\t\t\t\twhy"),
    ("leandecl trusts metadata of another toolchain", "leandecl/check.go", "if e.toolchain != r[6] {", "if false {"),
    ("leandecl reads a proof in an exported artifact", "leandecl/check.go", " && (r[1] == \"type\" || b[8] == \"private\")", ""),
    ("leandecl calls a partial inventory complete", "leandecl/check.go", "if !e.complete {", "if false {"),
    ("leandecl swaps code before the substitution", "leandecl/check.go", "at.at < d.name.at", "at.at >= 0"),
    ("a leandecl label gives a stub use to the implementation", "leandecl/testdata/mitos/uses.tsv", "245:Mitos.Impl.resolve\treference\tresolve-stub", "245:Mitos.Impl.resolve\treference\tresolve"),
    ("a leandecl label calls a proof use a type use", "leandecl/testdata/mitos/uses.tsv", "resolve\tresolve-eq\tproof", "resolve\tresolve-eq\ttype"),
    ("a leandecl label calls a generated obligation a reference", "leandecl/testdata/mitos/uses.tsv", "Mitos.CompleteWrt\tstring:obligation", "Mitos.CompleteWrt\treference"),
    ("a leandecl label calls a comment a reference", "leandecl/testdata/cases/uses.tsv", "42:Demo.Impl.pick\tcomment\t-", "42:Demo.Impl.pick\treference\tpick"),
    ("a leandecl span counts characters", "leandecl/testdata/cases/uses.tsv", "420:pick", "415:pick"),
    ("a leandecl label loses a use of the lemma", "leandecl/testdata/mitos/uses.tsv", "cheats-1\tmitos\tgate/MitosGate/Cheats.lean\t34569:List.mapM_eq_ok_iff_forall₂\treference\tlemma\tmapM-map-ok\tproof\n", ""),
    ("a leandecl label loses an unexamined module", "leandecl/testdata/mitos/unexamined.tsv", "study\tchallenge\tmitos\tcore/Challenge/Resolver.lean\tno-metadata\n", ""),
    ("a leandecl label calls none-found an examined absence", "leandecl/testdata/cases/outcomes.tsv", "stale-othr\tstale\tdemo\tothr-pick\treferences\tnone-found\tpart\tunexamined", "stale-othr\tstale\tdemo\tothr-pick\treferences\tnone-found\tall\t-"),
    ("a leandecl label runs the replaced resolver", "leandecl/testdata/mitos/compiled.tsv", "run\tbuild\tresolve\tindexed\tindexed", "run\tbuild\tresolve\tresolve\t-"),
    ("a leandecl label links a stub to another theorem", "leandecl/testdata/mitos/links.tsv", "stub-sound\tsound", "stub-sound\tcomplete"),
    ("leandecl looks for stale direct imports only", "leandecl/check.go", "out, todo = append(out, m), append(todo, m)", "out = append(out, m)"),
    ("leandecl says that a declaration holds what its helper holds", "leandecl/check.go", "if !l.holds(r[0], r[1], constant) {", "if false {"),
    ("a leandecl label calls a decoy a reference without a dependency", "leandecl/testdata/mitos/uses.tsv", "2436:CompleteWrt\tother\t-", "2436:CompleteWrt\treference\tcomplete-wrt"),
    ("a leandecl label gives a quoted name to another constant", "leandecl/testdata/cases/uses.tsv", "793:Demo.Impl.pick\tquoted\tpick", "793:Demo.Impl.pick\tquoted\tothr-pick"),
    ("a leandecl label runs a constant that the definition does not hold", "leandecl/testdata/mitos/compiled.tsv", "score\tscore\tresolve\tresolve\t-", "score\tscore\tlemma\tlemma\t-"),
    ("a new pinned use has no label", "leandecl/testdata/mitos/repos/mitos/run/MitosRun/Output.lean", "Impl.resolve", "Impl.resolve, Impl.resolve"),
    ("leanimpact keeps one of two providers", "leanimpact/check.go", "for _, p := range to {", "for _, p := range to[:min(1, len(to))] {"),
    ("leanimpact ignores a withdrawal", "leanimpact/check.go", "if slices.Contains(withdraw, o.id) {", "if false {"),
    ("leanimpact ignores a missing repository", "leanimpact/check.go", "return slices.Contains(unpinned, file) || slices.Contains(unpinned, repo)", "return slices.Contains(unpinned, file) || slices.Contains(unpinned[:0], repo)"),
    ("leanimpact hides an unreadable importer", "leanimpact/check.go", "if g.modules[file] != \"\" && slices.Contains(f.unreadable, file) {", "if false {"),
    ("leanimpact stops at direct importers", "leanimpact/check.go", "(p[1] == of || in[p[1]])", "p[1] == of"),
    ("a leanimpact label loses a downstream module", "leanimpact/testdata/mitos/impact.tsv", "score\tbase\tmitos/core/Mitos/Impl/Resolve.lean\tmitos\teval/score/GoEnvBench.lean\tGoEnvBench\t4\tenvbench-2,envbench-4\tno\n", ""),
    ("a leanimpact label loses one of two supports", "leanimpact/testdata/mitos/impact.tsv", "run\tbase\tmitos/core/Mitos/Impl/Resolve.lean\tmitos\trun/MitosRun/Graph.lean\tMitosRun.Graph\t2\tgraph-1,graph-2", "run\tbase\tmitos/core/Mitos/Impl/Resolve.lean\tmitos\trun/MitosRun/Graph.lean\tMitosRun.Graph\t2\tgraph-2"),
    ("a leanimpact label takes the longer route", "leanimpact/testdata/mitos/impact.tsv", "run\tbase\tmitos/core/Mitos/Impl/Resolve.lean\tmitos\trun/MitosRun/Graph.lean\tMitosRun.Graph\t2", "run\tbase\tmitos/core/Mitos/Impl/Resolve.lean\tmitos\trun/MitosRun/Graph.lean\tMitosRun.Graph\t4"),
    ("a leanimpact cycle supports itself", "leanimpact/testdata/workspace/impact.tsv", "app\tloop-last\tleft/Left/Base.lean\tleft\tLeft/One.lean\tLeft.One\t1\tone-1\tyes\n", "app\tloop-last\tleft/Left/Base.lean\tleft\tLeft/One.lean\tLeft.One\t1\tone-1\tyes\napp\tloop-last\tleft/Left/Base.lean\tapp\tLoop/A.lean\tLoop.A\t2\tloopa-1\tyes\napp\tloop-last\tleft/Left/Base.lean\tapp\tLoop/B.lean\tLoop.B\t1\tloopb-1\tyes\napp\tloop-last\tleft/Left/Base.lean\tapp\tLoop/C.lean\tLoop.C\t3\tloopc-1\tyes\napp\tloop-last\tleft/Left/Base.lean\tapp\tLoop/Entry.lean\tLoop.Entry\t3\tentry-1\tyes\n"),
    ("a leanimpact label puts the subject in its own impact", "leanimpact/testdata/workspace/impact.tsv", "app\tbase\tleft/Left/Base.lean\tleft\tLeft/One.lean", "app\tbase\tleft/Left/Base.lean\tleft\tLeft/Base.lean"),
    ("a leanimpact label calls an ambiguous step sure", "leanimpact/testdata/workspace/impact.tsv", "wild\tbase\tleft/Left/Base.lean\twild\tWild/After.lean\tWild.After\t3\tafter-1\tno", "wild\tbase\tleft/Left/Base.lean\twild\tWild/After.lean\tWild.After\t3\tafter-1\tyes"),
    ("a leanimpact label hides the missing pins", "leanimpact/testdata/workspace/coverage.tsv", "app\tno-right\tpartial\tunexamined:right", "app\tno-right\tcomplete\t-"),
    ("a leanimpact label calls an unpinned subject unaffected", "leanimpact/testdata/workspace/outcomes.tsv", "app\tno-base\timpact\tleft/Left/Base.lean\t-\tunknown", "app\tno-base\timpact\tleft/Left/Base.lean\t-\tnone"),
    ("a leanimpact label loses an alternative path", "leanimpact/testdata/mitos/paths.tsv", "run\tbase\tbatteries/Batteries/Data/List/Lemmas.lean\tmitos/run/MitosRun/Tables.lean\ttables-4,table-1,listbasic-1\n", ""),
    ("a leanimpact bound hides that it cut a path", "leanimpact/testdata/mitos/bounds.tsv", "\t3\t3\tyes", "\t3\t3\tno"),
    ("a leanimpact label loses a repository", "leanimpact/testdata/workspace/repositories.tsv", "solo\tbase\tleft\tsolo\n", ""),
    ("a leanimpact span moves", "leanimpact/testdata/mitos/imports.tsv", "138:MitosTable", "137:MitosTable"),
    ("leanimpact counts only the pinned providers", "leanimpact/check.go", "\t\t\t\tif importable {\n", "\t\t\t\tif importable && !gone(file) {\n"),
    ("leanimpact lets an executable root provide an import", "leanimpact/check.go", 'importable || t[3] == "lib"', "true"),
    ("the leanimpact case of the isolated root vanishes", "leanimpact/testdata/workspace/outcomes.tsv", "app\tbase\timpact\tapp/App/Alone.lean\t-\tnone\n", ""),
    ("a leanimpact label calls agreeing providers sure", "leanimpact/testdata/workspace/impact.tsv", "Wild.UseTwin\t2\tusetwin-1\tno", "Wild.UseTwin\t2\tusetwin-1\tyes"),
    ("a leanimpact context vanishes", "leanimpact/testdata/workspace/contexts.tsv", "app\tapp\t.\tall\n", ""),
    ("deploybinding drops the second item", "deploybinding.lean", "(← split rest).mapM", "((← split rest).take 1).mapM"),
    ("deploybinding takes the service of the first item", "deploybinding.lean", "(\"key\", i.key), (\"service\", v)]", "(\"key\", i.key), (\"service\", (is.findSome? fun i => match i.rest with | .service v => some v | _ => none).getD v)]"),
    ("deploybinding hides an item gap", "deploybinding.lean", "let os ← answer src", "let os := (← answer src).filter fun o => o.fields.map (·.1) ≠ [\"environment\", \"workload\", \"key\", \"at\"]"),
    ("deploybinding hides an entry gap", "deploybinding.lean", "    return entryGaps h", "    return []"),
    ("a file gap of deploybinding needs only one word", "deploybinding.lean", "| some n, some _ =>", "| some n, _ =>"),
    ("deploybinding accepts a carriage return", "deploybinding.lean", "(0x0b ≤ n && n ≤ 0x1f)", "(0x0b ≤ n && n ≤ 0x1f && n ≠ 0x0d)"),
    ("deploybinding ignores a word in a deeper line", "deploybinding.lean", "if h.body.any fun l => holds", "if (h.body.filter (!startsBlank ·)).any fun l => holds"),
    ("deploybinding reads the first line of a longer service", "deploybinding.lean", "      | [], some value =>", "      | _, some value =>"),
    ("deploybinding accepts any line in an item", "deploybinding.lean", "(plainKey l).isNone || ", ""),
    ("deploybinding accepts text after a closing quote", "deploybinding.lean", "cs.getLast? = some q && safe cs.dropLast", "cs.contains q"),
    ("deploybinding ignores a second name", "deploybinding.lean", " || (!deeper l && plainKey l = some \"name\")", ""),
    ("deploybinding skips a line of tabs", "deploybinding.lean", "(l.chars.dropWhile (· = ' ')).head?.all (· = '#')", "(l.chars.dropWhile blank).head?.all (· = '#')"),
    ("deploybinding accepts a template", "deploybinding.lean", " && (src.splitOn \"{{\").length = 1", ""),
    ("deploybinding trusts the lines alone", "deploybinding.lean", "    unless agrees h b (← nodes) do throw \"its nodes hold other texts than its lines\"\n", ""),
    ("a new import has no leanimpact label", "leanimpact/testdata/workspace/repos/app/App/Alone.lean", "def alone := 0", "import Left.Base\ndef alone := 0"),
]

env = dict(os.environ, GOTOOLCHAIN="local", GOWORK="off", GOENV="off", GOFLAGS="", GOPROXY="off", CGO_ENABLED="0",
           MITOS_ROOT=str(src.resolve().parents[1]))
# Each thread has its own tree. Only the tree is reused, never a test result.
JOBS = 4
worker = threading.local()


def snapshot(root):
    """Keep names, modes and exact bytes, including empty directories. Never follow a link."""
    files = {}
    for path in root.iterdir():
        info = path.lstat()
        if stat.S_ISDIR(info.st_mode):
            data = snapshot(path)
        elif stat.S_ISREG(info.st_mode) and info.st_nlink == 1:
            data = path.read_bytes()
        else:
            raise ValueError(f"unexpected oracle input: {path}")
        files[path.name] = (info.st_mode, data)
    return files


def run(i, mutant):
    name, file, old, new = mutant
    if not hasattr(worker, "tree"):
        worker.tree = shutil.copytree(src, work / str(i))
    directory = worker.tree
    # An exception must never hand this tree to the next case.
    del worker.tree
    p = directory / file
    text = p.read_text()
    assert text.count(old) == 1, (name, old)
    p.write_text(text.replace(old, new))
    package = "./" + file.split("/")[0] if "/" in file else "."
    # One failing test catches the mutant, so -failfast skips only tests that cannot change the verdict.
    # Each subtest of a Lean oracle starts Lean. A mutant runs those of its own files only, so one of the
    # shared Go files must fail another test, but for a rule of expected.go that only LeanImport's rows use.
    leans = {
        "GhaUses": ["ghauses.lean", "ghauses.go"],
        "DeployBinding": ["deploybinding.lean", "deploybinding.go", "ghauses.go"],
        "LeanImport": ["leanheader.lean", "leanheader.go"],
    }
    own = [m for m, files in leans.items() if file in files] or (["LeanImport"] if "lean.header" in old else [])
    skip = ["-skip", "/^(" + "|".join(m for m in leans if m not in own) + ")$"]
    r = subprocess.run(["go", "test", "-count=1", "-failfast", *skip, package], cwd=directory, env=env, capture_output=True, text=True)
    # Replace the modified file from the source, then check the whole input before reuse.
    p.unlink()
    shutil.copy2(src / file, p)
    if snapshot(directory) != original:
        raise RuntimeError(f"{name} left a changed oracle tree")
    worker.tree = directory
    # A mutant that does not build, or fails the vet that go test runs first, plants no bug for a test
    # to catch, so it is broken and not caught.
    if r.returncode != 0 and re.search(r"^FAIL\t\S+ \[(build|setup) failed\]$", r.stdout, re.MULTILINE):
        return "broken", r.stdout + r.stderr
    return ("caught" if r.returncode != 0 else "missed"), r.stdout


if work.exists():
    shutil.rmtree(work)
work.mkdir(parents=True)
original = snapshot(src)
try:
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        results = list(pool.map(run, range(len(mutants)), mutants))
finally:
    shutil.rmtree(work)
counts = {"caught": 0, "missed": 0, "broken": 0}
for (name, _, _, _), (verdict, out) in zip(mutants, results):
    counts[verdict] += 1
    if verdict == "broken":
        print(f"BROKEN: {name} does not build or fails go vet:\n{out}")
    else:
        print(f"{'caught' if verdict == 'caught' else 'MISSED'}: {name}")
print(f"{counts['caught']} of {len(mutants)} mutants caught, {counts['broken']} broken")
sys.exit(0 if counts["caught"] == len(mutants) else 1)
