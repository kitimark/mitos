package main

import (
	"go/ast"
	"go/parser"
	"go/token"
	"io/fs"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
)

// lookers are packages that find a function by a name which nobody has to write.
var lookers = []string{"reflect", "text/template", "html/template", "net/rpc", "plugin"}

// moduleWords are the last parts of the names that a module which Go does not load can lead to.
type moduleWords struct {
	// each word of its text, with the fields of each type that is a word, since `T{1, 2}` sets them without their names, and what runs before `main`
	text set
	// and the methods that its types can have, since a type has those of one that it embeds and writes only the name of that one
	methods set
	// and the methods of each type that is a word, if something of the repository can register a server
	serving set
}

// wordsOf reads the text of such a module, or gives nil if it can use what its text does not have: it looks for a name while it runs, it has code in C, or
// a file of it cannot be read. `ask` notes each folder that it looks through, with the files in it.
func (r *reader) wordsOf(dir string, ask func(folder string)) *moduleWords {
	words, made := set{"init": true}, []string{}                                               // the types that it makes
	has, fields, embeds := map[string][]string{}, map[string][]string{}, map[string][]string{} // by the word of the type, whatever its package is
	serves := false
	err := filepath.WalkDir(r.root, func(p string, e fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if e.IsDir() {
			if n := e.Name(); p != r.root && (n == "testdata" || n == "vendor" || n == "node_modules" || n[0] == '.' || n[0] == '_') {
				return filepath.SkipDir
			}
			ask(p)
			return nil
		}
		own := r.moduleAt(filepath.Dir(p)) == filepath.Join(r.root, dir)
		if filepath.Ext(p) != ".go" && !(own && slices.Contains(built, filepath.Ext(p))) {
			return nil
		}
		text, err := os.ReadFile(p)
		if err != nil {
			return err
		}
		if own {
			for _, w := range word.FindAll(text, -1) {
				words[string(w)] = true
			}
		}
		if filepath.Ext(p) != ".go" {
			return nil
		}
		f, err := parser.ParseFile(token.NewFileSet(), p, text, parser.SkipObjectResolution)
		if f != nil {
			serves = serves || slices.ContainsFunc(f.Imports, func(i *ast.ImportSpec) bool {
				return slices.Contains([]string{grpc, connect, connect2}, strings.Trim(i.Path.Value, "\"`"))
			})
		}
		if own && (err != nil || slices.ContainsFunc(f.Imports, func(i *ast.ImportSpec) bool {
			name := strings.Trim(i.Path.Value, "\"`")
			return name == "C" || slices.Contains(lookers, name)
		})) {
			return fs.ErrInvalid
		}
		if f == nil {
			return nil
		}
		for _, d := range f.Decls {
			if m, ok := d.(*ast.FuncDecl); ok && m.Recv != nil && len(m.Recv.List) == 1 {
				t := typeWord(m.Recv.List[0].Type)
				has[t] = append(has[t], m.Name.Name)
			}
		}
		ast.Inspect(f, func(n ast.Node) bool {
			t, ok := n.(*ast.TypeSpec)
			if !ok {
				return true
			}
			name := t.Name.Name
			if own {
				made = append(made, name)
			}
			list, named := []*ast.Field{{Type: t.Type}}, fields // `type T = U` and `type T U`
			switch x := t.Type.(type) {
			case *ast.StructType:
				list = x.Fields.List
			case *ast.InterfaceType:
				list, named = x.Methods.List, has
			}
			for _, f := range list {
				for _, m := range f.Names {
					named[name] = append(named[name], m.Name)
				}
				if u := typeWord(f.Type); len(f.Names) == 0 && u != "" {
					embeds[name] = append(embeds[name], u)
				}
			}
			return true
		})
		return nil
	})
	if err != nil {
		return nil
	}
	for t := range maps.Clone(words) {
		for _, f := range fields[t] {
			words[f] = true
		}
	}
	// with gives the words and the methods of these types and of those that they embed.
	with := func(types []string) set {
		all, seen := maps.Clone(words), set{}
		for len(types) > 0 {
			t := types[0]
			if types = types[1:]; seen[t] {
				continue
			}
			seen[t] = true
			for _, m := range has[t] {
				all[m] = true
			}
			types = append(types, embeds[t]...)
		}
		return all
	}
	w := &moduleWords{text: words, methods: with(made), serving: set{}}
	if serves {
		w.serving = with(slices.Collect(maps.Keys(words)))
	}
	return w
}

// moduleAt gives the folder of the module that a folder is in.
func (r *reader) moduleAt(folder string) string {
	for d := folder; ; d = filepath.Dir(d) {
		if _, err := os.Stat(filepath.Join(d, "go.mod")); err == nil || d == r.root || d == filepath.Dir(d) {
			return d
		}
	}
}

// typeWord gives `T` for `*pkg.T[int]`.
func typeWord(e ast.Expr) string {
	for {
		switch x := e.(type) {
		case *ast.StarExpr:
			e = x.X
		case *ast.ParenExpr:
			e = x.X
		case *ast.IndexExpr:
			e = x.X
		case *ast.IndexListExpr:
			e = x.X
		case *ast.SelectorExpr:
			return x.Sel.Name
		case *ast.Ident:
			return x.Name
		default:
			return ""
		}
	}
}
