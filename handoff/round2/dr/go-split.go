// go-split <folder> <table> <out>: move each declaration of a Go package, with its comments, to the file that the table names.
package main

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"golang.org/x/tools/imports"
)

func main() {
	table, err := os.ReadFile(os.Args[2])
	if err != nil {
		panic(err)
	}
	to, used, order := map[string]string{}, map[string]bool{}, []string{}
	for _, l := range strings.Split(strings.TrimSpace(string(table)), "\n") {
		fs := strings.Fields(l)
		order = append(order, fs[0])
		for _, n := range fs[1:] {
			to[n] = fs[0]
		}
	}
	texts, all, doc := map[string][]string{}, map[string]bool{}, ""
	files, _ := filepath.Glob(filepath.Join(os.Args[1], "*.go"))
	for _, name := range files {
		src, _ := os.ReadFile(name)
		fset := token.NewFileSet()
		f, err := parser.ParseFile(fset, name, src, parser.ParseComments)
		if err != nil {
			panic(err)
		}
		at := func(p token.Pos) int { return fset.Position(p).Offset }
		start := at(f.Name.End())
		if f.Doc != nil {
			doc += string(src[at(f.Doc.Pos()):at(f.Doc.End())]) + "\n"
		}
		for _, i := range f.Imports { // each file starts with all of them, and Process takes out what it does not use
			all[string(src[at(i.Pos()):at(i.End())])] = true
		}
		for _, d := range f.Decls {
			g, isGen := d.(*ast.GenDecl)
			if isGen && g.Tok == token.IMPORT {
				start = at(d.End())
				continue
			}
			key := ""
			switch d := d.(type) {
			case *ast.FuncDecl:
				key = d.Name.Name
				if d.Recv != nil {
					t := d.Recv.List[0].Type
					if s, ok := t.(*ast.StarExpr); ok {
						t = s.X
					}
					key = t.(*ast.Ident).Name + "." + key
				}
			case *ast.GenDecl:
				switch s := d.Specs[0].(type) {
				case *ast.TypeSpec:
					key = s.Name.Name
				case *ast.ValueSpec:
					key = s.Names[0].Name
				}
			}
			if to[key] == "" {
				panic("no file for " + key)
			}
			used[key] = true
			texts[to[key]] = append(texts[to[key]], strings.TrimSpace(string(src[start:at(d.End())])))
			start = at(d.End())
		}
	}
	for n := range to {
		if !used[n] {
			fmt.Println("not found:", n)
		}
	}
	head := "package main\n\nimport (\n" + strings.Join(slices.Sorted(maps.Keys(all)), "\n") + "\n)\n\n"
	for _, f := range slices.Compact(order) {
		if f != "main.go" {
			doc = ""
		}
		out, err := imports.Process(f, []byte(doc+head+strings.Join(texts[f], "\n\n")+"\n"), nil)
		if err != nil {
			panic(err)
		}
		if err := os.WriteFile(filepath.Join(os.Args[3], f), out, 0o644); err != nil {
			panic(err)
		}
	}
}
