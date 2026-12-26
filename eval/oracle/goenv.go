package main

import (
	"go/ast"
	"go/token"
	"strconv"
)

var envReaders = map[string]bool{"Getenv": true, "LookupEnv": true}

type osImport struct {
	names map[string]bool
	dot   bool
}

func goEnv(file string) ([]Observation, error) {
	f, err := parseGo(file)
	if err != nil {
		return nil, err
	}
	observations, _, err := envReadsIn(f)
	return observations, err
}

// envReadsIn also gives the first byte of each key's literal.
func envReadsIn(f *ast.File) (observations []Observation, at []token.Pos, err error) {
	imp := osImportOf(f)
	ast.Inspect(f, func(n ast.Node) bool {
		call, ok := n.(*ast.CallExpr)
		if !ok || len(call.Args) != 1 || !imp.reads(ast.Unparen(call.Fun)) {
			return true
		}
		lit, ok := ast.Unparen(call.Args[0]).(*ast.BasicLit)
		if !ok || lit.Kind != token.STRING {
			return true
		}
		key, unquoteErr := strconv.Unquote(lit.Value)
		if unquoteErr != nil {
			err = unquoteErr
			return false
		}
		observations = append(observations, Observation{"go.env-read", []Field{{"key", key}}})
		at = append(at, lit.Pos())
		return true
	})
	return observations, at, err
}

func osImportOf(f *ast.File) osImport {
	imp := osImport{names: map[string]bool{}}
	for _, spec := range f.Imports {
		if path, _ := strconv.Unquote(spec.Path.Value); path != "os" {
			continue
		}
		switch {
		case spec.Name == nil:
			imp.names["os"] = true
		case spec.Name.Name == ".":
			imp.dot = true
		case spec.Name.Name != "_":
			imp.names[spec.Name.Name] = true
		}
	}
	return imp
}

func (imp osImport) reads(fun ast.Expr) bool {
	switch fun := fun.(type) {
	case *ast.SelectorExpr:
		x, ok := fun.X.(*ast.Ident)
		return ok && !declaredInFile(x) && imp.names[x.Name] && envReaders[fun.Sel.Name]
	case *ast.Ident:
		return imp.dot && !declaredInFile(fun) && envReaders[fun.Name]
	}
	return false
}

func declaredInFile(id *ast.Ident) bool {
	return id.Obj != nil
}
