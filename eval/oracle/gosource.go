package main

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"runtime"
)

func parseGo(file string) (*ast.File, error) {
	src, err := os.ReadFile(file)
	if err != nil {
		return nil, err
	}
	f, err := parser.ParseFile(token.NewFileSet(), "case", src, 0)
	if err != nil {
		return nil, fmt.Errorf("go/parser refuses it: %w", err)
	}
	return f, nil
}

func goTool() (string, error) {
	return runtime.Version(), nil
}
