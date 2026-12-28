package main

import (
	"go/ast"
	"go/token"
	"strconv"
)

func goImport(file string) ([]Observation, error) {
	f, err := parseGo(file)
	if err != nil {
		return nil, err
	}
	observations, _, err := importsIn(f)
	return observations, err
}

// importsIn also gives the first byte of each path's literal.
func importsIn(f *ast.File) (observations []Observation, at []token.Pos, _ error) {
	for _, spec := range f.Imports {
		path, err := strconv.Unquote(spec.Path.Value)
		if err != nil {
			return nil, nil, err
		}
		var fields []Field
		if spec.Name != nil {
			fields = append(fields, Field{"alias", spec.Name.Name})
		}
		fields = append(fields, Field{"package", path})
		observations = append(observations, Observation{"go.import", fields})
		at = append(at, spec.Path.Pos())
	}
	return observations, at, nil
}
