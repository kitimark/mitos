package main

import (
	"go/ast"
	"go/types"
)

func goGrpcClient(file string) ([]Observation, error) {
	s, err := scopeGo(file)
	if err != nil {
		return nil, err
	}
	var observations []Observation
	ast.Inspect(s.file, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.CallExpr:
			observations = append(observations, rawCall(n)...)
			if name, _ := s.callee(n); between(name, "New", "Client") && len(n.Args) == 1 {
				observations = append(observations, s.client(n, name)...)
			}
		case *ast.SelectorExpr:
			if between(n.Sel.Name, "New", "Client") && !s.called(n) {
				observations = append(observations, clientGap(n.Sel.Name))
			}
		}
		return true
	})
	return observations, nil
}

func clientGap(constructor string) Observation {
	return Observation{"grpc.client-gap", []Field{{"constructor", constructor}}}
}

// client reads what a file does with the client that a call of the constructor gives.
func (s *scopedFile) client(call *ast.CallExpr, constructor string) []Observation {
	gap := []Observation{clientGap(constructor)}
	fun, ok := call.Fun.(*ast.SelectorExpr)
	if !ok {
		return gap
	}
	pkg, ok := s.imported(fun.X)
	if !ok {
		return gap
	}
	if method := s.calledMethod(call); method != "" {
		return []Observation{{"grpc.client-call", []Field{
			{"package", pkg}, {"constructor", constructor}, {"method", method},
		}}}
	}
	set, ok := s.around[call].(*ast.AssignStmt)
	if !ok {
		return gap
	}
	x := s.declared(set)
	if x == nil || len(s.changes(x)) > 0 {
		return gap
	}
	var calls []Observation
	others := false
	for _, id := range s.uses[types.Object(x)] {
		method := s.calledMethod(id)
		if method == "" {
			others = true
			continue
		}
		calls = append(calls, Observation{"grpc.client-call", []Field{
			{"client", x.Name()}, {"package", pkg}, {"constructor", constructor}, {"receiver", id.Name}, {"method", method},
		}})
	}
	if others || len(calls) == 0 {
		calls = append(calls, gap...)
	}
	return calls
}

// calledMethod gives M when x stands in a call x.M(...), and "" for another use of x.
func (s *scopedFile) calledMethod(x ast.Expr) string {
	sel, ok := s.around[x].(*ast.SelectorExpr)
	if !ok || sel.X != x || !s.called(sel) {
		return ""
	}
	return sel.Sel.Name
}

// rawCalls holds the methods of a gRPC connection, with their number of arguments before the options.
var rawCalls = map[string]int{"Invoke": 4, "NewStream": 3}

func rawCall(call *ast.CallExpr) []Observation {
	fun, ok := call.Fun.(*ast.SelectorExpr)
	if !ok {
		return nil
	}
	if least, ok := rawCalls[fun.Sel.Name]; !ok || len(call.Args) < least {
		return nil
	}
	var fields []Field
	switch x := fun.X.(type) {
	case *ast.Ident:
		fields = append(fields, Field{"receiver", x.Name})
	case *ast.SelectorExpr:
		fields = append(fields, Field{"receiver", x.Sel.Name})
	}
	return []Observation{{"grpc.raw-call", append(fields, Field{"call", fun.Sel.Name})}}
}
