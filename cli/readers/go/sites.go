package main

import (
	"go/ast"
	"go/types"
	"strings"
)

// calls looks at each call that does not name its function. If that can be one that an extension asked for, or one that
// sends with gRPC, the call is where the arguments are.
func (v *values) calls() {
	kept := map[string]bool{}
	for l := range v.r.kept {
		kept[v.r.lits[l].name] = true
	}
	for _, s := range v.sites {
		by := []string{}
		for i, b := range s.by {
			if i == 0 || kept[b] {
				by = append(by, b)
			}
		}
		done := map[string]bool{}
		var call func(f *spot, fn *types.Func, seen map[*types.Func]bool)
		call = func(f *spot, fn *types.Func, seen map[*types.Func]bool) {
			if fn == nil || seen[fn] {
				return
			}
			seen[fn] = true
			for _, i := range v.impls[fn] {
				call(f, i, seen)
			}
			args, known := v.arguments(s, f)
			if n := v.r.name(fn); v.r.wanted(n) && !done[n] && !(s.call != nil && function(s.info, s.call.Fun) == fn) {
				done[n] = true
				if !known {
					args = nil
				}
				for _, b := range by {
					v.r.call(s.info, b, fn, s.at, args)
				}
			}
			if i, ok := methodArg[fn.Name()]; ok && fn.Pkg() != nil && fn.Pkg().Path() == grpc && (s.call == nil || function(s.info, s.call.Fun) == nil) && !done["sends"] {
				done["sends"] = true
				op := ""
				if known && i < len(args) {
					op, _ = text(s.info, args[i])
				}
				for _, b := range by {
					if op != "" {
						v.r.emit(line{Rel: "sends", From: b, To: strings.TrimPrefix(op, "/"), At: v.r.at(s.at)})
					} else {
						v.r.hole("sends", b, "", v.r.at(s.at)+" sends an operation whose name is computed")
					}
				}
			}
		}
		for _, p := range s.fun {
			for f := range p.has {
				if f.unknown == "" {
					call(f, f.fn, map[*types.Func]bool{})
					continue
				}
				why := v.r.at(s.at) + " calls a function that is not known"
				for _, w := range v.r.wants {
					if v.r.storedWanted(w) {
						v.r.lostCall(w, why)
					}
				}
				if s.sig != nil && s.sig.Variadic() && isType(s.sig.Params().At(s.sig.Params().Len()-1).Type().Underlying().(*types.Slice).Elem(), grpc, "CallOption") {
					for _, b := range by {
						v.r.hole("sends", b, "", why)
					}
				}
			}
		}
	}
}

// arguments gives those of a call of f, without the receiver. It is false if the call does not write each of them.
func (v *values) arguments(s *site, f *spot) ([]ast.Expr, bool) {
	if s.call == nil || s.call.Ellipsis.IsValid() {
		return nil, false
	}
	args := s.call.Args
	if len(args) == 1 {
		if _, ok := s.info.TypeOf(args[0]).(*types.Tuple); ok {
			return nil, false
		}
	}
	if f.expr {
		if len(args) == 0 {
			return nil, false
		}
		args = args[1:]
	}
	return args, true
}
