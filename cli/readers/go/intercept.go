package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/packages"
)

// What gRPC runs around a call, besides the handler of the server: interceptors and stats handlers.
//
// A server gets them as options, and runs them for each operation that is registered on it. So they serve these operations too. Which server that is
// is not followed. The option and the registration have to be in packages that one package can have both, such as a `main`.
//
// A client gets them when it connects. The generated method that sends an operation leads to them, if one package can have both that one and the one that connects.
//
// An interceptor gets the handler, and gRPC gives it the one of the operation that is called. So who comes to an interceptor from an operation
// does not go on to the handlers of all others: an interceptor `takes` this parameter (see `handlerOf`).

// The options of gRPC, with the kind of operation that they are for.
var (
	forServer = map[string]string{"UnaryInterceptor": "unary", "ChainUnaryInterceptor": "unary", "StreamInterceptor": "stream", "ChainStreamInterceptor": "stream", "StatsHandler": "", "InTapHandle": ""}
	forClient = map[string]string{"WithUnaryInterceptor": "unary", "WithChainUnaryInterceptor": "unary", "WithStreamInterceptor": "stream", "WithChainStreamInterceptor": "stream", "WithStatsHandler": ""}
)

// option is a place that gives something to gRPC that runs around calls.
type option struct {
	pkg    *packages.Package
	kind   string // empty for both
	client bool
	runs   []*spot       // functions
	calls  []*types.Func // methods
}

// sending is a function that sends an operation.
type sending struct {
	pkg    *packages.Package
	from   string
	stream bool
	at     token.Pos
}

// registering is a service that somebody registers.
type registering struct {
	pkg *packages.Package
	s   *service
}

func (v *values) option(f *types.Func, c *ast.CallExpr) {
	if f.Pkg() == nil || f.Pkg().Path() != grpc || f.Signature().Recv() != nil {
		return
	}
	kind, server := forServer[f.Name()]
	client := false
	if !server {
		if kind, client = forClient[f.Name()]; !client {
			return
		}
	}
	o := option{pkg: v.pkg, kind: kind, client: client}
	for _, a := range c.Args {
		o.runs = append(o.runs, v.of(a)...)
		it, ok := f.Signature().Params().At(0).Type().Underlying().(*types.Interface)
		if !ok {
			continue
		}
		set := types.NewMethodSet(v.typeOf(a))
		for m := range it.Methods() {
			if s := set.Lookup(m.Pkg(), m.Name()); s != nil {
				o.calls = append(o.calls, s.Obj().(*types.Func).Origin())
				if types.IsInterface(receiverType(s.Obj().(*types.Func))) {
					v.r.dynamic[s.Obj().(*types.Func).Origin()] = true
				}
			}
		}
	}
	v.options = append(v.options, o)
}

// aroundCalls gives each link from a call of gRPC to what runs around it. `keep` prints what a function without a name does.
func (v *values) aroundCalls(keep func(*spot)) {
	if len(v.options) == 0 {
		return
	}
	// What each package has that no other one imports. Such a package can join any two of these: it is a program, or a library as a whole.
	below := map[*packages.Package]bool{}
	for _, p := range v.r.pkgs {
		for _, q := range p.Imports {
			below[q] = true
		}
	}
	var wholes []map[*packages.Package]bool
	for _, p := range v.r.pkgs {
		if !below[p] {
			whole := map[*packages.Package]bool{}
			packages.Visit([]*packages.Package{p}, nil, func(x *packages.Package) { whole[x] = true })
			wholes = append(wholes, whole)
		}
	}
	type pair [2]*packages.Package
	known := map[pair]bool{}
	joined := func(p, q *packages.Package) bool {
		is, ok := known[pair{p, q}]
		if !ok {
			is = slices.ContainsFunc(wholes, func(w map[*packages.Package]bool) bool { return w[p] && w[q] })
			known[pair{p, q}] = is
		}
		return is
	}
	for _, o := range v.options {
		runs := map[string]token.Pos{}
		for _, s := range o.runs {
			for f := range s.has {
				if f.name != "" && f.unknown == "" && (f.fn == nil || !v.outer(f.fn)) {
					keep(f)
					if runs[f.name] = token.NoPos; f.fn != nil {
						runs[f.name] = f.fn.Pos()
					} else if f.lit != nil {
						runs[f.name] = f.lit.Pos()
					}
				}
			}
		}
		for _, m := range o.calls {
			// One of a library, or an interface that nothing here fits, leads nowhere.
			if v.outer(m) && !v.r.led[m] {
				continue
			}
			runs[v.r.name(m)] = m.Pos()
		}
		for name, at := range runs {
			if o.client {
				for _, s := range v.r.sendings {
					if (o.kind == "" || (o.kind == "stream") == s.stream) && joined(o.pkg, s.pkg) && s.from != name {
						v.r.emit(line{Rel: "uses", From: s.from, To: name, At: v.r.at(at)})
					}
				}
				continue
			}
			for _, g := range v.r.registerings {
				if g.s.handler == nil || !joined(o.pkg, g.pkg) {
					continue
				}
				for op := range g.s.ops {
					if o.kind == "" || (o.kind == "stream") == g.s.streams[op] {
						v.r.emit(line{Rel: "serves", From: name, To: op, At: v.r.at(at)})
					}
				}
			}
		}
	}
}

// handlerOf says that a type is the rest of a call, which gRPC gives to an interceptor.
func handlerOf(t types.Type) bool {
	return isType(t, grpc, "UnaryHandler") || isType(t, grpc, "StreamHandler") || isType(t, grpc, "UnaryInvoker") || isType(t, grpc, "Streamer")
}
