package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"os"
	"os/exec"
	"strings"

	"golang.org/x/tools/go/packages"
)

const (
	connect  = "connectrpc.com/connect"
	connect2 = "connectrpc.com/connect/v2"
	grpc     = "google.golang.org/grpc"
)

type set = map[string]bool
type pkgDirs = map[string]string
type service struct{}

func pathOf(p *types.Package) string {
	if p == nil {
		return ""
	}
	return p.Path()
}
func missing(p *packages.Package) bool { return p.Name == "" && p.Dir == "" }
func usesConnect(p *packages.Package) bool {
	return p.Imports[connect] != nil || p.Imports[connect2] != nil
}
func (r *reader) forTests(string, token.Pos)                                   {}
func (r *reader) call(*types.Info, string, *types.Func, token.Pos, []ast.Expr) {}

var methodArg = map[string]int{"Invoke": 1, "NewStream": 2, "NewClientStream": 3}

func sender(f *types.Func) (int, bool) {
	i, ok := methodArg[f.Name()]
	if !ok || f.Pkg() != nil && f.Pkg().Path() == grpc {
		return i, ok
	}
	ps := f.Signature().Params()
	if !f.Signature().Variadic() || i >= ps.Len()-1 || !isText(ps.At(i).Type()) {
		return 0, false
	}
	return i, isType(ps.At(ps.Len()-1).Type().Underlying().(*types.Slice).Elem(), grpc, "CallOption")
}
func handsOn(info *types.Info, owner types.Object, name ast.Expr) bool {
	f, ok := owner.(*types.Func)
	if !ok {
		return false
	}
	i, ok := sender(f)
	id, isName := ast.Unparen(name).(*ast.Ident)
	return ok && isName && i < f.Signature().Params().Len() && info.Uses[id] == f.Signature().Params().At(i)
}
func isDesc(t types.Type) bool {
	n := named(t)
	return n != nil && n.Obj().Name() == "ServiceDesc" && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == grpc
}

func goEnv(dir string, names ...string) ([]string, error) {
	cmd := exec.Command("go", append([]string{"-C", dir, "env"}, names...)...)
	cmd.Env = append(os.Environ(), "GOTOOLCHAIN=local")
	out, err := cmd.Output()
	return strings.Split(string(out), "\n"), err
}
