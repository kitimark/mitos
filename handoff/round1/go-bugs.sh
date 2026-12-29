#!/bin/bash
# Each case is a small Go module and one question whose answer is COMPLETE and lacks something true.
# usage: go-bugs.sh <mitos>
set -e
mitos=$1; top=$(mktemp -d); trap 'rm -rf "$top"' EXIT
case_() { # name, what is lacking, question…; the code of package v is on stdin
  local name=$1 lacks=$2; shift 2
  local d=$top/$name; mkdir -p "$d/v" "$d/grpc"; cat > "$d/v/v.go"
  printf 'module example.test/m\ngo 1.26\nrequire google.golang.org/grpc v1.0.0\nreplace google.golang.org/grpc => ./grpc\n' > "$d/go.mod"
  printf 'module google.golang.org/grpc\ngo 1.25\n' > "$d/grpc/go.mod"
  cat > "$d/grpc/grpc.go" <<'G'
package grpc
type CallOption interface{}
type MethodDesc struct { MethodName string; Handler func(srv any) }
type ServiceDesc struct { ServiceName string; HandlerType any; Methods []MethodDesc }
type ServiceRegistrar interface { RegisterService(d *ServiceDesc, impl any) }
type Server struct{}
func (s *Server) RegisterService(d *ServiceDesc, impl any) {}
type ClientConn struct{}
func (c *ClientConn) Invoke(ctx any, method string, args, reply any, o ...CallOption) error { return nil }
G
  (cd "$d"; go vet ./v; git init -q; git add -A; git -c user.name=t -c user.email=t@e.invalid commit -qm x
   out=$("$mitos" ask "$@" --use grpc 2>&1) || true
   first=$(head -1 <<<"$out" | cut -c1-40)
   if grep -q "^COMPLETE" <<<"$out" && ! grep -q "$lacks" <<<"$out"; then echo "WRONG  $name: ask $*: COMPLETE without $lacks"; else echo "right  $name: $first"; fi)
}
P='package v
import "google.golang.org/grpc"
type S interface { Check() }
func h(srv any) { srv.(S).Check() }
type T struct{}
func (T) Check() {}
func Send(c *grpc.ClientConn) { c.Invoke(nil, "/m.S/Check", nil, nil) }
'
D='var D = grpc.ServiceDesc{ServiceName: "m.S", HandlerType: (*S)(nil), Methods: []grpc.MethodDesc{{MethodName: "Check", Handler: h}}}
func Reg(s grpc.ServiceRegistrar, x S) { s.RegisterService(&D, x) }
'
case_ register-through-interface T.Check m.S/Check <<<"$P$D"'type App interface { Register(S) }
type app struct { s *grpc.Server }
func (a app) Register(x S) { Reg(a.s, x) }
func Start(a App) { a.Register(T{}) }
func main() { Start(app{}) }'
case_ methods-in-a-variable T.Check m.S/Check <<<"$P"'var ms = []grpc.MethodDesc{{MethodName: "Check", Handler: h}}
var D = grpc.ServiceDesc{ServiceName: "m.S", HandlerType: (*S)(nil), Methods: ms}
func Start(s *grpc.Server) { s.RegisterService(&D, T{}) }'
case_ stored-RegisterService T.Check m.S/Check <<<"$P$D"'func Start(s *grpc.Server) { reg := s.RegisterService; reg(&D, T{}) }'
case_ wrapped-connection "operation m.S/Check" v.Ask <<<"$P"'type Conn struct{ cc *grpc.ClientConn }
func (c Conn) Invoke(ctx any, method string, a, r any, o ...grpc.CallOption) error { return c.cc.Invoke(ctx, method, a, r, o...) }
func Ask(c Conn) { c.Invoke(nil, "/m.S/Check", nil, nil) }'
case_ own-interface-of-a-connection "operation m.S/Check" v.Ask <<<"$P"'type invoker interface { Invoke(ctx any, method string, a, r any, o ...grpc.CallOption) error }
func Ask(c invoker) { c.Invoke(nil, "/m.S/Check", nil, nil) }
func Dial() { Ask(&grpc.ClientConn{}) }'
case_ struct-without-a-name got v.Use <<<'package v
type Store interface { Get(); Put() }
type getter struct{}
func (getter) Get() { got() }
type putter struct{}
func (putter) Put() {}
func got() {}
func Use(s Store) { s.Get(); s.Put() }
func Make() { Use(struct { getter; putter }{}) }'
case_ constraint-with-types Meters v.Show <<<'package v
type Meters int
func (Meters) Value() {}
type Number interface { ~int; Value() }
func Show[T Number](n T) { n.Value() }
func Shows() { Show(Meters(1)) }'
case_ embedded-function-type served v.W.Go <<<'package v
type H func()
func (h H) Serve() { h() }
type W struct{ H }
func Make() W { return W{H(served)} }
func (w W) Go() { w.Serve() }
func served() {}'
case_ embedded-function-type-behind-interface served v.Take <<<'package v
type H func()
func (h H) Serve() { h() }
type W struct{ H }
type Server interface { Serve() }
func Give() { Take(W{H(served)}) }
func Take(s Server) { s.Serve() }
func served() {}'
case_ new-of-a-function created v.Box.Run <<<'package v
type Box struct { p *func() }
func Make() Box { return Box{new(created)} }
func (b Box) Run() { (*b.p)() }
func created() {}'
case_ panic-with-a-function thrown v.Catch <<<'package v
func Throw() { defer Catch(); panic(thrown) }
func Catch() { recover().(func())() }
func thrown() {}'
case_ struct-type-in-any kept v.Un <<<'package v
func Make() any { return struct{ f func() }{kept} }
func Un(x any) { x.(struct{ f func() }).f() }
func kept() {}'
case_ keeps-itself Sched v.Tick --back <<<'package v
import "reflect"
func Sched(f any) { reflect.ValueOf(f).Call(nil) }
func Tick() { Sched(Tick) }'
case_ keeps-another-control Sched v.Tock --back <<<'package v
import "reflect"
func Sched(f any) { reflect.ValueOf(f).Call(nil) }
func Tick() { Sched(Tock) }
func Tock() {}'
case_ init-of-an-import inited v.main <<<'package v
func init() { inited() }
func inited() {}
func main() {}'
