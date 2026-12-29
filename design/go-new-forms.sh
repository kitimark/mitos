#!/usr/bin/env bash
# Forms of Go that no list of bugs has. A real run says who called whom (round1/go-oracle.go), so no expectation is written by hand.
# usage: go-new-forms.sh <oracle> <empty folder> <reader>...     A pair `x called y, and nothing leads there` is a wrong COMPLETE.
# `Keep` names the function and `Call` runs it, since a function that names it itself always has the link.
O=$1; T=$2; shift 2; R=("$@")
f() { local d=$T/$1; mkdir -p "$d/v" "$d/cmd"; printf 'module example.test/m\ngo 1.26\n' > "$d/go.mod"; { echo 'package v'; cat; echo 'func hit() {}'; } > "$d/v/v.go"
  printf 'package main\nimport "example.test/m/v"\nfunc main() { v.Keep(); v.Call() }\n' > "$d/cmd/main.go"; git -C "$d" init -q
  for r in "${R[@]}"; do echo "$1 $(basename "$r"): $("$O" "$r" "$d" ./cmd 2>&1 | tr '\n' '|' | cut -c1-200)"; done; }
f control-field <<<'var s struct{ f func() }
func Keep() { s.f = hit }
func Call() { s.f() }'
f range-over-func <<<'func Keep() {}
func seq(yield func(func()) bool) { yield(hit) }
func Call() { all(seq) }
func all(s func(func(func()) bool)) { for g := range s { g() } }'
f chan-of-struct <<<'type job struct{ run func() }
var c = make(chan job, 1)
func Keep() { c <- job{hit} }
func Call() { select { case j, ok := <-c: if ok { j.run() } } }'
f copy-and-append <<<'var a, b []func()
func Keep() { a = append(a, hit); b = make([]func(), 1); copy(b, a) }
func Call() { c := append([]func(){}, b...); c[0]() }'
f array-pointer <<<'var a [2]func()
func Keep() { p := &a; p[1] = hit }
func Call() { for _, g := range &a { if g != nil { g() } } }'
f named-result-in-defer <<<'func Keep() {}
func get() (g func()) { defer func() { g = hit }(); return nil }
func Call() { get()() }'
f unsafe-pointer <<<'import "unsafe"
var p unsafe.Pointer
func Keep() { g := hit; p = unsafe.Pointer(&g) }
func Call() { (*(*func())(p))() }'
f reflect-set <<<'import "reflect"
var g func()
func Keep() { reflect.ValueOf(&g).Elem().Set(reflect.ValueOf(hit)) }
func Call() { g() }'
f context-value <<<'import "context"
type k struct{}
var c context.Context
func Keep() { c = context.WithValue(context.Background(), k{}, hit) }
func Call() { c.Value(k{}).(func())() }'
f context-value-in-a-struct <<<'import "context"
type k struct{}
type h struct{ f func() }
var c context.Context
func Keep() { c = context.WithValue(context.Background(), k{}, &h{hit}) }
func Call() { c.Value(k{}).(*h).f() }'
f atomic-pointer <<<'import "sync/atomic"
var p atomic.Pointer[func()]
func Keep() { g := hit; p.Store(&g) }
func Call() { (*p.Load())() }'
f sync-map <<<'import "sync"
var m sync.Map
func Keep() { m.Store(1, hit) }
func Call() { x, _ := m.Load(1); x.(func())() }'
f map-key-interface <<<'type T struct{ f func() }
func (t *T) Hit() { t.f() }
type I interface{ Hit() }
var m = map[I]bool{}
func Keep() { m[&T{hit}] = true }
func Call() { for i := range m { i.Hit() } }'
f method-expression <<<'type I interface{ Hit() }
type T struct{ f func() }
func (t T) Hit() { t.f() }
var t I
func Keep() { t = T{hit} }
func Call() { g := I.Hit; g(t) }'
f generic-field <<<'type Box[X any] struct{ x X }
func (b Box[X]) Get() X { return b.x }
var b Box[func()]
func Keep() { b = Box[func()]{hit} }
func Call() { b.Get()() }'
f error-as <<<'import "errors"
type E struct{ f func() }
func (E) Error() string { return "" }
var err error
func Keep() { err = E{hit} }
func Call() { var e E; if errors.As(err, &e) { e.f() } }'
f struct-conversion <<<'type A struct{ f func() }
type B struct{ f func() }
var a A
func Keep() { a = A{hit} }
func Call() { B(a).f() }'
f sort-pool <<<'import "sync"
var p sync.Pool
func Keep() { p.New = func() any { return hit } }
func Call() { p.Get().(func())() }'
f list-element <<<'import "container/list"
var l = list.New()
func Keep() { l.PushBack(hit) }
func Call() { l.Front().Value.(func())() }'
f slices-library <<<'import "slices"
var a []func()
func Keep() { a = slices.Insert(a, 0, hit) }
func Call() { slices.Clone(a)[0]() }'
f linked-array-in-interface <<<'var x any
func Keep() { x = [1]func(){hit} }
func Call() { x.([1]func())[0]() }'
f min-of-anonymous <<<'var x interface{ M() }
type H func()
func (h H) M() { h() }
func Keep() { x = struct{ H }{hit} }
func Call() { x.M() }'
