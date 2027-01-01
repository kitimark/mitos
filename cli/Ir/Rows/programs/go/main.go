// One small function for each row of `Go.lean`. A name with `_no` is one that does not get to `hit`. `check.py` runs each one and compares it with the rows.
package main

import (
	"cmp"
	"context"
	"fmt"
	"iter"
	"maps"
	"net/http"
	"net/http/httptest"
	"slices"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

var hits int

func hit()   { hits++ }
func other() {}

type F = func()

func once_Do()       { var o sync.Once; o.Do(hit) }
func once_Func()     { sync.OnceFunc(hit)() }
func once_Value()    { sync.OnceValue(func() F { return hit })()() }
func once_Values()   { f, _ := sync.OnceValues(func() (F, error) { return hit, nil })(); f() }
func group_Go()      { var g sync.WaitGroup; g.Go(hit); g.Wait() }
func pointer_Store() { var p atomic.Pointer[F]; f := hit; p.Store(&f); (*p.Load())() }
func pointer_Store_no() {
	var p, q atomic.Pointer[F]
	f, g := hit, other
	p.Store(&f)
	q.Store(&g)
	(*q.Load())()
}

type holder struct{ p atomic.Pointer[F] }

func (h *holder) set(f F) { h.p.Store(&f) }
func pointer_field()      { h := &holder{}; h.set(hit); (*h.p.Load())() }
func pointer_Swap()       { var p atomic.Pointer[F]; f := hit; p.Swap(&f); (*p.Swap(nil))() }
func pointer_Compare()    { var p atomic.Pointer[F]; f := hit; p.CompareAndSwap(nil, &f); (*p.Load())() }
func value_Store()        { var v atomic.Value; v.Store(F(hit)); v.Load().(F)() }
func map_Store()          { var m sync.Map; m.Store(1, F(hit)); f, _ := m.Load(1); f.(F)() }
func map_LoadOrStore()    { var m sync.Map; f, _ := m.LoadOrStore(1, F(hit)); f.(F)() }
func map_Range() {
	var m sync.Map
	m.Store(1, F(hit))
	m.Range(func(_, f any) bool { f.(F)(); return true })
}

type list []int

func (l list) Len() int           { return len(l) }
func (l list) Less(i, j int) bool { hit(); return l[i] < l[j] }
func (l list) Swap(i, j int)      {}

func sort_Slice()   { sort.Slice([]int{2, 1}, func(i, j int) bool { hit(); return i < j }) }
func sort_Sort()    { sort.Sort(list{2, 1}) }
func sort_Reverse() { sort.Sort(sort.Reverse(list{2, 1})) }
func sort_Search()  { sort.Search(2, func(int) bool { hit(); return true }) }
func slices_SortFunc() {
	slices.SortFunc([]int{2, 1}, func(a, b int) int { hit(); return cmp.Compare(a, b) })
}
func slices_IndexFunc() { slices.IndexFunc([]F{hit}, func(f F) bool { f(); return true }) }
func slices_written() {
	l := make([]F, 1)
	l[0] = hit
	slices.IndexFunc(l, func(f F) bool { f(); return true })
}
func slices_MaxFunc()    { slices.MaxFunc([]F{hit}, func(a, b F) int { return 0 })() }
func slices_Clone()      { slices.Clone([]F{hit})[0]() }
func slices_Insert()     { slices.Insert([]F{}, 0, hit)[0]() }
func slices_DeleteFunc() { slices.DeleteFunc([]F{hit}, func(F) bool { return false })[0]() }
func slices_Values() {
	for f := range slices.Values([]F{hit}) {
		f()
	}
}
func slices_All() {
	for _, f := range slices.All([]F{hit}) {
		f()
	}
}
func slices_Collect() { slices.Collect(slices.Values([]F{hit}))[0]() }
func slices_SortedFunc() {
	slices.SortedFunc(slices.Values([]F{hit}), func(a, b F) int { return 0 })[0]()
}
func slices_AppendSeq() { slices.AppendSeq([]F(nil), slices.Values([]F{hit}))[0]() }
func slices_Chunk() {
	for c := range slices.Chunk([]F{hit}, 1) {
		c[0]()
	}
}
func slices_Equal_no() { slices.Index([]int{1}, 1); slices.Sort([]int{1}) }
func maps_Values() {
	for f := range maps.Values(map[int]F{1: hit}) {
		f()
	}
}
func maps_Collect() { maps.Collect(maps.All(map[int]F{1: hit}))[1]() }
func maps_Insert()  { m := map[int]F{}; maps.Insert(m, maps.All(map[int]F{1: hit})); m[1]() }
func maps_Copy()    { m := map[int]F{}; maps.Copy(m, map[int]F{1: hit}); m[1]() }
func maps_DeleteFunc() {
	maps.DeleteFunc(map[int]F{1: hit}, func(_ int, f F) bool { f(); return true })
}
func iter_Pull()          { next, stop := iter.Pull(slices.Values([]F{hit})); f, _ := next(); f(); stop() }
func iter_Pull2()         { next, stop := iter.Pull2(slices.All([]F{hit})); _, f, _ := next(); f(); stop() }
func strings_Map()        { strings.Map(func(r rune) rune { hit(); return r }, "a") }
func strings_FieldsFunc() { strings.FieldsFunc("a b", func(rune) bool { hit(); return false }) }
func time_AfterFunc()     { c := make(chan int); time.AfterFunc(0, func() { hit(); close(c) }); <-c }
func context_AfterFunc() {
	c := make(chan int)
	x, stop := context.WithCancel(context.Background())
	context.AfterFunc(x, func() { hit(); close(c) })
	stop()
	<-c
}

type key struct{}

func context_WithValue() { context.WithValue(context.Background(), key{}, F(hit)).Value(key{}).(F)() }
func context_under() {
	c, stop := context.WithCancel(context.WithValue(context.Background(), key{}, F(hit)))
	defer stop()
	c.Value(key{}).(F)()
}

type own struct{ context.Context }

func (own) Value(any) any { hit(); return nil }
func context_own() {
	c, stop := context.WithCancel(own{context.Background()})
	defer stop()
	c.Value(1)
}

func handler(http.ResponseWriter, *http.Request) { hit() }
func ask(h http.Handler, path string) {
	h.ServeHTTP(httptest.NewRecorder(), httptest.NewRequest("GET", path, nil))
}
func http_StripPrefix() { ask(http.StripPrefix("/a", http.HandlerFunc(handler)), "/a/b") }

func main() {
	for _, t := range []struct {
		name string
		f    F
	}{
		{"once_Do", once_Do},
		{"once_Func", once_Func},
		{"once_Value", once_Value},
		{"once_Values", once_Values},
		{"group_Go", group_Go},
		{"pointer_Store", pointer_Store},
		{"pointer_Store_no", pointer_Store_no},
		{"pointer_field", pointer_field},
		{"pointer_Swap", pointer_Swap},
		{"pointer_Compare", pointer_Compare},
		{"value_Store", value_Store},
		{"map_Store", map_Store},
		{"map_LoadOrStore", map_LoadOrStore},
		{"map_Range", map_Range},
		{"sort_Slice", sort_Slice},
		{"sort_Sort", sort_Sort},
		{"sort_Reverse", sort_Reverse},
		{"sort_Search", sort_Search},
		{"slices_SortFunc", slices_SortFunc},
		{"slices_IndexFunc", slices_IndexFunc},
		{"slices_written", slices_written},
		{"slices_MaxFunc", slices_MaxFunc},
		{"slices_Clone", slices_Clone},
		{"slices_Insert", slices_Insert},
		{"slices_DeleteFunc", slices_DeleteFunc},
		{"slices_Values", slices_Values},
		{"slices_All", slices_All},
		{"slices_Collect", slices_Collect},
		{"slices_SortedFunc", slices_SortedFunc},
		{"slices_AppendSeq", slices_AppendSeq},
		{"slices_Chunk", slices_Chunk},
		{"slices_Equal_no", slices_Equal_no},
		{"maps_Values", maps_Values},
		{"maps_Collect", maps_Collect},
		{"maps_Insert", maps_Insert},
		{"maps_Copy", maps_Copy},
		{"maps_DeleteFunc", maps_DeleteFunc},
		{"iter_Pull", iter_Pull},
		{"iter_Pull2", iter_Pull2},
		{"strings_Map", strings_Map},
		{"strings_FieldsFunc", strings_FieldsFunc},
		{"time_AfterFunc", time_AfterFunc},
		{"context_AfterFunc", context_AfterFunc},
		{"context_WithValue", context_WithValue},
		{"context_under", context_under},
		{"context_own", context_own},
		{"http_StripPrefix", http_StripPrefix},
	} {
		hits = 0
		t.f()
		yes := "no"
		if hits > 0 {
			yes = "yes"
		}
		fmt.Printf("%s\t%s\n", t.name, yes)
	}
}
