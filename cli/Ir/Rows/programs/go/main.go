// One small function for each row of `Go.lean`. A name with `_no` is one that does not get to `hit`. `check.py` runs each one and compares it with the rows.
package main

import (
	"cmp"
	"context"
	"errors"
	"fmt"
	"io"
	"iter"
	"maps"
	"net"
	"net/http"
	"net/http/httptest"
	"slices"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/hashicorp/go-hclog"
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

func value_Swap()    { var v atomic.Value; v.Store(F(other)); v.Swap(F(hit)); v.Load().(F)() }
func value_Compare() { var v atomic.Value; v.CompareAndSwap(nil, 1); v.Load(); hit() }
func map_Swap()      { var m sync.Map; m.Swap(1, F(hit)); f, _ := m.LoadAndDelete(1); f.(F)() }
func map_Compare() {
	var m sync.Map
	m.Store(1, 1)
	m.CompareAndSwap(1, 1, 2)
	m.Delete(1)
	m.CompareAndDelete(1, 2)
	m.Clear()
	hit()
}
func lock_no() {
	var m sync.Mutex
	var r sync.RWMutex
	m.Lock()
	m.Unlock()
	m.TryLock()
	r.RLock()
	r.RUnlock()
	r.Lock()
	r.Unlock()
	r.TryLock()
}
func sort_SliceStable() { sort.SliceStable([]int{2, 1}, func(i, j int) bool { hit(); return i < j }) }
func sort_SliceIsSorted() {
	sort.SliceIsSorted([]int{2, 1}, func(i, j int) bool { hit(); return i < j })
}
func sort_Find()     { sort.Find(2, func(int) int { hit(); return 0 }) }
func sort_Stable()   { sort.Stable(list{2, 1}) }
func sort_IsSorted() { sort.IsSorted(list{2, 1}) }
func sort_plain_no() { sort.Strings([]string{"a"}); sort.Ints([]int{1}); sort.SearchInts([]int{1}, 1) }
func slices_SortStable() {
	slices.SortStableFunc([]int{2, 1}, func(a, b int) int { hit(); return a - b })
}
func slices_IsSortedFunc() {
	slices.IsSortedFunc([]int{2, 1}, func(a, b int) int { hit(); return a - b })
}
func slices_MinFunc() { slices.MinFunc([]F{hit}, func(a, b F) int { return 0 })() }
func slices_BinarySearch() {
	slices.BinarySearchFunc([]F{hit}, 1, func(f F, _ int) int { f(); return 0 })
}
func slices_ContainsFunc() { slices.ContainsFunc([]F{hit}, func(f F) bool { f(); return true }) }
func slices_CompactFunc()  { slices.CompactFunc([]F{hit}, func(a, b F) bool { return false })[0]() }
func slices_EqualFunc()    { slices.EqualFunc([]F{hit}, []F{hit}, func(a, b F) bool { a(); return true }) }
func slices_CompareFunc()  { slices.CompareFunc([]F{hit}, []F{hit}, func(a, b F) int { b(); return 0 }) }
func slices_Same()         { slices.Clip(slices.Grow([]F{hit}, 1))[0]() }
func slices_Delete()       { slices.Delete([]F{hit, other}, 1, 2)[0]() }
func slices_Replace()      { slices.Replace([]F{other}, 0, 1, hit)[0]() }
func slices_Concat()       { slices.Concat([]F{}, []F{hit})[0]() }
func slices_Repeat()       { slices.Repeat([]F{hit}, 2)[1]() }
func slices_Backward() {
	for _, f := range slices.Backward([]F{hit}) {
		f()
	}
}
func slices_Sorted() { slices.Sorted(iter.Seq[int](func(y func(int) bool) { hit(); y(1) })) }
func slices_SortedStable() {
	slices.SortedStableFunc(slices.Values([]F{hit}), func(a, b F) int { return 0 })[0]()
}
func maps_Keys() {
	for c := range maps.Keys(map[any]int{key{}: 1}) {
		_ = c
		hit()
	}
}
func maps_Clone() { maps.Clone(map[int]F{1: hit})[1]() }
func maps_EqualFunc() {
	maps.EqualFunc(map[int]F{1: hit}, map[int]F{1: hit}, func(a, b F) bool { a(); return true })
}
func strings_IndexFunc() {
	strings.IndexFunc("a", func(rune) bool { hit(); return true })
	strings.LastIndexFunc("a", func(rune) bool { return true })
}
func strings_ContainsFunc() { strings.ContainsFunc("a", func(rune) bool { hit(); return true }) }
func strings_TrimFunc()     { strings.TrimFunc("a", func(rune) bool { hit(); return true }) }
func strings_TrimLeft() {
	strings.TrimLeftFunc("a", func(rune) bool { hit(); return true })
	strings.TrimRightFunc("a", func(rune) bool { return true })
}
func context_WithTimeout() {
	c, stop := context.WithTimeout(context.WithValue(context.Background(), key{}, F(hit)), time.Hour)
	defer stop()
	c.Value(key{}).(F)()
}
func context_WithCause() {
	c, stop := context.WithCancelCause(context.WithValue(context.Background(), key{}, F(hit)))
	defer stop(nil)
	c.Value(key{}).(F)()
}
func context_Without() {
	context.WithoutCancel(context.WithValue(context.Background(), key{}, F(hit))).Value(key{}).(F)()
}
func http_Mux() { m := http.NewServeMux(); m.HandleFunc("/a", handler); ask(m, "/a") }
func http_Mux_method() {
	m := http.NewServeMux()
	m.Handle("/a", http.HandlerFunc(handler))
	m.ServeHTTP(httptest.NewRecorder(), httptest.NewRequest("GET", "/a", nil))
}
func http_Default() {
	http.HandleFunc("/default", handler)
	http.DefaultServeMux.ServeHTTP(httptest.NewRecorder(), httptest.NewRequest("GET", "/default", nil))
}
func http_around() {
	ask(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { http.HandlerFunc(handler).ServeHTTP(w, r) }), "/")
}

func listen() net.Listener {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		panic(err)
	}
	return l
}
func get(c *http.Client, l net.Listener) { c.Get("http://" + l.Addr().String()) }
func group_Add_no() {
	var g sync.WaitGroup
	f := hit
	g.Add(1)
	_ = f
	g.Done()
	g.Wait()
}
func timer_Stop_no() {
	t := time.AfterFunc(time.Hour, other)
	t.Reset(time.Hour)
	t.Stop()
	time.Sleep(1)
}
func timer_Reset() {
	c := make(chan int)
	t := time.AfterFunc(time.Hour, func() { hit(); close(c) })
	t.Reset(0)
	<-c
}
func sort_Search_no() { sort.SearchStrings([]string{"a"}, "a"); sort.SearchInts([]int{1}, 1) }
func http_Serve() {
	l := listen()
	go http.Serve(l, http.HandlerFunc(func(http.ResponseWriter, *http.Request) { hit() }))
	get(new(http.Client), l)
	l.Close()
}
func http_Server() {
	l := listen()
	s := http.Server{Handler: http.HandlerFunc(func(http.ResponseWriter, *http.Request) { hit() })}
	go s.Serve(l)
	get(http.DefaultClient, l)
	s.Close()
}
func http_Server_no() {
	l := listen()
	s := http.Server{Handler: http.NotFoundHandler()}
	go s.Serve(l)
	q, _ := http.NewRequest("GET", "http://"+l.Addr().String(), nil)
	http.DefaultClient.Do(q)
	s.Close()
}

func http_Timeout() {
	h := http.AllowQuerySemicolons(http.MaxBytesHandler(http.TimeoutHandler(http.HandlerFunc(func(http.ResponseWriter, *http.Request) { hit() }), time.Hour, ""), 9))
	h.ServeHTTP(httptest.NewRecorder(), httptest.NewRequest("GET", "/", nil))
}

type shown struct{ f F }

func (s shown) String() string { s.f(); return "" }

type failed struct{ f F }

func (s failed) Error() string { s.f(); return "" }

type writes struct{}

func (writes) Write(b []byte) (int, error) { hit(); return len(b), nil }

type logs struct{ hclog.Logger }

func (logs) Info(string, ...any) { hit() }

type locks struct{ *sync.Mutex }

func (l locks) Lock() { hit(); l.Mutex.Lock() }

func hclog_value() { hclog.New(&hclog.LoggerOptions{Output: io.Discard}).Info("a", "b", shown{hit}) }

type closes struct{}

func (closes) Close() error   { hit(); return nil }
func (closes) String() string { return "" }

type holds struct{ X any }

func fmt_Println()         { fmt.Fprintln(io.Discard, shown{hit}) }
func fmt_Println_no()      { fmt.Fprintln(io.Discard, closes{}, shown{other}) }
func fmt_Printf()          { fmt.Fprintf(io.Discard, "%v", failed{hit}) }
func fmt_Sprint()          { _ = fmt.Sprint(shown{hit}) }
func fmt_Sprint_no()       { _ = fmt.Sprint(closes{}) }
func fmt_Sprintf()         { _ = fmt.Sprintf("%s", shown{hit}) }
func fmt_Sprintf_field()   { _ = fmt.Sprintf("%v", holds{shown{hit}}) }
func fmt_Sprintf_deep_no() { _ = fmt.Sprintf("%v", []holds{{map[string]any{"a": &holds{shown{hit}}}}}) }
func fmt_Sprintf_flat()    { _ = fmt.Sprintf("%v", []holds{{map[string]any{"a": holds{[]shown{{hit}}}}}}) }
func fmt_Sprintf_key()     { _ = fmt.Sprintf("%v", map[*named]int{{}: 1}) }
func fmt_Fprint()          { fmt.Fprint(writes{}, "a") }
func fmt_Format()          { _ = fmt.Sprintf("%d", formats{}) }
func fmt_all(x ...any)     { _ = fmt.Sprintln(x...) }
func fmt_Sprintln()        { fmt_all("a", shown{hit}) }

type named struct{}

func (*named) String() string { hit(); return "" }

type formats struct{}

func (formats) Format(s fmt.State, _ rune) { hit(); s.Write([]byte("a")) }

func hclog_value_no() {
	hclog.New(&hclog.LoggerOptions{Output: io.Discard}).Info("a", "b", shown{other})
}
func hclog_With() {
	hclog.New(&hclog.LoggerOptions{Output: io.Discard}).With("b", failed{hit}).Named("c").Error("a")
}
func hclog_Output() { hclog.New(&hclog.LoggerOptions{Output: writes{}}).Warn("a") }
func hclog_Exclude() {
	hclog.New(&hclog.LoggerOptions{Output: io.Discard, Exclude: func(hclog.Level, string, ...any) bool { hit(); return false }}).Log(hclog.Error, "a")
}
func hclog_own() { var l hclog.Logger = logs{hclog.NewNullLogger()}; l.Info("a") }
func context_plain_no() {
	c := context.Background()
	c.Err()
	c.Done()
	context.TODO().Deadline()
	errors.New("a").Error()
}
func cond_Wait_no() {
	var m sync.Mutex
	c := sync.NewCond(&m)
	m.Lock()
	go func() { m.Lock(); c.Broadcast(); m.Unlock() }()
	c.Wait()
	c.Signal()
	m.Unlock()
}
func cond_L() {
	c := sync.NewCond(locks{new(sync.Mutex)})
	c.L.Lock()
	go func() { c.L.Lock(); c.Signal(); c.L.Unlock() }()
	c.Wait()
	c.L.Unlock()
}
func slices_plain_no() {
	s := []string{"b", "a"}
	slices.Contains(s, "a")
	slices.Equal(s, s)
	slices.Reverse(s)
	slices.Index(s, "a")
	_ = F(hit)
}

func pool_New()   { p := sync.Pool{New: func() any { return F(hit) }}; p.Get().(F)() }
func pool_makes() { p := sync.Pool{New: func() any { hit(); return 1 }}; p.Get() }
func pool_Put() {
	var p sync.Pool
	p.Put(F(hit))
	f, _ := p.Get().(F)
	if f == nil {
		f = hit
	}
	f()
}
func pool_New_no() {
	p, q := sync.Pool{New: func() any { hit(); return 1 }}, sync.Pool{New: func() any { return 1 }}
	_ = p.New
	q.Get()
}

// Each has one method more than the other, since `io` looks for these.
type reader struct{ read, close F }

func (r reader) Read([]byte) (int, error) { r.read(); return 0, io.EOF }
func (r reader) Close() error             { r.close(); return nil }

type writer struct{ write, close F }

func (w writer) Write(b []byte) (int, error) { w.write(); return len(b), nil }
func (w writer) Close() error                { w.close(); return nil }

// Their other method is the one that nobody calls.
type readOnly struct{}

func (readOnly) Read([]byte) (int, error) { return 0, io.EOF }
func (readOnly) Close() error             { hit(); return nil }

type writeOnly struct{}

func (writeOnly) Write(b []byte) (int, error) { return len(b), nil }
func (writeOnly) Close() error                { hit(); return nil }

type readerTo struct {
	reader
	to F
}

func (r readerTo) WriteTo(io.Writer) (int64, error) { r.to(); return 0, nil }

type writerFrom struct {
	writer
	from F
}

func (w writerFrom) ReadFrom(r io.Reader) (int64, error) {
	w.from()
	_, err := r.Read(nil)
	return 0, err
}
func (w writerFrom) WriteString(string) (int, error) { w.from(); return 0, nil }

type brokenRead struct{ f F }

func (e brokenRead) Error() string { e.f(); return "" }

type failing struct{ err error }

func (r failing) Read([]byte) (int, error) { return 0, r.err }

func io_ReadAll()         { io.ReadAll(reader{hit, other}) }
func io_ReadAll_no()      { io.ReadAll(readOnly{}) }
func io_ReadAll_error()   { _, err := io.ReadAll(failing{brokenRead{hit}}); err.Error() }
func io_ReadAll_lib()     { io.ReadAll(io.LimitReader(reader{hit, other}, 9)) }
func io_ReadFull()        { io.ReadFull(reader{hit, other}, make([]byte, 1)) }
func io_ReadFull_no()     { io.ReadFull(readOnly{}, make([]byte, 1)) }
func io_ReadAtLeast()     { io.ReadAtLeast(reader{hit, other}, make([]byte, 1), 1) }
func io_Copy_Read()       { io.Copy(io.Discard, reader{hit, other}) }
func io_Copy_Write()      { io.Copy(writer{hit, other}, strings.NewReader("x")) }
func io_Copy_To()         { io.Copy(writer{other, other}, readerTo{reader{other, other}, hit}) }
func io_Copy_From()       { io.Copy(writerFrom{writer{other, other}, hit}, reader{other, other}) }
func io_Copy_From_Read()  { io.Copy(writerFrom{writer{other, other}, other}, reader{hit, other}) }
func io_Copy_no()         { io.Copy(writeOnly{}, readOnly{}) }
func io_Copy_error()      { _, err := io.Copy(io.Discard, failing{brokenRead{hit}}); err.Error() }
func io_CopyBuffer()      { io.CopyBuffer(writer{other, other}, reader{hit, other}, make([]byte, 1)) }
func io_CopyN()           { io.CopyN(writer{other, other}, reader{hit, other}, 1) }
func io_CopyN_From()      { io.CopyN(writerFrom{writer{other, other}, hit}, reader{other, other}, 1) }
func io_WriteString()     { io.WriteString(writer{hit, other}, "x") }
func io_WriteString_own() { io.WriteString(writerFrom{writer{other, other}, hit}, "x") }
func io_WriteString_no()  { io.WriteString(writeOnly{}, "x") }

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
		{"fmt_Println", fmt_Println},
		{"fmt_Println_no", fmt_Println_no},
		{"fmt_Printf", fmt_Printf},
		{"fmt_Sprint", fmt_Sprint},
		{"fmt_Sprint_no", fmt_Sprint_no},
		{"fmt_Sprintf", fmt_Sprintf},
		{"fmt_Sprintf_field", fmt_Sprintf_field},
		{"fmt_Sprintf_deep_no", fmt_Sprintf_deep_no},
		{"fmt_Sprintf_flat", fmt_Sprintf_flat},
		{"fmt_Sprintf_key", fmt_Sprintf_key},
		{"fmt_Fprint", fmt_Fprint},
		{"fmt_Format", fmt_Format},
		{"fmt_Sprintln", fmt_Sprintln},
		{"context_AfterFunc", context_AfterFunc},
		{"context_WithValue", context_WithValue},
		{"context_under", context_under},
		{"context_own", context_own},
		{"http_StripPrefix", http_StripPrefix},
		{"value_Swap", value_Swap},
		{"value_Compare", value_Compare},
		{"map_Swap", map_Swap},
		{"map_Compare", map_Compare},
		{"lock_no", lock_no},
		{"sort_SliceStable", sort_SliceStable},
		{"sort_SliceIsSorted", sort_SliceIsSorted},
		{"sort_Find", sort_Find},
		{"sort_Stable", sort_Stable},
		{"sort_IsSorted", sort_IsSorted},
		{"sort_plain_no", sort_plain_no},
		{"slices_SortStable", slices_SortStable},
		{"slices_IsSortedFunc", slices_IsSortedFunc},
		{"slices_MinFunc", slices_MinFunc},
		{"slices_BinarySearch", slices_BinarySearch},
		{"slices_ContainsFunc", slices_ContainsFunc},
		{"slices_CompactFunc", slices_CompactFunc},
		{"slices_EqualFunc", slices_EqualFunc},
		{"slices_CompareFunc", slices_CompareFunc},
		{"slices_Same", slices_Same},
		{"slices_Delete", slices_Delete},
		{"slices_Replace", slices_Replace},
		{"slices_Concat", slices_Concat},
		{"slices_Repeat", slices_Repeat},
		{"slices_Backward", slices_Backward},
		{"slices_Sorted", slices_Sorted},
		{"slices_SortedStable", slices_SortedStable},
		{"maps_Keys", maps_Keys},
		{"maps_Clone", maps_Clone},
		{"maps_EqualFunc", maps_EqualFunc},
		{"strings_IndexFunc", strings_IndexFunc},
		{"strings_ContainsFunc", strings_ContainsFunc},
		{"strings_TrimFunc", strings_TrimFunc},
		{"strings_TrimLeft", strings_TrimLeft},
		{"context_WithTimeout", context_WithTimeout},
		{"context_WithCause", context_WithCause},
		{"context_Without", context_Without},
		{"http_Mux", http_Mux},
		{"http_Mux_method", http_Mux_method},
		{"http_Default", http_Default},
		{"http_around", http_around},
		{"group_Add_no", group_Add_no},
		{"timer_Stop_no", timer_Stop_no},
		{"timer_Reset", timer_Reset},
		{"sort_Search_no", sort_Search_no},
		{"hclog_value", hclog_value},
		{"hclog_value_no", hclog_value_no},
		{"hclog_With", hclog_With},
		{"hclog_Output", hclog_Output},
		{"hclog_Exclude", hclog_Exclude},
		{"hclog_own", hclog_own},
		{"context_plain_no", context_plain_no},
		{"cond_Wait_no", cond_Wait_no},
		{"cond_L", cond_L},
		{"slices_plain_no", slices_plain_no},
		{"http_Serve", http_Serve},
		{"http_Timeout", http_Timeout},
		{"http_Server", http_Server},
		{"http_Server_no", http_Server_no},
		{"pool_New", pool_New},
		{"pool_makes", pool_makes},
		{"pool_Put", pool_Put},
		{"pool_New_no", pool_New_no},
		{"io_ReadAll", io_ReadAll},
		{"io_ReadAll_no", io_ReadAll_no},
		{"io_ReadAll_error", io_ReadAll_error},
		{"io_ReadAll_lib", io_ReadAll_lib},
		{"io_ReadFull", io_ReadFull},
		{"io_ReadFull_no", io_ReadFull_no},
		{"io_ReadAtLeast", io_ReadAtLeast},
		{"io_Copy_Read", io_Copy_Read},
		{"io_Copy_Write", io_Copy_Write},
		{"io_Copy_To", io_Copy_To},
		{"io_Copy_From", io_Copy_From},
		{"io_Copy_From_Read", io_Copy_From_Read},
		{"io_Copy_no", io_Copy_no},
		{"io_Copy_error", io_Copy_error},
		{"io_CopyBuffer", io_CopyBuffer},
		{"io_CopyN", io_CopyN},
		{"io_CopyN_From", io_CopyN_From},
		{"io_WriteString", io_WriteString},
		{"io_WriteString_own", io_WriteString_own},
		{"io_WriteString_no", io_WriteString_no},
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
