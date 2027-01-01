// One small function for each part of the library of C++. A name with `_no` is one that does not get to `hit`. `check.py` runs each one and compares it with what the reader and the rows say.
#include <algorithm>
#include <any>
#include <array>
#include <deque>
#include <cstdio>
#include <dlfcn.h>
#include <functional>
#include <future>
#include <iostream>
#include <list>
#include <map>
#include <memory>
#include <mutex>
#include <optional>
#include <queue>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <tuple>
#include <unordered_map>
#include <variant>
#include <vector>

static std::atomic<int> hits;
typedef void (*F)();
extern "C" {
void hit() { hits++; }
void other() {}

void vector_push() { std::vector<F> v; v.push_back(hit); v[0](); }
void vector_push_no() { std::vector<F> v; v.push_back(other); v[0](); }
void vector_range() { std::vector<std::function<void()>> v{hit}; for (auto &f : v) f(); }
void map_at() { std::map<int, F> m; m[1] = hit; m.at(1)(); }
void unordered_find() { std::unordered_map<std::string, F> m; m.emplace("a", hit); m.find("a")->second(); }
void deque_front() { std::deque<F> d; d.push_front(hit); d.front()(); }
void list_back() { std::list<F> l; l.push_back(hit); l.back()(); }
void set_order() { struct Less { bool operator()(int a, int b) const { hit(); return a < b; } }; std::set<int, Less> s; s.insert(1); s.insert(2); }
void array_at() { std::array<F, 1> a{hit}; a.at(0)(); }
void queue_pop() { std::queue<F> q; q.push(hit); F f = q.front(); q.pop(); f(); }
void function_call() { std::function<void()> f = [] { hit(); }; f(); }
void function_move() { std::function<void()> f = hit, g = std::move(f); g(); }
void function_no() { std::function<void()> f = [] { other(); }; f(); }
void bind_call() { std::bind(hit)(); }
void mem_fn_call() { struct A { void f() { hit(); } } a; std::mem_fn(&A::f)(a); }
void reference_wrapper() { auto r = std::ref(hit); r(); }
void thread_run() { std::thread t(hit); t.join(); }
void thread_lambda() { int n = 1; std::thread t([&] { if (n) hit(); }); t.join(); }
void thread_no() { std::thread t(other); t.join(); }
void call_once_run() { static std::once_flag o; std::call_once(o, [] { hit(); }); }
void async_get() { std::async(std::launch::async, [] { hit(); }).get(); }
void packaged_task() { std::packaged_task<void()> t(hit); t(); }
void sort_by() { std::vector<int> v{2, 1}; std::sort(v.begin(), v.end(), [](int a, int b) { hit(); return a < b; }); }
void for_each_f() { std::vector<int> v{1}; std::for_each(v.begin(), v.end(), [](int) { hit(); }); }
void transform_gives() { std::vector<int> v{1}; std::vector<F> w(1); std::transform(v.begin(), v.end(), w.begin(), [](int) { return &hit; }); w[0](); }
void unique_deleter() { struct D { void operator()(int *p) { hit(); delete p; } }; std::unique_ptr<int, D> p(new int); }
void shared_deleter() { std::shared_ptr<int> p(new int, [](int *p) { hit(); delete p; }); }
void optional_value() { std::optional<F> o = hit; o.value()(); }
void variant_visit() { std::variant<int, F> v = hit; std::visit([](auto x) { if constexpr (std::is_same_v<decltype(x), F>) x(); }, v); }
void any_cast_f() { std::any a = F(hit); std::any_cast<F>(a)(); }
void tuple_get() { auto t = std::make_tuple(1, hit); std::get<1>(t)(); }
void stream_out() { struct B : std::streambuf { int overflow(int c) override { hit(); return c; } } b; std::ostream o(&b); o << 1; }
void stream_in() { struct B : std::streambuf { int underflow() override { hit(); return EOF; } } b; std::istream i(&b); std::string s; i >> s; }
void stream_plain_no() { std::ostringstream o; o << 1 << "a"; o.str(); }
void exit_handler_no() { std::at_quick_exit(other); }
void dlsym_open() { if (void *p = dlsym(RTLD_DEFAULT, "hit")) ((F)p)(); }
}

int main() {
  struct { const char *name; F f; } all[] = {
      {"vector_push", vector_push},
      {"vector_push_no", vector_push_no},
      {"vector_range", vector_range},
      {"map_at", map_at},
      {"unordered_find", unordered_find},
      {"deque_front", deque_front},
      {"list_back", list_back},
      {"set_order", set_order},
      {"array_at", array_at},
      {"queue_pop", queue_pop},
      {"function_call", function_call},
      {"function_move", function_move},
      {"function_no", function_no},
      {"bind_call", bind_call},
      {"mem_fn_call", mem_fn_call},
      {"reference_wrapper", reference_wrapper},
      {"thread_run", thread_run},
      {"thread_lambda", thread_lambda},
      {"thread_no", thread_no},
      {"call_once_run", call_once_run},
      {"async_get", async_get},
      {"packaged_task", packaged_task},
      {"sort_by", sort_by},
      {"for_each_f", for_each_f},
      {"transform_gives", transform_gives},
      {"unique_deleter", unique_deleter},
      {"shared_deleter", shared_deleter},
      {"optional_value", optional_value},
      {"variant_visit", variant_visit},
      {"any_cast_f", any_cast_f},
      {"tuple_get", tuple_get},
      {"stream_out", stream_out},
      {"stream_in", stream_in},
      {"stream_plain_no", stream_plain_no},
      {"exit_handler_no", exit_handler_no},
      {"dlsym_open", dlsym_open},
  };
  for (auto &t : all) {
    hits = 0;
    t.f();
    std::printf("%s\t%s\n", t.name, hits > 0 ? "yes" : "no");
  }
}
