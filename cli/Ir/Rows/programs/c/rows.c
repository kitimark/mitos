// One small function for each row of `C.lean`. A name with `_no` is one that does not get to `hit`. `check.py` runs each one and compares it with the rows.
#include <pthread.h>
#include <search.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef void (*F)(void);
static int hits;
void hit(void) { hits++; }
static int compare(const void *a, const void *b) { hit(); return *(const int *)a - *(const int *)b; }
static int call(const void *a, const void *b) { (*(const F *)a)(); return 0; }
static void *thread(void *x) { ((F)x)(); return 0; }
static void on_signal(int s) { hit(); }

void sort_qsort(void) { int l[2] = {2, 1}; qsort(l, 2, sizeof *l, compare); }
void sort_element(void) { F l[2] = {hit, hit}; qsort(l, 2, sizeof *l, call); }
void sort_bsearch(void) { int l[2] = {1, 2}, k = 1; bsearch(&k, l, 2, sizeof *l, compare); }
void sort_bsearch_key(void) { F k = hit, l[1] = {0}; bsearch(&k, l, 1, sizeof *l, call); }
void sort_lfind(void) { int l[2] = {1, 2}, k = 1; size_t n = 2; lfind(&k, l, &n, sizeof *l, compare); }
void thread_create(void) { pthread_t t; pthread_create(&t, 0, thread, (void *)hit); pthread_join(t, 0); }
void thread_once(void) { static pthread_once_t o = PTHREAD_ONCE_INIT; pthread_once(&o, hit); }
void signal_raise(void) { signal(SIGUSR1, on_signal); raise(SIGUSR1); }
void text_no(void) { char b[8]; strcpy(b, "a"); printf("%s", strlen(b) > 5 ? b : ""); free(malloc(1)); }

static void *gives(void *x) { return x; }
static void *ends(void *x) { pthread_exit(x); }
void thread_result(void) { pthread_t t; void *r; pthread_create(&t, 0, gives, (void *)hit); pthread_join(t, &r); ((F)r)(); }
void thread_result_exit(void) { pthread_t t; void *r; pthread_create(&t, 0, ends, (void *)hit); pthread_join(t, &r); ((F)r)(); }

static void try(const char *n, F f) { hits = 0; f(); printf("%s\t%s\n", n, hits ? "yes" : "no"); }
int main(void) {
#define T(f) try(#f, f);
  T(sort_qsort) T(sort_element) T(sort_bsearch) T(sort_bsearch_key) T(sort_lfind) T(thread_create) T(thread_once) T(signal_raise) T(text_no) T(thread_result) T(thread_result_exit)
  return 0;
}
