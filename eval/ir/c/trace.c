// Who really called whom: link this file into a program that is compiled with -finstrument-functions. At its end the program writes to
// $EDGES.<process> one line for each call: who called, who was called, and the place that it comes back to. Code that is not compiled so stands on no line, and then that
// place is not in the caller. Use -O0: a function that was copied into another one has no place of its own.
#define _GNU_SOURCE
#include <link.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <unistd.h>
#define Q __attribute__((no_instrument_function))
enum { SIZE = 1 << 20, DEEP = 1 << 11 };
static struct { uintptr_t from, to, site; } seen[SIZE];
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static __thread uintptr_t stack[DEEP];
static __thread int top;
static uintptr_t base;
Q static int first(struct dl_phdr_info *i, size_t n, void *p) { *(uintptr_t *)p = i->dlpi_addr; return 1; }
Q static void done(void) {
  char name[4096];
  snprintf(name, sizeof name, "%s.%d", getenv("EDGES") ? getenv("EDGES") : "edges", getpid()); // each process has a file of its own
  FILE *f = fopen(name, "a");
  if (!f) return;
  for (int i = 0; i < SIZE; i++) if (seen[i].to) fprintf(f, "%lx %lx %lx\n", seen[i].from ? seen[i].from - base : 0, seen[i].to - base, seen[i].site - base);
  fclose(f);
}
Q __attribute__((constructor(101))) static void begin(void) { dl_iterate_phdr(first, &base); atexit(done); }
Q void __cyg_profile_func_enter(void *fn, void *site) {
  uintptr_t to = (uintptr_t)fn, from = top > 0 && top <= DEEP ? stack[top - 1] : 0;
  if (top < DEEP) stack[top] = to;
  top++;
  uintptr_t h = (from * 31 + to * 7 + (uintptr_t)site) * 0x9E3779B97F4A7C15u >> 44;
  for (; seen[h].to; h = (h + 1) % SIZE) if (seen[h].from == from && seen[h].to == to && seen[h].site == (uintptr_t)site) return;
  pthread_mutex_lock(&lock);
  for (; seen[h].to; h = (h + 1) % SIZE) if (seen[h].from == from && seen[h].to == to && seen[h].site == (uintptr_t)site) break;
  seen[h].from = from; seen[h].to = to; seen[h].site = (uintptr_t)site;
  pthread_mutex_unlock(&lock);
}
Q void __cyg_profile_func_exit(void *fn, void *site) { if (top > 0) top--; }
