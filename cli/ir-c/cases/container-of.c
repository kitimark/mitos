// yes
#include "head.h"
#include <stddef.h>
struct link { struct link *next; };
struct job { void (*f)(void); struct link l; };
#define container_of(p, t, m) ((t *)((char *)(p) - offsetof(t, m)))
static void run(struct link *l) { container_of(l, struct job, l)->f(); }
void start(void) { struct job j = { target, { 0 } }; run(&j.l); }
