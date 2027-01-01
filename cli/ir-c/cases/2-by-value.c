// yes 
#include "head.h"
struct cb { void (*f)(void *); void *arg; long a, b; }; struct two { void (*f)(void); int n; };
static void hit(void *p) { target(); }
static struct cb make(void (*f)(void *)) { struct cb c = { f, 0 }; return c; }
static void run(struct cb c) { c.f(c.arg); }
void start(void) { run(make(hit)); }
