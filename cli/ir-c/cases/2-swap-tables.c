// no 
#include "head.h"
typedef void (*fn)(void);
static void a(void) {}
static fn good[2] = { a, a }, bad[2] = { target, target };
static void run(fn *t, int n) { for (int i = 0; i < n; i++) t[i](); }
void start(void) { run(good, 2); }
void other(void) { run(bad, 2); }
