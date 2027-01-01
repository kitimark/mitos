// yes
#include "head.h"
struct ctx { int n; void (*cb)(void); };
static void each(int n, void (*f)(int, void *), void *ud) { for (int i = 0; i < n; i++) f(i, ud); }
static void step(int i, void *ud) { struct ctx *c = ud; if (i == 1) c->cb(); }
void start(void) { struct ctx c = { 1, target }; each(3, step, &c); }
