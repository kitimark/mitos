// yes 
#include "head.h"
struct ops { int k; void (*f[2])(void); }; struct mod { int n; struct ops o[2]; };
static void a(void) {}
static struct mod m = { 2, { { 1, { a, a } }, { 2, { a, target } } } };
static void run(struct mod *m) { for (int i = 0; i < m->n; i++) for (int j = 0; j < 2; j++) m->o[i].f[j](); }
void start(void) { run(&m); }
