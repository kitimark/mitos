// yes 
#include "head.h"
typedef void (*fn)(void);
static struct { fn *v; int n; } q;
static void add(fn f) { q.v = realloc(q.v, (q.n + 1) * sizeof(fn)); q.v[q.n++] = f; }
void start(void) { add(target); for (int i = 0; i < q.n; i++) q.v[i](); }
