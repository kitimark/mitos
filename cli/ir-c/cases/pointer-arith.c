// yes
#include "head.h"
typedef void (*fn)(void);
static void a(void) {}
static fn tbl[3] = { a, a, target };
void start(void) { fn *p = tbl; p++; p += 1; (*p)(); }
