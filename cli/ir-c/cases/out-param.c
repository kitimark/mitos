// yes
#include "head.h"
typedef void (*fn)(void);
static void get(fn *out) { *out = target; }
void start(void) { fn f = 0; get(&f); if (f) f(); }
