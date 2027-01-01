// yes 
#include "head.h"
typedef void (*fn)(void);
static void put(void *slot, fn f) { memcpy(slot, &f, sizeof f); }
void start(void) { fn g = 0; put(&g, target); g(); }
