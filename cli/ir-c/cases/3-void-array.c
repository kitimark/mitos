// yes 
#include "head.h"
typedef void (*fn)(void);
static void *all[4]; static int n;
static void add(void *p) { all[n++] = p; }
void start(void) { add((void *)target); ((fn)all[0])(); }
