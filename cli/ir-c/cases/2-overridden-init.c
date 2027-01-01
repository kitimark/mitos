// no 
#include "head.h"
struct drv { const char *n; int (*probe)(void); void (*gone)(void); };
static int probe(void) { return 1; }
static const struct drv d = { .n = "x", .gone = target, .probe = probe };
static const struct drv *const all[] = { &d, 0 };
void start(void) { for (const struct drv *const *p = all; *p; p++) printf("%s %d\n", (*p)->n, (*p)->probe()); }
