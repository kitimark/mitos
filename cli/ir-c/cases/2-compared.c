// no 
#include "head.h"
typedef void (*fn)(void);
static void a(void) {}
static void run(fn f) { if (f == target) puts("same"); else f(); }
void start(void) { run(a); run(target); }
