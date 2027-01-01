// no
#include "head.h"
static void a(void) {}
static void (*tbl[])(void) = { a, target, a };
void start(void) { tbl[0](); tbl[2](); }
