// yes
#include "head.h"
static void a(void) {}
static void (*tbl[])(void) = { a, target, a };
int pick = 1;
void start(void) { tbl[pick](); }
