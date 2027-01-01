// yes
#include "head.h"
typedef void (*fn)(void);
static void a(void) {}
static fn choose(int i) { return i ? target : a; }
void start(void) { choose(strlen("x"))(); }
