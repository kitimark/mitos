// yes 
#include "head.h"
struct two { void (*f)(void); int n; };
static struct two make(void) { return (struct two){ target, 1 }; }
static void run(struct two t) { t.f(); }
void start(void) { run(make()); }
