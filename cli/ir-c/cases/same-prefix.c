// yes
#include "head.h"
struct head { int kind; void (*go)(void); };
struct big { int kind; void (*go)(void); int more; };
static void run(struct head *h) { h->go(); }
void start(void) { struct big b = { 1, target, 2 }; run((struct head *)&b); }
