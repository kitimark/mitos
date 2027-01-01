// yes
#include "head.h"
struct base { int kind; void (*go)(struct base *); };
struct derived { struct base base; int x; };
static void dgo(struct base *b) { struct derived *d = (struct derived *)b; if (d->x == 7) target(); }
static void run(struct base *b) { b->go(b); }
void start(void) { struct derived d = { { 1, dgo }, 7 }; run((struct base *)&d); }
