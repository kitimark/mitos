// yes
#include "head.h"
struct ops { void (*go)(void); };
extern const struct ops *const all[];
void start(void) { for (int i = 0; all[i]; i++) all[i]->go(); }
//- b.c
#include "head.h"
struct ops { void (*go)(void); };
static void a(void) {}
static const struct ops x = { a }, y = { target };
const struct ops *const all[] = { &x, &y, 0 };
