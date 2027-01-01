// no 
#include "head.h"
struct ops { void (*go)(void); };
static void a(void) {}
static struct ops good = { a }, bad = { target };
static void run(const struct ops *p) { p->go(); }
void start(void) { run(&good); }
void other(void) { run(&bad); }
