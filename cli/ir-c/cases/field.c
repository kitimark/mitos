// yes
#include "head.h"
struct ops { int n; void (*open)(void); void (*close)(void); };
static void a(void) {}
static struct ops o = { .close = target, .open = a };
static void run(struct ops *p) { p->close(); }
void start(void) { run(&o); }
