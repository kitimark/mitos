// yes
#include "head.h"
struct cmd { const char *name; void (*run)(int); };
static void a(int n) {}
static void b(int n) { target(); }
static const struct cmd cmds[] = { { "a", a }, { "b", b }, { 0, 0 } };
static void dispatch(const char *s) { for (const struct cmd *c = cmds; c->name; c++) if (!strcmp(c->name, s)) c->run(1); }
void start(void) { dispatch("b"); }
