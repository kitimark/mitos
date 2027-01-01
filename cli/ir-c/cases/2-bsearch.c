// yes 
#include "head.h"
struct cmd { const char *name; void (*run)(void); };
static void a(void) {} static void b(void) { target(); }
static const struct cmd cmds[] = { { "a", a }, { "b", b } };
static int cmp(const void *k, const void *c) { return strcmp(k, ((const struct cmd *)c)->name); }
void start(void) { const struct cmd *c = bsearch("b", cmds, 2, sizeof *cmds, cmp); if (c) c->run(); }
