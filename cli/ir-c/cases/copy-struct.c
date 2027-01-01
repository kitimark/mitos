// yes
#include "head.h"
struct ops { int n; void (*go)(void); };
static const struct ops base = { 1, target };
void start(void) { struct ops a = base, b, *h = malloc(sizeof *h); memcpy(&b, &a, sizeof b); *h = b; h->go(); }
