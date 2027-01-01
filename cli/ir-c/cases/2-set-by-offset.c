// yes 
#include "head.h"
#include <stddef.h>
typedef void (*fn)(void); struct s { int a; fn f; };
static void put(void *p, size_t o, fn f) { *(fn *)((char *)p + o) = f; }
void start(void) { struct s *x = calloc(1, sizeof *x); put(x, offsetof(struct s, f), target); x->f(); }
