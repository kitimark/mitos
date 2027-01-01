// yes 
#include "head.h"
#include <stddef.h>
typedef void (*fn)(void); struct s { int a; fn f; };
static void run(void *p, size_t o) { (*(fn *)((char *)p + o))(); }
void start(void) { struct s x = { 1, target }; run(&x, offsetof(struct s, f)); }
