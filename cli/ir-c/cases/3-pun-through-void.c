// yes 
#include "head.h"
struct a { int k; void (*f)(void); }; struct b { int k; void (*g)(void); };
static void run(void *p) { struct b *x = p; x->g(); }
void start(void) { struct a v = { 1, target }; run(&v); }
