// yes 
#include "head.h"
union u { void *p; struct { void (*w)(void); } s; };
static void set(union u *b) { b->s.w = target; }
static void run(union u *b) { ((void (*)(void))b->p)(); }
void start(void) { union u b; set(&b); run(&b); }
