// yes
#include "head.h"
union u { void (*v)(void); void (*i)(int); struct { void (*w)(void); } s; };
struct box { int tag; union u u; };
static void set(struct box *b) { b->u.s.w = target; }
static void run(struct box *b) { b->u.v(); }
void start(void) { struct box b = { 0 }; set(&b); run(&b); }
