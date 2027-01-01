// yes 
#include "head.h"
struct ev { int kind; union { struct { void (*cb)(void *); void *arg; } call; int num; } u; };
static void hit(void *p) { target(); }
static void fire(struct ev *e) { if (e->kind == 1) e->u.call.cb(e->u.call.arg); }
void start(void) { struct ev e = { 1, { .call = { hit, 0 } } }; fire(&e); }
