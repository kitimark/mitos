// yes 
#include "head.h"
struct ev { void (*cb)(void *); void *arg; }; static struct ev ring[8]; static unsigned h, t;
static void hit(void *p) { target(); }
static void push(struct ev e) { ring[h++ % 8] = e; }
static int pop(struct ev *e) { if (h == t) return 0; *e = ring[t++ % 8]; return 1; }
void start(void) { push((struct ev){ hit, 0 }); struct ev e; while (pop(&e)) e.cb(e.arg); }
