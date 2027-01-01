// no 
#include "head.h"
enum tok { A, B };
struct p { const char *s; int (*next)(struct p *); void (*err)(struct p *); };
static int nx(struct p *p) { return *p->s++; }
static void er(struct p *p) { target(); }
static int sum(struct p *p) { int c, n = 0; while ((c = p->next(p))) n += c; return n; }
void start(void) { struct p p = { "abc", nx, er }; printf("%d\n", sum(&p)); }
void other(struct p *p) { p->err(p); }
