// no 
#include "head.h"
struct v { void (*a)(void); void (*b)(void); char *name; };
static void ok(void) {}
static struct v *mk(void) { struct v *p = malloc(sizeof *p); p->a = ok; p->b = target; p->name = strdup("x"); return p; }
void start(void) { struct v *p = mk(); p->a(); printf("%s\n", p->name); free(p->name); free(p); }
