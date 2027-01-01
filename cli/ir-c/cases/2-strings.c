// no 
#include "head.h"
static void run(char **v) { for (; *v; v++) puts(*v); }
void other(void) { target(); }
void start(void) { char *v[] = { "a", strdup("b"), 0 }; run(v); void (*f)(void) = 0; void (**p)(void) = &f; if (*p) (*p)(); }
