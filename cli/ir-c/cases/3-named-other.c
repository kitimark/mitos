// no 
#include "head.h"
#include <ctype.h>
static int up(int c) { return toupper(c); }
static void map(char *s, int (*f)(int)) { for (; *s; s++) *s = f(*s); }
void other(void) { target(); }
void start(void) { char b[] = "abc"; map(b, up); puts(b); }
