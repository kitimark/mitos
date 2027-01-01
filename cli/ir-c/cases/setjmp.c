// yes
#include "head.h"
#include <setjmp.h>
static jmp_buf env;
static void deep(void) { longjmp(env, 1); }
void start(void) { if (setjmp(env) == 0) deep(); else target(); }
