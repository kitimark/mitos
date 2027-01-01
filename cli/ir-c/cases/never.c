// no
#include "head.h"
static void other(void) { puts("x"); }
void unused(void) { target(); }
void start(void) { other(); }
