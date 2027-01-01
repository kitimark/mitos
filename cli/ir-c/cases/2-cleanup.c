// yes 
#include "head.h"
static void bye(int *p) { target(); }
void start(void) { __attribute__((cleanup(bye))) int x = 1; x++; }
