// yes 
#include "head.h"
union u { long v; void (*f)(void); };
static long wrap(void (*f)(void)) { return (long)f; }
void start(void) { union u x; x.v = wrap(target); x.f(); }
