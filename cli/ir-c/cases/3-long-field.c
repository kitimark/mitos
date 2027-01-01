// yes 
#include "head.h"
struct s { long v; }; 
static long wrap(void (*f)(void)) { return (long)f; }
void start(void) { struct s x; x.v = wrap(target); long y = x.v; ((void (*)(void))y)(); }
