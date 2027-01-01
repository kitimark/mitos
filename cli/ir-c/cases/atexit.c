// yes
#include "head.h"
static void bye(void) { target(); }
void start(void) { atexit(bye); }
