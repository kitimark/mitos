// yes main
#include "head.h"
__attribute__((constructor)) static void early(void) { target(); }
void start(void) { }
