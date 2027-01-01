// yes
#include "head.h"
static void real(void) { target(); }
void nick(void) __attribute__((alias("real")));
void start(void) { nick(); }
