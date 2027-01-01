// yes
#include "head.h"
#include <signal.h>
static void h(int s) { target(); }
void start(void) { signal(SIGUSR1, h); raise(SIGUSR1); }
