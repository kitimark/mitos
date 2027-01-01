// yes
#include "head.h"
#include <signal.h>
static void h(int s) { target(); }
void start(void) { struct sigaction sa; memset(&sa, 0, sizeof sa); sa.sa_handler = h; sigaction(SIGUSR1, &sa, 0); raise(SIGUSR1); }
