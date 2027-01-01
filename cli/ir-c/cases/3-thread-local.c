// yes 
#include "head.h"
static __thread void (*cur)(void);
static void enter(void) { cur = target; }
void start(void) { enter(); cur(); }
