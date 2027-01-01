// yes
#include "head.h"
typedef void (*fn)(void);
void start(void) { fn f = target, g; char b[sizeof f]; for (unsigned i = 0; i < sizeof f; i++) b[i] = ((char *)&f)[i]; for (unsigned i = 0; i < sizeof f; i++) ((char *)&g)[i] = b[i]; g(); }
