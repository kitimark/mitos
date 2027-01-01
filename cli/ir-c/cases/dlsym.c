// yes
#include "head.h"
#include <dlfcn.h>
void start(void) { void (*f)(void); *(void **)&f = dlsym(RTLD_DEFAULT, "target"); f(); }
