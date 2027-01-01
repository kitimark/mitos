// yes
#include "head.h"
#include <stdint.h>
static uintptr_t keep;
void start(void) { keep = (uintptr_t)target; ((void (*)(void))keep)(); }
