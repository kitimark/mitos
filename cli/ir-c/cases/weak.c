// yes
#include "head.h"
__attribute__((weak)) void hook(void) { }
void start(void) { hook(); }
//- b.c
#include "head.h"
void hook(void) { target(); }
