// no
#include "head.h"
__attribute__((weak)) void hook(void) { target(); }
void start(void) { hook(); }
//- b.c
#include "head.h"
void hook(void) { }
