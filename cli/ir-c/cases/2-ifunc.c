// yes 
#include "head.h"
static void fast(void) { target(); }
static void *pick(void) { return fast; }
void go(void) __attribute__((ifunc("pick")));
void start(void) { go(); }
