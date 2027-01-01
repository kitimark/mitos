// yes
#include "head.h"
static void work(void) { target(); }
void start(void) { work(); }
//- b.c
static void work(void) { }
void other(void) { work(); }
