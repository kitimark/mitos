// no
#include "head.h"
static void work(void) { }
void start(void) { work(); }
//- b.c
#include "head.h"
static void work(void) { target(); }
void other(void) { work(); }
