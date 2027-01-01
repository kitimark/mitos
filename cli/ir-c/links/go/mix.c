#include "mix.h"
#include "_cgo_export.h"
#include <stdio.h>
static void deep(void) { puts("HIT deep"); fflush(stdout); }
int mix_up(int n) { deep(); return goSide(n * 2); }
void each(op f, void *p) { f(p); }
void quiet(void) { puts("quiet"); fflush(stdout); }
