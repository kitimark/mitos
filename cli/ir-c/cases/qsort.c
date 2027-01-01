// yes
#include "head.h"
static int cmp(const void *a, const void *b) { target(); return *(const int *)a - *(const int *)b; }
void start(void) { int v[3] = { 3, 1, 2 }; qsort(v, 3, sizeof *v, cmp); }
