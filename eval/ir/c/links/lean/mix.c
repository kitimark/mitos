#include <lean/lean.h>
#include <stdio.h>
extern lean_object *lean_side(uint32_t n);
static void deep(void) { puts("HIT"); fflush(stdout); }
lean_object *mix_up(uint32_t n) { deep(); return lean_side(n * 2); }
