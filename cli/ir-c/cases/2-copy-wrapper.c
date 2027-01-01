// yes 
#include "head.h"
struct ops { int n; void (*go)(void); };
static void copy(void *d, const void *s, size_t n) { memcpy(d, s, n); }
void start(void) { struct ops a = { 1, target }, b; copy(&b, &a, sizeof a); b.go(); }
