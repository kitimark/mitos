// yes 
#include "head.h"
struct ops { int n; void (*go)(void); };
static void copy(char *d, const char *s, size_t n) { while (n--) *d++ = *s++; }
void start(void) { struct ops a = { 1, target }, b; copy((char *)&b, (char *)&a, sizeof a); b.go(); }
