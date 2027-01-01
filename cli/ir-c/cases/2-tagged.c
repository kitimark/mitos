// yes 
#include "head.h"
#include <stdint.h>
typedef void (*fn)(void);
struct box { uintptr_t v; };
static __attribute__((aligned(16))) void hit(void) { target(); }
void start(void) { struct box b = { (uintptr_t)hit | 1 }; if (b.v & 1) ((fn)(b.v & ~(uintptr_t)1))(); }
