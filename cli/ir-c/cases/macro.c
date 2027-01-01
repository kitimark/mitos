// yes
#include "head.h"
#define CALL(f, ...) do { if (f) f(__VA_ARGS__); } while (0)
#define OBJ_DO(o, m) CALL((o)->m, o)
struct obj { void (*go)(struct obj *); };
static void go(struct obj *o) { target(); }
void start(void) { struct obj x = { go }; OBJ_DO(&x, go); }
