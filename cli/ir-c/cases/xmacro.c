// yes
#include "head.h"
#define LIST X(red) X(green) X(blue)
#define X(n) static void do_##n(void) { if (!strcmp(#n, "green")) target(); }
LIST
#undef X
enum {
#define X(n) id_##n,
LIST
#undef X
};
static void (*const dos[])(void) = {
#define X(n) [id_##n] = do_##n,
LIST
#undef X
};
static void run(int i) { dos[i](); }
void start(void) { run(id_green); }
