// no 
#include "head.h"
static inline void helper(int x) { if (x) puts("h"); }
struct io { void (*rd)(void); void (*wr)(void); };
static void rd(void) { helper(1); } static void wr(void) { target(); }
static struct io files[2] = { { rd, wr }, { rd, wr } };
static void each(struct io *f, int n) { while (n--) f[n].rd(); }
void start(void) { each(files, 2); }
