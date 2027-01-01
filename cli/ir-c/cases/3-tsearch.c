// yes 
#include "head.h"
#include <search.h>
struct item { int k; void (*f)(void); };
static int cmp(const void *a, const void *b) { return ((const struct item *)a)->k - ((const struct item *)b)->k; }
static void visit(const void *n, VISIT v, int d) { if (v == leaf) (*(struct item *const *)n)->f(); }
void start(void) { static struct item x = { 1, target }; void *root = 0; tsearch(&x, &root, cmp); twalk(root, visit); }
