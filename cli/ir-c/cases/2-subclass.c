// yes 
#include "head.h"
struct file; struct methods { void (*close)(struct file *); };
struct file { const struct methods *m; };
struct unixfile { const struct methods *m; int fd; };
static void uclose(struct file *f) { target(); }
static const struct methods um = { uclose };
static int open_(void *env, struct file *f) { struct unixfile *u = (struct unixfile *)f; u->m = &um; return 0; }
struct vfs { int size; int (*open)(void *, struct file *); };
static struct vfs v = { sizeof(struct unixfile), open_ };
void start(void) { struct vfs *p = &v; struct file *f = malloc(p->size); p->open(0, f); f->m->close(f); }
