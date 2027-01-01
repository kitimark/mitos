// yes
#include "head.h"
#define _GNU_SOURCE
#include <search.h>
#include <pthread.h>
struct work { void (*f)(void); };
static void *thread(void *p) { struct work *w = p; w->f(); return 0; }
void start(void) { pthread_t t; struct work w = { target }; pthread_create(&t, 0, thread, &w); pthread_join(t, 0); }
