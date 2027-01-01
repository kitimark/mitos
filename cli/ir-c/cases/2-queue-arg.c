// yes 
#include "head.h"
struct task { void (*f)(void *); void *arg; struct task *next; };
struct job { int id; void (*done)(void); };
static struct task *head;
static void work(void *p) { struct job *j = p; j->done(); }
static void post(void (*f)(void *), void *arg) { struct task *t = malloc(sizeof *t); *t = (struct task){ f, arg, head }; head = t; }
void start(void) { struct job *j = malloc(sizeof *j); j->id = 1; j->done = target; post(work, j); while (head) { struct task *t = head; head = t->next; t->f(t->arg); free(t); } free(j); }
