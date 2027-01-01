// no
#include "head.h"
struct node { struct node *next; void (*f)(void *); void *arg; };
static struct node *head;
static void push(void (*f)(void *), void *a) { struct node *n = malloc(sizeof *n); n->f = f; n->arg = a; n->next = head; head = n; }
static void miss(void *a) { }
void other(void) { target(); }
void start(void) { push(miss, 0); for (struct node *n = head; n; n = n->next) n->f(n->arg); free(head); }
