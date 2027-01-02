typedef void (*op)(void *);
int mix_up(int n);
void each(op f, void *p);
void quiet(void);
