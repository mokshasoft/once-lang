/* bench/cata/c/list-mapf.c — see list-mapf.once */
#include "list.h"
static long g(long x) { return sumL(cons(x, cons(7, nil()))); }
#define F(a) g(a)
#include "list-map.c"
