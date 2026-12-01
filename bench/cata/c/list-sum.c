/* bench/cata/c/list-sum.c — see list-sum.once */
#include "list.h"
#ifdef OWNED
static long run(L *xs) { return sumL(xs); }
#else
static long run(L *xs) { long a = sumB(xs); return a + 1000 * sumL(xs); }
#endif
