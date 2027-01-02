/* bench/cata/c/tree-sum.c — see tree-sum.once */
#include "tree.h"
#ifdef OWNED
static long run(T *t) { return sumT(t); }
#else
static long run(T *t) { long a = sumB(t); return a + 1000 * sumT(t); }
#endif
