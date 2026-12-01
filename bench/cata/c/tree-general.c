/* bench/cata/c/tree-general.c — see tree-general.once */
#include "tree.h"
#define G(a, v, b) (((a) * (a) + (v) + 3 * (b)) % 1009)
#ifdef REC
static long genO(T *t) { if (!t->tag) { pfree(t, 4); return 0; } long a = genO(t->l), b = genO(t->r); long v = t->v; pfree(t, 4); return G(a, v, b); }
static long genB(T *t) { if (!t->tag) return 0; long a = genB(t->l), b = genB(t->r); return G(a, t->v, b); }
#else
GFOLD(genO, 1, 0, G(a, v, b))
GFOLD(genB, 0, 0, G(a, v, b))
#endif
#ifdef OWNED
static long run(T *t) { return genO(t); }
#else
static long run(T *t) { long a = genB(t); return a + 1000 * sumT(t); }
#endif
