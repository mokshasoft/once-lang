/* bench/cata/c/tree-height.c — see tree-height.once */
#include "tree.h"
#define H(a, b) ((a) < (b) ? (b) + 1 : (a) + 1)
#ifdef REC
static long hO(T *t) { if (!t->tag) { pfree(t, 4); return 0; } long a = hO(t->l), b = hO(t->r); pfree(t, 4); return H(a, b); }
static long hB(T *t) { if (!t->tag) return 0; long a = hB(t->l), b = hB(t->r); return H(a, b); }
#else
/* the rewrite: the deepest leaf's depth, a worklist of (node, depth), no pending results */
static long hO(T *t) {
  long sp = 0, best = 0, d = 0;
  for (;;) {
    while (t->tag) { T *l = t->l; d++; TPUSH(sp, t->r); TPUSH(sp, d); pfree(t, 4); t = l; }
    pfree(t, 4); if (d > best) best = d;
    if (!sp) return best;
    d = tstack[--sp]; t = (T *)tstack[--sp];
  }
}
static long hB(T *t) {
  long sp = 0, best = 0, d = 0;
  for (;;) {
    for (; t->tag; t = t->l) { d++; TPUSH(sp, t->r); TPUSH(sp, d); }
    if (d > best) best = d;
    if (!sp) return best;
    d = tstack[--sp]; t = (T *)tstack[--sp];
  }
}
#endif
#ifdef OWNED
static long run(T *t) { return hO(t); }
#else
static long run(T *t) { long a = hB(t); return a + 1000 * sumT(t); }
#endif
