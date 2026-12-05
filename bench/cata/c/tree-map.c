/* bench/cata/c/tree-map.c — see tree-map.once */
#include "tree.h"
#define F(v) ((v) * 3 + 1)
#ifdef REC
static T *mapO(T *t) { if (!ISC(t)) { TFREE(t); return leaf(); } T *a = mapO(t->l), *b = mapO(t->r); long v = t->v; TFREE(t); return node(a, F(v), b); }
static T *mapB(T *t) { return ISC(t) ? node(mapB(t->l), F(t->v), mapB(t->r)) : leaf(); }
#else
/* owned: in place, a worklist of nodes (any order), no allocation */
static T *mapO(T *t) {
  T *root = t; long sp = 0;
  for (;;) {
    for (; ISC(t); t = t->l) { t->v = F(t->v); TPUSH(sp, t->r); }
    if (!sp) return root;
    t = (T *)tstack[--sp];
  }
}
/* borrowed: destination passing down the left links, (source, hole) pairs stacked for the right */
static T *mapB(T *t) {
  T *root, **hole = &root; long sp = 0;
  for (;;) {
    for (; ISC(t); t = t->l) {
      T *n = palloc(TW); MKC(n); n->v = F(t->v); *hole = n;
      TPUSH(sp, t->r); TPUSH(sp, &n->r); hole = &n->l;
    }
    *hole = leaf();
    if (!sp) return root;
    hole = (T **)tstack[--sp]; t = (T *)tstack[--sp];
  }
}
#endif
#ifdef OWNED
static long run(T *t) { return chkT(mapO(t)); }
#else
static long run(T *t) { long a = chkT(mapB(t)); return a + 1000 * sumT(t); }
#endif
