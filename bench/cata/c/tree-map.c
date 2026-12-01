/* bench/cata/c/tree-map.c — see tree-map.once */
#include "tree.h"
#define F(v) ((v) * 3 + 1)
#ifdef REC
static T *mapO(T *t) { if (!t->tag) { pfree(t, 4); return leaf(); } T *a = mapO(t->l), *b = mapO(t->r); long v = t->v; pfree(t, 4); return node(a, F(v), b); }
static T *mapB(T *t) { return t->tag ? node(mapB(t->l), F(t->v), mapB(t->r)) : leaf(); }
#else
/* owned: in place, a worklist of nodes (any order), no allocation */
static T *mapO(T *t) {
  T *root = t; long sp = 0;
  for (;;) {
    for (; t->tag; t = t->l) { t->v = F(t->v); TPUSH(sp, t->r); }
    if (!sp) return root;
    t = (T *)tstack[--sp];
  }
}
/* borrowed: destination passing down the left links, (source, hole) pairs stacked for the right */
static T *mapB(T *t) {
  T *root, **hole = &root; long sp = 0;
  for (;;) {
    for (; t->tag; t = t->l) {
      T *n = palloc(4); n->tag = 1; n->v = F(t->v); *hole = n;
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
