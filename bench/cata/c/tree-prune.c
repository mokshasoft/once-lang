/* bench/cata/c/tree-prune.c — see tree-prune.once */
#include "tree.h"
#define CUT(v) ((v) % 3 == 0)
#ifdef REC
static T *prO(T *t) {
  if (!t->tag) { pfree(t, 4); return leaf(); }
  T *a = prO(t->l), *b = prO(t->r); long v = t->v; pfree(t, 4);
  if (CUT(v)) { freeT(a); freeT(b); return leaf(); }
  return node(a, v, b);
}
static T *prB(T *t) {
  if (!t->tag) return leaf();
  T *a = prB(t->l), *b = prB(t->r);
  if (CUT(t->v)) { freeT(a); freeT(b); return leaf(); }
  return node(a, t->v, b);
}
#else
/* pre-order (the cut children's results are dropped, so they need not be made):
 * owned, a cut node's subtrees freed and the node itself becomes the leaf in place */
static T *prO(T *t) {
  T *root = t; long sp = 0;
  for (;;) {
    while (t->tag) {
      if (CUT(t->v)) { freeT(t->l); freeT(t->r); t->tag = 0; break; }
      TPUSH(sp, t->r); t = t->l;
    }
    if (!sp) return root;
    t = (T *)tstack[--sp];
  }
}
static T *prB(T *t) {
  T *root, **hole = &root; long sp = 0;
  for (;;) {
    for (; t->tag && !CUT(t->v); t = t->l) {
      T *n = palloc(4); n->tag = 1; n->v = t->v; *hole = n;
      TPUSH(sp, t->r); TPUSH(sp, &n->r); hole = &n->l;
    }
    *hole = leaf();
    if (!sp) return root;
    hole = (T **)tstack[--sp]; t = (T *)tstack[--sp];
  }
}
#endif
#ifdef OWNED
static long run(T *t) { return chkT(prO(t)); }
#else
static long run(T *t) { long a = chkT(prB(t)); return a + 1000 * sumT(t); }
#endif
