/* bench/cata/c/tree-prune.c — see tree-prune.once */
#include "tree.h"
#define CUT(v) ((v) % 3 == 0)
#ifdef REC
static T *prO(T *t) {
  if (!ISC(t)) { TFREE(t); return leaf(); }
  T *a = prO(t->l), *b = prO(t->r); long v = t->v; TFREE(t);
  if (CUT(v)) { freeT(a); freeT(b); return leaf(); }
  return node(a, v, b);
}
static T *prB(T *t) {
  if (!ISC(t)) return leaf();
  T *a = prB(t->l), *b = prB(t->r);
  if (CUT(t->v)) { freeT(a); freeT(b); return leaf(); }
  return node(a, t->v, b);
}
#else
/* pre-order (the cut children's results are dropped, so they need not be made):
 * owned, a cut node's subtrees freed and the node itself becomes the leaf in place */
#ifdef NULLNIL
/* a null leaf: a cut node is freed and the link that held it nulled (a worklist of links) */
static T *prO(T *t) {
  T *root = t, **hole = &root; long sp = 0;
  for (;;) {
    while ((t = *hole)) {
      if (CUT(t->v)) { freeT(t->l); freeT(t->r); TFREE(t); *hole = 0; break; }
      TPUSH(sp, &t->r); hole = &t->l;
    }
    if (!sp) return root;
    hole = (T **)tstack[--sp];
  }
}
#else
static T *prO(T *t) {
  T *root = t; long sp = 0;
  for (;;) {
    while (ISC(t)) {
      if (CUT(t->v)) { freeT(t->l); freeT(t->r); t->tag = 0; break; }
      TPUSH(sp, t->r); t = t->l;
    }
    if (!sp) return root;
    t = (T *)tstack[--sp];
  }
}
#endif
static T *prB(T *t) {
  T *root, **hole = &root; long sp = 0;
  for (;;) {
    for (; ISC(t) && !CUT(t->v); t = t->l) {
      T *n = palloc(TW); MKC(n); n->v = t->v; *hole = n;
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
