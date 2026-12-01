/* bench/cata/c/tree-mirror.c — see tree-mirror.once */
#include "tree.h"
#ifdef REC
static T *mirO(T *t) { if (!t->tag) { pfree(t, 4); return leaf(); } T *a = mirO(t->l), *b = mirO(t->r); long v = t->v; pfree(t, 4); return node(b, v, a); }
static T *mirB(T *t) { return t->tag ? node(mirB(t->r), t->v, mirB(t->l)) : leaf(); }
#else
/* owned: two links exchanged per node in place */
static T *mirO(T *t) {
  T *root = t; long sp = 0;
  for (;;) {
    while (t->tag) { T *l = t->l; t->l = t->r; t->r = l; TPUSH(sp, t->l); t = l; }
    if (!sp) return root;
    t = (T *)tstack[--sp];
  }
}
static T *mirB(T *t) {
  T *root, **hole = &root; long sp = 0;
  for (;;) {
    for (; t->tag; t = t->l) {
      T *n = palloc(4); n->tag = 1; n->v = t->v; *hole = n;
      TPUSH(sp, t->r); TPUSH(sp, &n->l); hole = &n->r;
    }
    *hole = leaf();
    if (!sp) return root;
    hole = (T **)tstack[--sp]; t = (T *)tstack[--sp];
  }
}
#endif
#ifdef OWNED
static long run(T *t) { return chkT(mirO(t)); }
#else
static long run(T *t) { long a = chkT(mirB(t)); return a + 1000 * sumT(t); }
#endif
