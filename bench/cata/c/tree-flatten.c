/* bench/cata/c/tree-flatten.c — see tree-flatten.once */
#include "tree.h"
typedef struct L { long tag; long v; struct L *next; } L;
static inline L *nil(void) { L *c = palloc(3); c->tag = 0; return c; }
static inline L *cons(long v, L *n) { L *c = palloc(3); c->tag = 1; c->v = v; c->next = n; return c; }
#ifdef REC
static L *flO(T *t, L *acc) { if (!t->tag) { pfree(t, 4); return acc; } T *l = t->l; long v = t->v; L *r = flO(t->r, acc); pfree(t, 4); return flO(l, cons(v, r)); }
static L *flB(T *t, L *acc) { return t->tag ? flB(t->l, cons(t->v, flB(t->r, acc))) : acc; }
static long chkL(L *l) { if (!l->tag) { pfree(l, 3); return 0; } long r = chkL(l->next); long v = l->v; pfree(l, 3); return r * 31 + v; }
#else
/* reverse in-order (right to left) over an explicit stack, each payload pushed onto acc */
static L *flO(T *t, L *acc) {
  long sp = 0;
  for (;;) {
    while (t->tag) { TPUSH(sp, t); t = t->r; }
    pfree(t, 4);
    if (!sp) return acc;
    t = (T *)tstack[--sp]; acc = cons(t->v, acc); T *l = t->l; pfree(t, 4); t = l;
  }
}
static L *flB(T *t, L *acc) {
  long sp = 0;
  for (;;) {
    for (; t->tag; t = t->r) TPUSH(sp, t);
    if (!sp) return acc;
    t = (T *)tstack[--sp]; acc = cons(t->v, acc); t = t->l;
  }
}
static long chkL(L *l) {
  long sp = 0, r = 0;
  while (l->tag) { L *n = l->next; TPUSH(sp, l->v); pfree(l, 3); l = n; }
  pfree(l, 3);
  while (sp) r = r * 31 + tstack[--sp];
  return r;
}
#endif
#ifdef OWNED
static long run(T *t) { return chkL(flO(t, nil())); }
#else
static long run(T *t) { long a = chkL(flB(t, nil())); return a + 1000 * sumT(t); }
#endif
