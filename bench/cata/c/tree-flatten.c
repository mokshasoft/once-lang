/* bench/cata/c/tree-flatten.c — see tree-flatten.once */
#include "tree.h"
#ifdef NULLNIL
typedef struct L { long v; struct L *next; } L;
#define LW 2
#define LFREE(p) do { if (p) pfree((p), LW); } while (0)
static inline L *nil(void) { return 0; }
#else
typedef struct L { long tag; long v; struct L *next; } L;
#define LW 3
#define LFREE(p) pfree((p), LW)
static inline L *nil(void) { L *c = palloc(LW); ISC(c) = 0; return c; }
#endif
static inline L *cons(long v, L *n) { L *c = palloc(LW); MKC(c); c->v = v; c->next = n; return c; }
#ifdef REC
static L *flO(T *t, L *acc) { if (!ISC(t)) { TFREE(t); return acc; } T *l = t->l; long v = t->v; L *r = flO(t->r, acc); TFREE(t); return flO(l, cons(v, r)); }
static L *flB(T *t, L *acc) { return ISC(t) ? flB(t->l, cons(t->v, flB(t->r, acc))) : acc; }
static long chkL(L *l) { if (!ISC(l)) { LFREE(l); return 0; } long r = chkL(l->next); long v = l->v; LFREE(l); return r * 31 + v; }
#else
/* reverse in-order (right to left) over an explicit stack, each payload pushed onto acc */
static L *flO(T *t, L *acc) {
  long sp = 0;
  for (;;) {
    while (ISC(t)) { TPUSH(sp, t); t = t->r; }
    TFREE(t);
    if (!sp) return acc;
    t = (T *)tstack[--sp]; acc = cons(t->v, acc); T *l = t->l; TFREE(t); t = l;
  }
}
static L *flB(T *t, L *acc) {
  long sp = 0;
  for (;;) {
    for (; ISC(t); t = t->r) TPUSH(sp, t);
    if (!sp) return acc;
    t = (T *)tstack[--sp]; acc = cons(t->v, acc); t = t->l;
  }
}
static long chkL(L *l) {
  long sp = 0, r = 0;
  while (ISC(l)) { L *n = l->next; TPUSH(sp, l->v); LFREE(l); l = n; }
  LFREE(l);
  while (sp) r = r * 31 + tstack[--sp];
  return r;
}
#endif
#ifdef OWNED
static long run(T *t) { return chkL(flO(t, nil())); }
#else
static long run(T *t) { long a = chkL(flB(t, nil())); return a + 1000 * sumT(t); }
#endif
