/* bench/cata/c/list-mapw.c — see list-mapw.once */
#include "list.h"
#ifdef NULLNIL
typedef struct W { long a, b; struct W *next; } W;
#define WW 3
#define WISC(w) ((w) != 0)
#define WMK(w) ((void)0)
#define WFREE(p) do { if (p) pfree((p), WW); } while (0)
static inline W *nilW(void) { return 0; }
#else
typedef struct W { long tag, a, b; struct W *next; } W;
#define WW 4
#define WISC(w) ((w)->tag)
#define WMK(w) ((w)->tag = 1)
#define WFREE(p) pfree((p), WW)
static inline W *nilW(void) { W *c = palloc(WW); c->tag = 0; return c; }
#endif
static inline W *consW(long a, long b, W *n) { W *c = palloc(WW); WMK(c); c->a = a; c->b = b; c->next = n; return c; }
#define F(x) ((x) * 3 + 1)
#define G(r, a, b) ((r) * 31 + (a) + 7 * (b))
#ifdef REC
static W *mapO(L *l) { if (!ISC(l)) { PFREE(l); return nilW(); } W *r = mapO(l->next); long v = l->v; PFREE(l); return consW(F(v), v, r); }
static W *mapB(L *l) { return ISC(l) ? consW(F(l->v), l->v, mapB(l->next)) : nilW(); }
static long chkW(W *w) { if (!WISC(w)) { WFREE(w); return 0; } long r = chkW(w->next); long a = w->a, b = w->b; WFREE(w); return G(r, a, b); }
#else
/* owned: destination passing, each old cell freed as its larger successor is made */
static W *mapO(L *l) {
  W *head, **hole = &head;
  while (ISC(l)) { L *n = l->next; long v = l->v; PFREE(l); W *c = palloc(WW); WMK(c); c->a = F(v); c->b = v; *hole = c; hole = &c->next; l = n; }
  PFREE(l); *hole = nilW(); return head;
}
static W *mapB(L *l) {
  W *head, **hole = &head;
  for (; ISC(l); l = l->next) { W *c = palloc(WW); WMK(c); c->a = F(l->v); c->b = l->v; *hole = c; hole = &c->next; }
  *hole = nilW(); return head;
}
static long chkW(W *w) {
  long sp = 0, r = 0;
  while (WISC(w)) { W *n = w->next; TPUSH(sp, w->a); TPUSH(sp, w->b); WFREE(w); w = n; }
  WFREE(w);
  while (sp) { long b = tstack[--sp]; long a = tstack[--sp]; r = G(r, a, b); }
  return r;
}
#endif
#ifdef OWNED
static long run(L *xs) { return chkW(mapO(xs)); }
#else
static long run(L *xs) { long a = chkW(mapB(xs)); return a + 1000 * sumL(xs); }
#endif
