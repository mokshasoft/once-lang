/* bench/cata/c/list-scan.c — see list-scan.once (result: total + chkL of the scan) */
#include "list.h"
#ifdef REC
static L *scanO(L *l, long *t) {
  if (!l->tag) { pfree(l, 3); *t = 0; return nil(); }
  long s; L *r = scanO(l->next, &s); long v = l->v; pfree(l, 3); *t = v + s; return cons(v + s, r);
}
static L *scanB(L *l, long *t) {
  if (!l->tag) { *t = 0; return nil(); }
  long s; L *r = scanB(l->next, &s); *t = l->v + s; return cons(l->v + s, r);
}
#else
/* owned: links reversed on the way down, payloads rewritten and links restored on the way back */
static L *scanO(L *l, long *t) {
  L *prev = 0;
  while (l->tag) { L *n = l->next; l->next = prev; prev = l; l = n; }
  L *after = l; long s = 0;                     /* l is the nil cell, kept as the terminator */
  while (prev) { L *p = prev->next; s += prev->v; prev->v = s; prev->next = after; after = prev; prev = p; }
  *t = s; return after;
}
/* borrowed: payloads on the traversal stack, the output built from its end (no hole needed) */
static L *scanB(L *l, long *t) {
  long sp = 0, s = 0;
  for (; l->tag; l = l->next) TPUSH(sp, l->v);
  L *out = nil();
  while (sp) { s += tstack[--sp]; out = cons(s, out); }
  *t = s; return out;
}
#endif
#ifdef OWNED
static long run(L *xs) { long t; L *o = scanO(xs, &t); return t + chkL(o); }
#else
static long run(L *xs) { long t; L *o = scanB(xs, &t); long a = t + chkL(o); return a + 1000 * sumL(xs); }
#endif
