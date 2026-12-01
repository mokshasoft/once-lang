/* SPDX-License-Identifier: AGPL-3.0-or-later
 * Copyright (C) 2025-2026 Jonas Claesson
 *
 * bench/cata/c/list.h — the list half of the C suite: cells laid out as Once's
 * (tag, payload, link), the build of [1 .. LIST_N], and the consumers of
 * list.prelude.once (sumL, chkL consume their input; sumB only reads it).
 * REC: each cata a recursive function (the general cata); else the loop forms. */
#include "pool.h"

typedef struct L { long tag; long v; struct L *next; } L;

static inline L *nil(void) { L *c = palloc(3); c->tag = 0; return c; }
static inline L *cons(long v, L *n) { L *c = palloc(3); c->tag = 1; c->v = v; c->next = n; return c; }

static L *build(void) { L *l = nil(); for (long i = LIST_N; i > 0; i--) l = cons(i, l); return l; }

#ifdef REC
static long sumL(L *l) {
  if (!l->tag) { pfree(l, 3); return 0; }
  long r = sumL(l->next); long v = l->v; pfree(l, 3); return v + r;
}
static long sumB(L *l) { return l->tag ? l->v + sumB(l->next) : 0; }
static long chkL(L *l) {
  if (!l->tag) { pfree(l, 3); return 0; }
  long r = chkL(l->next); long v = l->v; pfree(l, 3); return r * 31 + v;
}
static void freeL(L *l) { if (l->tag) freeL(l->next); pfree(l, 3); }
#else
static long sumL(L *l) {             /* associative: front to back */
  long s = 0;
  while (l->tag) { L *n = l->next; s += l->v; pfree(l, 3); l = n; }
  pfree(l, 3); return s;
}
static long sumB(L *l) { long s = 0; for (; l->tag; l = l->next) s += l->v; return s; }
static long chkL(L *l) {             /* general: payloads down onto the stack, folded back */
  long sp = 0, r = 0;
  while (l->tag) { L *n = l->next; TPUSH(sp, l->v); pfree(l, 3); l = n; }
  pfree(l, 3);
  while (sp) r = r * 31 + tstack[--sp];
  return r;
}
static void freeL(L *l) { while (l->tag) { L *n = l->next; pfree(l, 3); l = n; } pfree(l, 3); }
#endif

static long run(L *xs);
int main(void) { return (int)(run(build()) % 256); }
