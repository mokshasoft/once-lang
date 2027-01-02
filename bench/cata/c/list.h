/* SPDX-License-Identifier: AGPL-3.0-or-later
 * Copyright (C) 2025-2026 Jonas Claesson
 *
 * bench/cata/c/list.h — the list half of the C suite: cells laid out as Once's
 * (tag, payload, link) — or, with -DNULLNIL, the null-nil 2-word layout — the build of [1 .. LIST_N], and the consumers of
 * list.prelude.once (sumL, chkL consume their input; sumB only reads it).
 * REC: each cata a recursive function (the general cata); else the loop forms. */
#include "pool.h"

#ifdef NULLNIL
/* the layout a C programmer writes: nil the null pointer, a cons cell 2 words (payload, link).
 * PFREE's null test folds away wherever gcc knows the pointer (in and after `while (ISC(l))`). */
typedef struct L { long v; struct L *next; } L;
#define CW 2
#define ISC(l) ((l) != 0)
#define MKC(n) ((void)0)
#define PFREE(p) do { if (p) pfree((p), CW); } while (0)
static inline L *nil(void) { return 0; }
#else
/* Once's layout today: (tag, payload, link), nil a cell */
typedef struct L { long tag; long v; struct L *next; } L;
#define CW 3
#define ISC(l) ((l)->tag)
#define MKC(n) ((n)->tag = 1)
#define PFREE(p) pfree((p), CW)
static inline L *nil(void) { L *c = palloc(CW); c->tag = 0; return c; }
#endif
static inline L *cons(long v, L *n) { L *c = palloc(CW); MKC(c); c->v = v; c->next = n; return c; }

#ifndef LIST_V
#define LIST_V(i) (i)                 /* the i-th element (bench/sort: a pseudo-random one) */
#endif
static L *build(void) { L *l = nil(); for (long i = LIST_N; i > 0; i--) l = cons(LIST_V(i), l); return l; }

#ifdef REC
static long sumL(L *l) {
  if (!ISC(l)) { PFREE(l); return 0; }
  long r = sumL(l->next); long v = l->v; PFREE(l); return v + r;
}
static long sumB(L *l) { return ISC(l) ? l->v + sumB(l->next) : 0; }
static long chkL(L *l) {
  if (!ISC(l)) { PFREE(l); return 0; }
  long r = chkL(l->next); long v = l->v; PFREE(l); return r * 31 + v;
}
static void freeL(L *l) { if (ISC(l)) freeL(l->next); PFREE(l); }
#else
static long sumL(L *l) {             /* associative: front to back */
  long s = 0;
  while (ISC(l)) { L *n = l->next; s += l->v; PFREE(l); l = n; }
  PFREE(l); return s;
}
static long sumB(L *l) { long s = 0; for (; ISC(l); l = l->next) s += l->v; return s; }
static long chkL(L *l) {             /* general: payloads down onto the stack, folded back */
  long sp = 0, r = 0;
  while (ISC(l)) { L *n = l->next; TPUSH(sp, l->v); PFREE(l); l = n; }
  PFREE(l);
  while (sp) r = r * 31 + tstack[--sp];
  return r;
}
static void freeL(L *l) { while (ISC(l)) { L *n = l->next; PFREE(l); l = n; } PFREE(l); }
#endif

#ifndef LIST_OWN_MAIN   /* build.c: a main of its own (the `ana` row) */
static long run(L *xs);
#ifdef TIMING
/* the row alone: TSC ticks around run, written to fd 3 (hand/run.sh) */
#include <x86intrin.h>
#include <unistd.h>
int main(void) {
  void *in = build(); unsigned a; _mm_lfence(); unsigned long t0 = __rdtsc(); _mm_lfence();
  long r = run(in); _mm_lfence(); unsigned long t1 = __rdtscp(&a); unsigned long d = t1 - t0;
  if (write(3, &d, sizeof d) < 0) { }
  return (int)(r % 256);
}
#else
int main(void) { return (int)(run(build()) % 256); }
#endif
#endif
