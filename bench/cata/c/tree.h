/* SPDX-License-Identifier: AGPL-3.0-or-later
 * Copyright (C) 2025-2026 Jonas Claesson
 *
 * bench/cata/c/tree.h — the tree half of the C suite: cells (tag, l, v, r) — or, with -DNULLNIL,
 * a null leaf and 3-word nodes — the
 * grower of tree.prelude.once ((A, B) ↦ (node A k B, node B 2k A), the doubled
 * children copied), and its consumers (sumT and chkT consume, sumB reads).
 * REC: each cata a recursive function; else the loop forms over an explicit stack. */
#include "pool.h"

#ifdef NULLNIL
/* the layout a C programmer writes: a leaf the null pointer, a node 3 words (l, v, r) */
typedef struct T { struct T *l; long v; struct T *r; } T;
#define TW 3
#define ISC(t) ((t) != 0)
#define MKC(n) ((void)0)
#define TFREE(p) do { if (p) pfree((p), TW); } while (0)
static inline T *leaf(void) { return 0; }
#else
/* Once's layout today: (tag, l, v, r), a leaf a cell */
typedef struct T { long tag; struct T *l; long v; struct T *r; } T;
#define TW 4
#define ISC(t) ((t)->tag)
#define MKC(n) ((n)->tag = 1)
#define TFREE(p) pfree((p), TW)
static inline T *leaf(void) { T *c = palloc(TW); c->tag = 0; return c; }
#endif
static inline T *node(T *l, long v, T *r) { T *c = palloc(TW); MKC(c); c->l = l; c->v = v; c->r = r; return c; }
static T *copyT(T *t) { return ISC(t) ? node(copyT(t->l), t->v, copyT(t->r)) : leaf(); }
static void freeT_rec(T *t) { if (ISC(t)) { freeT_rec(t->l); freeT_rec(t->r); } TFREE(t); }

static T *build(void) {
  T *a = leaf(), *b = leaf(); long k = 1;
  for (int i = 0; i < TREE_D; i++) { T *a2 = node(a, k, b); T *b2 = node(copyT(b), k * 2, copyT(a)); a = a2; b = b2; k++; }
  freeT_rec(b); return a;
}

/* a general fold over an explicit stack of frames (node, visit, left result): the
 * shape D517 2. reserves one region for. OWN: free each cell once its children are done. */
typedef struct { T *n; long a; long st; } Fr;
static Fr frames[4096];
#define GFOLD(name, OWN, LEAF, COMB)                                              \
  static long name(T *t) {                                                        \
    long sp = 0, res;                                                             \
    for (;;) {                                                                    \
      while (ISC(t)) {                                                            \
        if (__builtin_expect(sp == 4096, 0)) abort();                             \
        frames[sp].n = t; frames[sp].st = 0; sp++; t = t->l;                      \
      }                                                                           \
      res = (LEAF); if (OWN) TFREE(t);                                         \
      for (;;) {                                                                  \
        if (!sp) return res;                                                      \
        Fr *f = &frames[sp - 1];                                                  \
        if (!f->st) { f->a = res; f->st = 1; t = f->n->r; break; }                \
        { long a = f->a, v = f->n->v, b = res; res = (COMB); }                    \
        if (OWN) pfree(f->n, 4);                                                  \
        sp--;                                                                     \
      }                                                                           \
    }                                                                             \
  }

#ifdef REC
static long sumT(T *t) { if (!ISC(t)) { TFREE(t); return 0; } long a = sumT(t->l), b = sumT(t->r); long v = t->v; TFREE(t); return a + (v + b); }
static long sumB(T *t) { return ISC(t) ? sumB(t->l) + (t->v + sumB(t->r)) : 0; }
static long chkT(T *t) { if (!ISC(t)) { TFREE(t); return 0; } long a = chkT(t->l), b = chkT(t->r); long v = t->v; TFREE(t); return a * 3 + v + b * 7; }
static void freeT(T *t) { freeT_rec(t); }
#else
/* associative-commutative: a worklist of nodes, no pending results */
static long sumT(T *t) {
  long sp = 0, s = 0;
  for (;;) {
    while (ISC(t)) { s += t->v; T *l = t->l; TPUSH(sp, t->r); TFREE(t); t = l; }
    TFREE(t);
    if (!sp) return s;
    t = (T *)tstack[--sp];
  }
}
static long sumB(T *t) {
  long sp = 0, s = 0;
  for (;;) {
    for (; ISC(t); t = t->l) { s += t->v; TPUSH(sp, t->r); }
    if (!sp) return s;
    t = (T *)tstack[--sp];
  }
}
GFOLD(chkT, 1, 0, a * 3 + v + b * 7)
/* its own stack: a free may run inside another traversal (tree-prune's cut) */
static T *fstack[4096];
static void freeT(T *t) {
  long sp = 0;
  for (;;) {
    while (ISC(t)) { T *l = t->l; if (__builtin_expect(sp == 4096, 0)) abort(); fstack[sp++] = t->r; TFREE(t); t = l; }
    TFREE(t);
    if (!sp) return;
    t = fstack[--sp];
  }
}
#endif

static long run(T *t);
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
