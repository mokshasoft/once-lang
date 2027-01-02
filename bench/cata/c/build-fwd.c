/* SPDX-License-Identifier: AGPL-3.0-or-later
 * Copyright (C) 2025-2026 Jonas Claesson
 *
 * bench/cata/c/build-fwd.c — an ordered unfold (hand/build-fwd.s): [1 .. N] written first element
 * first by destination passing (each new cell stored into the previous cell's link, the last link
 * nil), then build.c's consumer, sumL (owned) % 256. OWNED/BORROWED: no difference.
 * TIMING: the TSC ticks around the loop alone, to fd 3 (hand/run.sh). */
#define LIST_OWN_MAIN
#include "list.h"

static L *ana_fwd(long n) {
  L *head, **hole = &head;
  for (long i = 1; i <= n; i++) {    /* inr: emit i, the next state i + 1 */
    L *c = palloc(CW); MKC(c); c->v = i;
    *hole = c; hole = &c->next;
  }
  *hole = nil();                     /* inl: the last hole */
  return head;
}

#ifdef TIMING
#include <x86intrin.h>
#include <unistd.h>
int main(void) {
  unsigned a; _mm_lfence(); unsigned long t0 = __rdtsc(); _mm_lfence();
  L *xs = ana_fwd(LIST_N); _mm_lfence(); unsigned long t1 = __rdtscp(&a); unsigned long d = t1 - t0;
  if (write(3, &d, sizeof d) < 0) { }
  return (int)(sumL(xs) % 256);
}
#else
int main(void) { return (int)(sumL(ana_fwd(LIST_N)) % 256); }
#endif
