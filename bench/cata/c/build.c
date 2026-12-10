/* SPDX-License-Identifier: AGPL-3.0-or-later
 * Copyright (C) 2025-2026 Jonas Claesson
 *
 * bench/cata/c/build.c — the `ana` row (hand/build.s): the build loop of list.main.once in C.
 * step (n, acc) = n == 0 ? inl (stop acc) : inr (n - 1, cons (n, acc)); stop = sumL (owned) % 256.
 * The state in locals, the step's case the loop test, the cell allocated and written in the loop:
 * what a C programmer writes for `ana step`. OWNED/BORROWED: no difference (the run consumes).
 * TIMING: the TSC ticks around the loop alone, to fd 3 (hand/run.sh). */
#define LIST_OWN_MAIN
#include "list.h"

static L *ana(long n, L *acc) {
  for (;;) {
    if (n == 0) return acc;          /* inl: the loop's result, for stop */
    acc = cons(n, acc); n--;         /* inr: the next state */
  }
}

#ifdef TIMING
#include <x86intrin.h>
#include <unistd.h>
int main(void) {
  unsigned a; _mm_lfence(); unsigned long t0 = __rdtsc(); _mm_lfence();
  L *xs = ana(LIST_N, nil()); _mm_lfence(); unsigned long t1 = __rdtscp(&a); unsigned long d = t1 - t0;
  if (write(3, &d, sizeof d) < 0) { }
  return (int)(sumL(xs) % 256);
}
#else
int main(void) { return (int)(sumL(ana(LIST_N, nil())) % 256); }
#endif
