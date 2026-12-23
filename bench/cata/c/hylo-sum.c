/* SPDX-License-Identifier: AGPL-3.0-or-later
 * Copyright (C) 2025-2026 Jonas Claesson
 *
 * bench/cata/c/hylo-sum.c — build.c fused with its consumer (hand/hylo-sum.s): the build loop's
 * accumulator carried as its sum, sumL (cons (n, acc)) = n + sumL acc; no list, no allocation.
 * N is hidden from gcc (an empty asm on n), else gcc folds the whole program to the constant
 * (main: `mov $16, %eax; ret`); -DFOLD lets it. OWNED/BORROWED, NULLNIL: no difference (no cells).
 * TIMING: the TSC ticks around the loop, to fd 3 (hand/run.sh). */
static long hylo(long n, long s) {
  for (;;) {
    if (n == 0) return s;            /* inl: the sum, for stop */
    s += n; n--;                     /* inr: the next state */
  }
}

static long start(void) {
  long n = LIST_N;
#ifndef FOLD
  __asm__ ("" : "+r"(n));
#endif
  return hylo(n, 0);
}

#ifdef TIMING
#include <x86intrin.h>
#include <unistd.h>
int main(void) {
  unsigned a; _mm_lfence(); unsigned long t0 = __rdtsc(); _mm_lfence();
  long s = start(); _mm_lfence(); unsigned long t1 = __rdtscp(&a); unsigned long d = t1 - t0;
  if (write(3, &d, sizeof d) < 0) { }
  return (int)(s % 256);
}
#else
int main(void) { return (int)(start() % 256); }
#endif
