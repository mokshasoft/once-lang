# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/cata/hand/build.s — the `ana` row (plan 0.159 T4c row 3): the build loop of
# bench/cata/list.main.once by hand, x86_64, the null-nil layout:
#
#   step p = case (next p) (stop p) (fst p == 0)       -- inl: stop, inr: next
#   next p = inr (fst p - 1, In (inr (fst p, snd p)))   -- the cell written in the loop
#   stop p = inl (run (snd p) % 256)                    -- run = sumL, owned (list-sum's)
#   main   = exit . ana step . (\_ -> (N, In (inl unit)))
#
# The codegen it targets: the state (n, acc) in registers (%rcx, %rax) across rounds; step's `case`
# the loop's branch; `inr` a jump back to the head; `In` an in-loop allocate-and-write (no step
# closure, no state pair in memory). The rounds are the linear core's own (`liter`: one round per
# iteration, build-target.md §0). `stop` runs once, after the loop. Variants (`ASX=--defsym X=1`):
#   (default)  the head test rotated to the bottom: `dec` sets the flags the next round's case reads
#              (n - 1 == 0 is the next round's `fst p == 0`), so a round is 13 instructions:
#              alloc 8 (free list tried first, then the bump), 2 stores, 1 move, dec, jnz.
#   TOPTEST    the literal shape: the case at the head, `inr` a `jmp` back (15 per round).
#   SPLITFL    the loop versioned on the free list: while it holds cells, pop; once it is empty
#              the round frees nothing, so it stays empty and the rest runs a bump-only loop
#              (alloc 4: mov, add, cmp, ja; 9 per round).
# TIMING: the TSC ticks around the loop alone (the `ana`, not `stop`), to fd 3, as run.sh reads.
.set OWN_MAIN, 1
.include "list-common.s"

# dst <- a 2-word cell from the bump alone (the free list known empty), the room check on it
.macro BUMP2 dst
    movq %r15, \dst
    addq $16, %r15
    cmpq %rsp, %r15
    ja once_exhausted
.endm

.macro TSC_START
.ifdef TIMING
    lfence
    rdtsc
    lfence
    shlq $32, %rdx
    orq %rax, %rdx
    pushq %rdx
.endif
.endm

.macro TSC_STOP                 # %rax (the loop's result) kept
.ifdef TIMING
    pushq %rax
    rdtscp
    lfence
    shlq $32, %rdx
    orq %rax, %rdx
    popq %rbx
    popq %rax
    subq %rax, %rdx
    pushq %rdx
    movl $1, %eax                # write(3, %rsp, 8)
    movl $3, %edi
    movq %rsp, %rsi
    movl $8, %edx
    syscall
    popq %rdx
    movq %rbx, %rax
.endif
.endm

.section .text
.globl once_main
once_main:
    xorl %r14d, %r14d            # the 2-word free list (empty at entry; the loop does not rely on it)
    xorl %r13d, %r13d
    TSC_START
    movq $LIST_N, %rcx           # the state: n ...
    xorl %eax, %eax              # ... and acc = In (inl unit), the null pointer
.ifdef TOPTEST
1:  testq %rcx, %rcx             # step's case: fst p == 0
    jz 2f                        # inl: stop
    ALLOC2 %rdx                  # inr: next — In (inr (n, acc)), written in the loop
    movq %rcx, (%rdx)
    movq %rax, 8(%rdx)
    movq %rdx, %rax
    decq %rcx                    # fst p - 1
    jmp 1b                       # back to the head
.else
    testq %rcx, %rcx             # the first round's case
    jz 2f
.ifdef SPLITFL
1:  testq %r14, %r14             # the free list empty: the rest bump-only
    jz 3f
    movq %r14, %rdx
    movq 8(%rdx), %r14
    movq %rcx, (%rdx)
    movq %rax, 8(%rdx)
    movq %rdx, %rax
    decq %rcx
    jnz 1b
    jmp 2f
3:  BUMP2 %rdx
    movq %rcx, (%rdx)
    movq %rax, 8(%rdx)
    movq %rdx, %rax
    decq %rcx                    # the flags: the next round's case
    jnz 3b
.else
1:  ALLOC2 %rdx
    movq %rcx, (%rdx)
    movq %rax, 8(%rdx)
    movq %rdx, %rax
    decq %rcx                    # the flags: the next round's case
    jnz 1b                       # inr: the head again
.endif
.endif
2:  TSC_STOP                     # inl: stop p = run (snd p) % 256, then exit
    movq %rax, %rdi
    call sumL
    movq %rax, %rdi
    andl $255, %edi
    call once_15Interpretations_5Linux_8Syscalls_4exit
