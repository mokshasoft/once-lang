# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/cata/hand/hylo-sum.s — the `ana` row fused with its consumer (a hylomorphism), x86_64:
# build.s's program (list.main.once's build loop, then `stop`'s sumL), with no list built.
#
#   step p = case (next p) (stop p) (fst p == 0)       -- inl: stop, inr: next
#   next p = inr (fst p - 1, In (inr (fst p, snd p)))
#   stop p = inl (sumL (snd p) % 256)
#
# The accumulator acc is used only by `In (inr (n, acc))` in the loop and by sumL at the end, and
# sumL is a fold: sumL (In (inr (n, acc))) = n + sumL acc, sumL (In (inl unit)) = 0. So the state
# (n, acc) is carried as (n, sumL acc): the cell's write becomes the add, `In (inl unit)` the 0.
# No cell, no allocation, no free. A round: add, dec, jnz (3; the case rotated to the bottom as
# build.s's default). UNROLL: two rounds an iteration, gcc's shape for the C (lea, sub, jnz:
# 1.5 an element). Exit: sumL [1..N] % 256, as build.s.
# TIMING: the TSC ticks around the loop (the fused ana and fold), to fd 3, as run.sh reads.
.set OWN_MAIN, 1
.include "list-common.s"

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
    TSC_START
    movq $LIST_N, %rcx           # the state: n ...
    xorl %eax, %eax              # ... and sumL acc: sumL (In (inl unit)) = 0
.ifdef UNROLL
    testb $1, %cl                # n odd: one round first, then two rounds an iteration
    jz 3f
    addq %rcx, %rax
    decq %rcx
3:  testq %rcx, %rcx
    jz 2f
1:  leaq -1(%rax,%rcx,2), %rax   # two rounds: + n + (n - 1)
    subq $2, %rcx
    jnz 1b
.else
    testq %rcx, %rcx             # the first round's case
    jz 2f
1:  addq %rcx, %rax              # inr: next — sumL (In (inr (n, acc))) = n + sumL acc
    decq %rcx                    # fst p - 1; the flags: the next round's case
    jnz 1b
.endif
2:  TSC_STOP                     # inl: stop p = (the sum) % 256, then exit
    movq %rax, %rdi
    andl $255, %edi
    call once_15Interpretations_5Linux_8Syscalls_4exit
