# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/cata/hand/fused-common.s — the FUSED lower bound (README "Fused"): the main's `ana`
# ([1 .. N]) and the row's cata meet, so no cell exists: `run` computes the answer from the
# counter alone. Not a layout: a transformation, possible where a producer meets its consumer.
.extern once_15Interpretations_5Linux_8Syscalls_4exit
.include "timing.s"

.macro MOD1009 x
    movabsq $-9086255505087856445, %rax
    imulq \x
    leaq (%rdx,\x), %rax
    movq \x, %rdx
    sarq $63, %rdx
    sarq $9, %rax
    subq %rdx, %rax
    imulq $1009, %rax, %rdx
    subq %rdx, \x
.endm

# the affine checksum, forward: %rax += v * %rcx (the power), %rcx *= 31 (shl/sub; clobbers %r8)
.macro AFF v
    movq \v, %r8
    imulq %rcx, %r8
    addq %r8, %rax
    movq %rcx, %r8
    shlq $5, %rcx
    subq %r8, %rcx
.endm

# the borrowed tail: %rax += 1000 * (1 + .. + N), the sum taken by a loop like the list's
.macro BTAIL
    movq %rax, %rbp
    xorl %eax, %eax
    movq $LIST_N, %rcx
    testq %rcx, %rcx
    jz 81f
80: addq %rcx, %rax
    decq %rcx
    jnz 80b
81: imulq $1000, %rax, %rax
    addq %rbp, %rax
    ret
.endm

.section .text
.globl once_main
once_main:
    CALL_RUN
    movq %rax, %rdi
    andl $255, %edi
    call once_15Interpretations_5Linux_8Syscalls_4exit
