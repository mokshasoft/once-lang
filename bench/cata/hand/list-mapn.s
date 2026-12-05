# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/cata/hand/list-mapn.s — a layer that SHRINKS (README "The fit axis"): owned
# map (a, b) -> a + b, List (Int * Int) -> List Int, over [(i, 2i)], i = 1 .. N; then chkL
# (affine, forward). Input cells [a | b | next] (3 words), output cells [v | next] (2 words).
#   REUSE=1:  each 3-word cell rewritten in place as an output cell [v | next | (unused)]: no
#             alloc, no free, one word wasted per element; the output's cells stay 3-word blocks,
#             so chkL frees them to the 3-word list (the compiler must know their block size).
#   default:  a 2-word cell allocated per element, the 3-word one freed (to be reused).
#   SPLICE=1: (with default) the consumed input spliced onto its free list at the end instead.
# Registers: %r15 bump, %r14 the 2-word free list, %r13 the 3-word one.
.extern once_exhausted
.extern once_15Interpretations_5Linux_8Syscalls_4exit
.include "timing.s"
.macro ALLOCW dst, fl, bytes
    movq \fl, \dst
    testq \dst, \dst
    jz 91f
    movq (\dst), \fl
    jmp 92f
91: leaq \bytes(%r15), %r11
    cmpq %rsp, %r11
    ja once_exhausted
    movq %r15, \dst
    movq %r11, %r15
92:
.endm
.section .text
.globl once_main
once_main:
    xorl %r14d, %r14d
    xorl %r13d, %r13d
    xorl %eax, %eax              # build [(i, 2i)], consing i = N first
    movq $LIST_N, %rcx
    testq %rcx, %rcx
    jz 2f
1:  ALLOCW %rdx, %r13, 24
    movq %rcx, (%rdx)
    leaq (%rcx,%rcx), %rsi
    movq %rsi, 8(%rdx)
    movq %rax, 16(%rdx)
    movq %rdx, %rax
    decq %rcx
    jnz 1b
2:  movq %rax, %rdi
    CALL_RUN
    movq %rax, %rdi
    andl $255, %edi
    call once_15Interpretations_5Linux_8Syscalls_4exit

run:
.ifdef REUSE
    movq %rdi, %rbx
    testq %rdi, %rdi
    jz 3f
1:  movq (%rdi), %rax
    addq 8(%rdi), %rax
    movq 16(%rdi), %rsi
    movq %rax, (%rdi)
    movq %rsi, 8(%rdi)           # the output link at the output's offset
    movq %rsi, %rdi
    testq %rdi, %rdi
    jnz 1b
3:  movq %rbx, %rdi
    movq $24, %r10               # chk frees to the 3-word list
    jmp chk
.else
    movq %rdi, %rbx
    subq $8, %rsp
    movq %rsp, %r9               # the hole
    testq %rdi, %rdi
    jz 3f
1:  ALLOCW %rdx, %r14, 16
    movq (%rdi), %rax
    addq 8(%rdi), %rax
    movq %rax, (%rdx)
    movq %rdx, (%r9)
    leaq 8(%rdx), %r9
    movq 16(%rdi), %rsi
.ifdef SPLICE
    movq %rdi, %r10
.else
    movq %r13, (%rdi)
    movq %rdi, %r13
.endif
    movq %rsi, %rdi
    testq %rdi, %rdi
    jnz 1b
.ifdef SPLICE
    movq %r13, 16(%r10)          # the input spliced: in this mode the 3-word class links its free
                                 # list through 16, the pair cell's link (no 3-word cell is made after)
    movq %rbx, %r13
.endif
3:  movq $0, (%r9)
    popq %rdi
    movq $16, %r10
    jmp chk
.endif

# chkL, affine forward; each cell freed to the list of its block size (%r10 = 16 or 24)
chk:
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 2f
    movl $1, %ecx
1:  movq (%rdi), %rdx
    imulq %rcx, %rdx
    addq %rdx, %rax
    movq %rcx, %rdx
    shlq $5, %rcx
    subq %rdx, %rcx
    movq 8(%rdi), %rsi
    cmpq $16, %r10
    jne 3f
    movq %r14, (%rdi)
    movq %rdi, %r14
    jmp 4f
3:  movq %r13, (%rdi)
    movq %rdi, %r13
4:  movq %rsi, %rdi
    testq %rdi, %rdi
    jnz 1b
2:  ret
