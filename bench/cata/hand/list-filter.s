# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-filter (store or pass through; keeps multiples of 3): destination passing, the hole
# left open over a dropped element. Owned: kept cells relinked in place, dropped ones freed.
# Borrowed: a fresh cell per kept element.
.include "list-common.s"
# ZF <- v % 3 == 0 (clobbers %rax %rdx %r10)
.macro DIV3 v
    movabsq $6148914691236517206, %rax
    imulq \v
    movq \v, %r10
    sarq $63, %r10
    subq %r10, %rdx
    leaq (%rdx,%rdx,2), %rdx
    cmpq %rdx, \v
.endm
run:
    movq %rdi, %rbx
    subq $8, %rsp
    movq %rsp, %r9               # the hole
    testq %rdi, %rdi
    jz 3f
1:  movq (%rdi), %r8
    DIV3 %r8
    movq 8(%rdi), %rsi
    jne 2f
.ifdef OWNED
    movq %rdi, (%r9)
    leaq 8(%rdi), %r9
    movq %rsi, %rdi
    testq %rdi, %rdi
    jnz 1b
    jmp 3f
2:  FREE2 %rdi
.else
    ALLOC2 %rcx
    movq %r8, (%rcx)
    movq %rcx, (%r9)
    leaq 8(%rcx), %r9
2:
.endif
    movq %rsi, %rdi
    testq %rdi, %rdi
    jnz 1b
3:  movq $0, (%r9)
    popq %rdi
.ifdef OWNED
    jmp chk
.else
    call chk
    movq %rax, %rbp
    movq %rbx, %rdi
    call sumL
    imulq $1000, %rax, %rax
    addq %rbp, %rax
    ret
.endif
