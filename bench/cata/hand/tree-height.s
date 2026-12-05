# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# tree-height (max+1, rewritten to the deepest leaf's depth): a worklist of (node, depth), no
# pending results. Only a non-null right child is pushed: a null one's leaf (depth d) never sets
# the maximum (the left leaf is as deep, or the left subtree deeper). Bottom-tested loop.
.include "tree-common.s"
run:
    movq %rdi, %rbx
    movq %rsp, %r8
    xorl %eax, %eax              # best
    xorl %ecx, %ecx              # depth
    testq %rdi, %rdi
    jz 2f
1:  incq %rcx
    movq 16(%rdi), %rsi
    testq %rsi, %rsi
    jz 5f
    pushq %rsi
    pushq %rcx
    SCHK
5:
.ifdef OWNED
    movq (%rdi), %rdx
    FREE3 %rdi
    movq %rdx, %rdi
.else
    movq (%rdi), %rdi
.endif
    testq %rdi, %rdi
    jnz 1b
2:  cmpq %rax, %rcx
    cmovg %rcx, %rax
    cmpq %r8, %rsp
    je 3f
    popq %rcx
    popq %rdi
    jmp 1b
3:
.ifdef OWNED
    ret
.else
    movq %rax, %rbp
    movq %rbx, %rdi
    call sumT
    imulq $1000, %rax, %rax
    addq %rbp, %rax
    ret
.endif
