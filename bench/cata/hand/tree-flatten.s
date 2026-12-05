# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# tree-flatten (function carrier, fused: reverse in-order consing onto acc): a worklist of nodes down the right spine; owned frees each node. The list: null nil, 2-word cells.
.include "tree-common.s"
run:
    movq %rdi, %rbx
    movq %rsp, %r12
    xorl %esi, %esi              # acc
1:  testq %rdi, %rdi
    jz 3f
2:  pushq %rdi
    SCHK
    movq 16(%rdi), %rdi
    testq %rdi, %rdi
    jnz 2b
3:  cmpq %r12, %rsp
    je 4f
    popq %rdi
    ALLOC2 %rdx
    movq 8(%rdi), %rax
    movq %rax, (%rdx)
    movq %rsi, 8(%rdx)
    movq %rdx, %rsi
    movq (%rdi), %rax
.ifdef OWNED
    FREE3 %rdi
.endif
    movq %rax, %rdi
    jmp 1b
4:  movq %rsi, %rdi
    call chkL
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
