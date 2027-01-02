# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# tree-flatten (function carrier, fused: reverse in-order consing onto acc): a worklist of nodes down the right spine; owned frees each node. The list: null nil, 2-word cells.
.include "tree-common.s"
.ifdef CHAIN
# CHAIN: the nodes whose right child is walked are pushed over a 0. (Measured 2026-12-16: the waiting nodes linked
# through their own R word instead of pushed is 5-19 % slower at depths 2-16, so the stack stays.)
run:
    movq %rdi, %rbx
    xorl %esi, %esi
    SCHK
    pushq $0
1:  testq %rdi, %rdi
    jz 3f
2:  SCHK
    pushq %rdi
    movq R(%rdi), %rdi
    testq %rdi, %rdi
    jnz 2b
3:  popq %rdi
    testq %rdi, %rdi
    jz 4f
    ALLOC2 %rdx
    movq V(%rdi), %rax
    movq %rax, (%rdx)
    movq %rsi, 8(%rdx)
    movq %rdx, %rsi
    movq L(%rdi), %rax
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
.else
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
.endif
