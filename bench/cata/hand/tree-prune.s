# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# tree-prune (a node with v%3==0 becomes a leaf; pre-order, the cut subtrees' results unneeded): owned a worklist of links, a cut node's subtrees freed and its link nulled; borrowed destination passing, cut subtrees skipped.
.include "tree-common.s"
run:
.ifdef OWNED
    subq $8, %rsp
    movq %rdi, (%rsp)
    movq %rsp, %r9               # the hole (a link)
    movq %rsp, %r12
1:  movq (%r9), %rdi
    testq %rdi, %rdi
    jz 3f
    movq 8(%rdi), %rcx
    DIV3 %rcx
    je 6f
    movq 16(%rdi), %rax
    testq %rax, %rax
    jz 2f
    leaq 16(%rdi), %rax
    pushq %rax
    SCHK
2:  movq %rdi, %r9
    jmp 1b
6:  movq $0, (%r9)
    pushq %rdi
    movq (%rdi), %rdi
    call freeT
    movq (%rsp), %rdi
    movq 16(%rdi), %rdi
    call freeT
    popq %rdi
    FREE3 %rdi
3:  cmpq %r12, %rsp
    je 4f
    popq %r9
    jmp 1b
4:  popq %rdi
    jmp chkR
.else
    movq %rdi, %rbx
    subq $8, %rsp
    movq %rsp, %r9
    movq %rsp, %r12
1:  testq %rdi, %rdi
    jz 3f
0:    movq 8(%rdi), %rcx
    DIV3 %rcx
    je 3f
    ALLOC3 %rdx
    movq %rcx, 8(%rdx)
    movq %rdx, (%r9)
    movq 16(%rdi), %rax
    testq %rax, %rax
    jz 2f
    pushq %rax
    leaq 16(%rdx), %rax
    pushq %rax
    SCHK
    jmp 5f
2:  movq $0, 16(%rdx)
5:  movq %rdx, %r9
    movq (%rdi), %rdi
    testq %rdi, %rdi
    jnz 0b
3:  movq $0, (%r9)
    cmpq %r12, %rsp
    je 4f
    popq %r9
    popq %rdi
    jmp 0b
4:  popq %rdi
    call chkR
    movq %rax, %rbp
    movq %rbx, %rdi
    call sumT
    imulq $1000, %rax, %rax
    addq %rbp, %rax
    ret
.endif
