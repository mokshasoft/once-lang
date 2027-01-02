# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# tree-prune (a node with v%3==0 becomes a leaf; pre-order, the cut subtrees' results unneeded): owned a worklist of links, a cut node's subtrees freed and its link nulled; borrowed destination passing, cut subtrees skipped.
.include "tree-common.s"
.ifdef CHAIN
# CHAIN: a kept node's waiting child is pushed as the address of its link, so a cut one can be nulled there; %rdx
# is the link the node %rdi was read from. A cut node is freed with all below it by freeT's walk in line, over its own 0.
# The root has no link: it is tested before the loop. Borrowed: copyT's loop, the test before a node is copied.
run:
.ifdef OWNED
    movq %rdi, %rbx
    testq %rdi, %rdi
    jz 4f
    SCHK
    pushq $0
    movq V(%rdi), %rcx
    DIV3 %rcx
    jne 2f
    xorl %ebx, %ebx
    call freeT
    popq %rdx
    jmp 4f
1:  movq V(%rdi), %rcx
    DIV3 %rcx
    je 6f
2:  cmpq $0, R(%rdi)
    je 3f
    SCHK
    pushq %rdi                   # (R = 0: the node is its waiting link's address)
3:  leaq L(%rdi), %r9
    movq L(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
5:  popq %r9
    testq %r9, %r9
    jz 4f
    movq (%r9), %rdi
    jmp 1b
6:  movq $0, (%r9)               # cut: its link nulled, the tree below freed
    movq %rdi, %r8
    xorl %ecx, %ecx
    SCHK
    pushq %rcx
7:  movq R(%rdi), %r11
    testq %r11, %r11
    je 8f
    SCHK
    pushq %r11
8:  movq %rcx, (%rdi)
    movq %rdi, %rcx
    movq L(%rdi), %rdi
    testq %rdi, %rdi
    jnz 7b
    popq %rdi
    testq %rdi, %rdi
    jnz 7b
    movq %r14, (%r8)
    movq %rcx, %r14
    jmp 5b
4:  movq %rbx, %rdi
    jmp chkR
.else
    movq %rdi, %rbx
    testq %rdi, %rdi
    jz 5f
    movq V(%rdi), %rcx
    DIV3 %rcx
    je 5f
    ALLOC3 %rsi
    SCHK
    pushq %rsi                   # the root's copy: the result
    SCHK
    pushq $0
    jmp 2f
1:  movq V(%rdi), %rcx
    DIV3 %rcx
    je 7f
    ALLOC3 %rsi
    movq %rsi, (%r9)
2:  movq %rcx, V(%rsi)
    movq R(%rdi), %rax
    movq %rax, R(%rsi)
    testq %rax, %rax
    jz 3f
    SCHK
    pushq %rsi
3:  leaq L(%rsi), %r9
    movq L(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
7:  movq $0, (%r9)
    popq %r9
    testq %r9, %r9
    jz 4f
    movq (%r9), %rdi
    jmp 1b
4:  popq %rax
    jmp 6f
5:  xorl %eax, %eax
6:
    movq %rax, %rdi
    call chkR
    movq %rax, %rbp
    movq %rbx, %rdi
    call sumT
    imulq $1000, %rax, %rax
    addq %rbp, %rax
    ret
.endif
.else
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
.endif
