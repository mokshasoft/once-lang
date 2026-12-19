# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# tree-height (max+1, rewritten to the deepest leaf's depth): a worklist of (node, depth), no
# pending results. Only a non-null right child is pushed: a null one's leaf (depth d) never sets
# the maximum (the left leaf is as deep, or the left subtree deeper). Bottom-tested loop.
.include "tree-common.s"
.ifdef CHAIN
# CHAIN: freeT's walk (tree-common.s), the depth pushed under each child that waits: max(l, r) + 1 from the leaves is
# the greatest depth on the way down. The greatest so far is asked where a path ends (a null first child).
# Owned, the nodes are linked as they are met and handed to the free list once.
.macro HEIGHT own
    xorl %eax, %eax              # best
    testq %rdi, %rdi
    jz 4f
.if \own
    SCHK
    pushq %rdi                   # the root: the chain's last cell
    xorl %esi, %esi              # the node met before
.endif
    xorl %ecx, %ecx              # depth
    SCHK
    pushq $0
1:  incq %rcx
    movq R(%rdi), %rdx
    testq %rdx, %rdx
    jz 2f
    SCHK
    pushq %rcx
    SCHK
    pushq %rdx
2:
.if \own
    movq %rsi, (%rdi)
    movq %rdi, %rsi
.endif
    movq L(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
    cmpq %rcx, %rax
    jge 3f
    movq %rcx, %rax
3:  popq %rdi
    testq %rdi, %rdi
    jz 5f
    popq %rcx
    jmp 1b
5:
.if \own
    popq %r8
    movq %r14, (%r8)
    movq %rsi, %r14
.endif
4:
.endm
run:
.ifdef OWNED
    HEIGHT 1
    ret
.else
    movq %rdi, %rbx
    HEIGHT 0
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
.endif
