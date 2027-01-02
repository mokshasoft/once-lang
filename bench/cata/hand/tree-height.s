# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# tree-height (max+1). CHAIN: the fold's order, by recursion (the user's option (b), 2026-12-24). Otherwise the old
# rewrite to the deepest leaf's depth, kept for its numbers: a worklist of (node, depth), no pending results; only a
# non-null right child is pushed. Not the fold's answer over wrapping words.
.include "tree-common.s"
.ifdef CHAIN
# CHAIN (plan 0.159, the user's option (b), 2026-12-24): the fold's own order, max(l, r) + 1 at each node, as
# tree-general.s's recursion: the node pushed across its first child's call, its first answer across its second's;
# the greater by a branch (the VCode has no select). The deepest leaf's depth (the walk below, the old CHAIN) is not
# the fold's answer over wrapping words.
gen:
    SCHK
    pushq %rdi
    movq L(%rdi), %rdi
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 1f
    call gen
1:  popq %rdi
    movq R(%rdi), %rsi
.ifdef OWNED
    FREE3 %rdi
.endif
    pushq %rax
    movq %rsi, %rdi
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 2f
    call gen
2:  popq %rcx
    cmpq %rax, %rcx
    jge 3f
    movq %rax, %rcx
3:  leaq 1(%rcx), %rax
    ret
run:
    movq %rdi, %rbx
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 9f
    call gen
9:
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
