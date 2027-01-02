# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# tree-general ((a*a + v + 3b) % 1009, post-order): leaf-skipping recursion; owned frees each node.
.include "tree-common.s"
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
.ifdef CHAIN
# CHAIN: the recursion, one word pushed across each call: the node across its first child's, its part `a * a + v`
# across its second's. The room for a node's two words is asked once, where it is entered. (Measured 2026-12-16: the
# same over pushed words with no call, a flag telling the two returns apart, is 50 % slower owned, 20 % borrowed.)
gen:
    SCHK
    pushq %rdi
    movq L(%rdi), %rdi
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 1f
    call gen
1:  popq %rdi
    imulq %rax, %rax
    addq V(%rdi), %rax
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
    leaq (%rax,%rax,2), %rdx
    addq %rdx, %rcx
    MOD1009 %rcx
    movq %rcx, %rax
    ret
.else
gen:
    pushq %rbx
    pushq %rbp
    SCHK
    movq %rdi, %rbx
    movq (%rdi), %rdi
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 1f
    call gen
1:  imulq %rax, %rax
    addq 8(%rbx), %rax
    movq %rax, %rbp              # a*a + v
    movq 16(%rbx), %rdi
.ifdef OWNED
    FREE3 %rbx
.endif
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 2f
    call gen
2:  leaq (%rax,%rax,2), %rcx
    addq %rbp, %rcx
    MOD1009 %rcx
    movq %rcx, %rax
    popq %rbp
    popq %rbx
    ret
.endif
