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
