# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# tree-general, twigs: G(a, v, b) = (a*a + v + 3b) % 1009; a twig is G(0, v, 0) = v % 1009.
.include "twig-common.s"
run:
    movq %rdi, %rbx
    call gchild
.ifdef OWNED
    ret
.else
    BTAIL
.endif
gchild:                          # %rdi a reference -> %rax
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 2f
    testl $1, %edi
    jz gen
    movq -1(%rdi), %rcx
.ifdef OWNED
    FREE1T %rdi
.endif
    MOD1009 %rcx
    movq %rcx, %rax
2:  ret
gen:
    pushq %rbx
    pushq %rbp
    SCHK
    movq %rdi, %rbx
    movq (%rdi), %rdi
    call gchild
    imulq %rax, %rax
    addq 8(%rbx), %rax
    movq %rax, %rbp
    movq 16(%rbx), %rdi
.ifdef OWNED
    FREE3 %rbx
.endif
    call gchild
    leaq (%rax,%rax,2), %rcx
    addq %rbp, %rcx
    MOD1009 %rcx
    movq %rcx, %rax
    popq %rbp
    popq %rbx
    ret
