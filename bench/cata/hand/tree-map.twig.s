# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# tree-map, twigs: owned in place (a twig's word rewritten); borrowed destination passing, a twig copied as a twig.
.include "twig-common.s"
run:
.ifdef OWNED
    movq %rdi, %rbx
    movq %rsp, %r8
1:  testq %rdi, %rdi
    jz 3f
    testl $1, %edi
    jnz 5f
    movq 8(%rdi), %rax
    leaq 1(%rax,%rax,2), %rax
    movq %rax, 8(%rdi)
    movq 16(%rdi), %rsi
    testq %rsi, %rsi
    jz 2f
    pushq %rsi
    SCHK
2:  movq (%rdi), %rdi
    jmp 1b
5:  movq -1(%rdi), %rax
    leaq 1(%rax,%rax,2), %rax
    movq %rax, -1(%rdi)
3:  cmpq %r8, %rsp
    je 4f
    popq %rdi
    jmp 1b
4:  movq %rbx, %rdi
    jmp chkR
.else
    movq %rdi, %rbx
    subq $8, %rsp
    movq %rsp, %r9               # the hole
    movq %rsp, %r12
1:  testq %rdi, %rdi
    jz 6f
    testl $1, %edi
    jnz 7f
    ALLOC3 %rdx
    movq 8(%rdi), %rax
    leaq 1(%rax,%rax,2), %rax
    movq %rax, 8(%rdx)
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
    jmp 1b
7:  movq -1(%rdi), %rax
    leaq 1(%rax,%rax,2), %rax
    ALLOC1 %rdx
    movq %rax, (%rdx)
    incq %rdx
    movq %rdx, (%r9)
    jmp 3f
6:  movq $0, (%r9)
3:  cmpq %r12, %rsp
    je 4f
    popq %r9
    popq %rdi
    jmp 1b
4:  popq %rdi
    call chkR
    BTAIL
.endif
