# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# tree-mirror (store, children swapped): owned swaps the links in place; borrowed destination passing with the holes swapped.
.include "tree-common.s"
run:
.ifdef OWNED
    movq %rdi, %rbx
    movq %rsp, %r8
    testq %rdi, %rdi
    jz 3f
1:  movq (%rdi), %rsi
    movq 16(%rdi), %rdx
    movq %rdx, (%rdi)
    movq %rsi, 16(%rdi)
    testq %rsi, %rsi
    jz 2f
    pushq %rsi
    SCHK
2:  movq %rdx, %rdi
    testq %rdi, %rdi
    jnz 1b
3:  cmpq %r8, %rsp
    je 4f
    popq %rdi
    jmp 1b
4:  movq %rbx, %rdi
    jmp chkR
.else
    movq %rdi, %rbx
    subq $8, %rsp
    movq %rsp, %r9
    movq %rsp, %r12
1:  testq %rdi, %rdi
    jz 3f
0:    ALLOC3 %rdx
    movq 8(%rdi), %rax
    movq %rax, 8(%rdx)
    movq %rdx, (%r9)
    movq 16(%rdi), %rax          # source right -> new left
    testq %rax, %rax
    jz 2f
    pushq %rax
    pushq %rdx                   # hole: the new node's left (offset 0)
    SCHK
    jmp 5f
2:  movq $0, (%rdx)
5:  leaq 16(%rdx), %r9           # source left -> new right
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
