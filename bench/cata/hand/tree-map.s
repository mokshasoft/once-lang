# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# tree-map (store): owned in place over a worklist (0 alloc/free/copy); borrowed destination passing, (source, hole) pairs for the right.
.include "tree-common.s"
.ifdef CHAIN
# CHAIN: freeT's walk (tree-common.s): the node's word written where the node is met, the waiting child pushed from
# memory. Borrowed: copyT's loop (COPYLOOP), the word written new.
run:
.ifdef OWNED
    movq %rdi, %rbx
    testq %rdi, %rdi
    jz 4f
    SCHK
    pushq $0
1:  movq V(%rdi), %rax
    leaq 1(%rax,%rax,2), %rax
    movq %rax, V(%rdi)
    movq R(%rdi), %r11
    testq %r11, %r11
    je 2f
    SCHK
    pushq %r11
2:  movq L(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
    popq %rdi
    testq %rdi, %rdi
    jnz 1b
4:  movq %rbx, %rdi
    jmp chkR
.else
    movq %rdi, %rbx
    testq %rdi, %rdi
    jz 5f
    ALLOC3 %rsi
    SCHK
    pushq %rsi                   # the root's copy: the result
    SCHK
    pushq $0
    jmp 2f
1:  ALLOC3 %rsi
    movq %rsi, (%rdx)
2:  movq V(%rdi), %rax
    leaq 1(%rax,%rax,2), %rax
    movq %rax, V(%rsi)
    movq R(%rdi), %rax
    movq %rax, R(%rsi)
    testq %rax, %rax
    jz 3f
    SCHK
    pushq %rsi
3:  leaq L(%rsi), %rdx
    movq L(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
    movq %rdi, (%rdx)
    popq %rdx
    testq %rdx, %rdx
    jz 4f
    movq (%rdx), %rdi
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
    movq %rdi, %rbx
    movq %rsp, %r8
    testq %rdi, %rdi
    jz 3f
1:  movq 8(%rdi), %rax
    leaq 1(%rax,%rax,2), %rax
    movq %rax, 8(%rdi)
    movq 16(%rdi), %rsi
    testq %rsi, %rsi
    jz 2f
    pushq %rsi
    SCHK
2:  movq (%rdi), %rdi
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
    movq %rsp, %r9               # the hole
    movq %rsp, %r12              # the base
1:  testq %rdi, %rdi
    jz 3f
0:    ALLOC3 %rdx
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
