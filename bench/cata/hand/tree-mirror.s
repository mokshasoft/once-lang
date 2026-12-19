# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# tree-mirror (store, children swapped): owned swaps the links in place; borrowed destination passing with the holes swapped.
.include "tree-common.s"
.ifdef CHAIN
# CHAIN: freeT's walk (tree-common.s), the children exchanged where the node is met. Borrowed: copyT's loop, the
# child walked first the one whose place in the copy is L, so the one that waits does so in R, the copy's first word.
run:
.ifdef OWNED
    movq %rdi, %rbx
    testq %rdi, %rdi
    jz 4f
    SCHK
    pushq $0
1:  movq R(%rdi), %rsi
    movq L(%rdi), %rdx
    movq %rsi, L(%rdi)
    movq %rdx, R(%rdi)
    testq %rdx, %rdx
    jz 2f
    SCHK
    pushq %rdx
2:  movq %rsi, %rdi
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
    movq %rax, V(%rsi)
    movq L(%rdi), %rax
    movq %rax, R(%rsi)
    testq %rax, %rax
    jz 3f
    SCHK
    pushq %rsi
3:  leaq L(%rsi), %rdx
    movq R(%rdi), %rdi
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
.endif
