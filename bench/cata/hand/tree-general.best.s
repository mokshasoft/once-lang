# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# tree-general, the BEST form (D822, the arm's hand loop for A; build with --defsym CHAIN=1 [OWNED=1] TREE_D=n) (CHAIN layout; Once's convention: node in %rsi, answer in %rcx).
# A child tested in memory; a null child's answer folded into the expression (no zero, no jump around it);
# the node kept in its argument register; the free straight from %r14.
.include "tree-common.s"
run:
    movq %rdi, %rbx
    xorl %ecx, %ecx
    testq %rdi, %rdi
    jz 9f
    movq %rdi, %rsi
    call gen
9:  movq %rcx, %rax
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
    leaq 16(%r15), %r11
    cmpq %rsp, %r11
    ja once_exhausted
    cmpq $0, L(%rsi)
    je 5f
    pushq %rsi
    movq L(%rsi), %rsi
    call gen
    popq %rsi
    imulq %rcx, %rcx
    addq V(%rsi), %rcx
1:
.ifdef OWNED
    movq R(%rsi), %rax
    movq %r14, (%rsi)
    movq %rsi, %r14
    testq %rax, %rax
    je 3f
    pushq %rcx
    movq %rax, %rsi
.else
    cmpq $0, R(%rsi)
    je 3f
    pushq %rcx
    movq R(%rsi), %rsi
.endif
    call gen
    popq %rdx
    leaq (%rcx,%rcx,2), %rcx
    addq %rdx, %rcx
3:  MOD1009 %rcx
    ret
5:  movq V(%rsi), %rcx
    jmp 1b
