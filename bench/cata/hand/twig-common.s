# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/cata/hand/twig-common.s — the shared half of the TWIG tree rows (a layout variant,
# README "Twigs"): a leaf the null pointer; a node whose children are both leaves a 1-word cell
# [v] referred to by its address + 1 (bit 0 set: cells are 8-aligned); any other node 3 words
# (l, v, r). Every child reference is one of the three: 0, twig (odd), node (even, non-zero).
# Registers: %r15 bump, %r14 the 3-word free list, %r13 the 1-word one; `run` may keep %rbx %rbp %r12.

.extern once_exhausted
.extern once_15Interpretations_5Linux_8Syscalls_4exit
.include "timing.s"

.macro ALLOC3 dst
    movq %r14, \dst
    testq \dst, \dst
    jz 91f
    movq (\dst), %r14
    jmp 92f
91: leaq 24(%r15), %r11
    cmpq %rsp, %r11
    ja once_exhausted
    movq %r15, \dst
    movq %r11, %r15
92:
.endm
.macro FREE3 c
    movq %r14, (\c)
    movq \c, %r14
.endm
# dst <- a twig cell's address (untagged)
.macro ALLOC1 dst
    movq %r13, \dst
    testq \dst, \dst
    jz 91f
    movq (\dst), %r13
    jmp 92f
91: leaq 8(%r15), %r11
    cmpq %rsp, %r11
    ja once_exhausted
    movq %r15, \dst
    movq %r11, %r15
92:
.endm
# free the twig referred to by the tagged \t (\t is clobbered: untagged)
.macro FREE1T t
    decq \t
    movq %r13, (\t)
    movq \t, %r13
.endm
.macro SCHK
    cmpq %r15, %rsp
    jb once_exhausted
.endm
.macro MOD1009 x
    movabsq $-9086255505087856445, %rax
    imulq \x
    leaq (%rdx,\x), %rax
    movq \x, %rdx
    sarq $63, %rdx
    sarq $9, %rax
    subq %rdx, %rax
    imulq $1009, %rax, %rdx
    subq %rdx, \x
.endm

.section .text
.globl once_main
once_main:
    xorl %r14d, %r14d
    xorl %r13d, %r13d
    call build
    movq %rax, %rdi
    CALL_RUN
    movq %rax, %rdi
    andl $255, %edi
    call once_15Interpretations_5Linux_8Syscalls_4exit

# grow, as tree-common's; node(a, k, b) is a twig when a and b are both leaves
# mk: %rdi l, %rsi k, %rdx r -> %rax (clobbers %r11)
mk:
    movq %rdi, %rax
    orq %rdx, %rax
    jnz 1f
    ALLOC1 %rax
    movq %rsi, (%rax)
    incq %rax
    ret
1:  ALLOC3 %rax
    movq %rdi, (%rax)
    movq %rsi, 8(%rax)
    movq %rdx, 16(%rax)
    ret

build:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq $TREE_D
    xorl %ebx, %ebx
    xorl %ebp, %ebp
    movl $1, %r12d
    cmpq $0, (%rsp)
    je 2f
1:  movq %rbp, %rdi
    call copyT
    pushq %rax                   # copy b
    movq %rbx, %rdi
    call copyT                   # copy a
    popq %rdi
    leaq (%r12,%r12), %rsi
    movq %rax, %rdx
    call mk                      # node (copy b) 2k (copy a)
    pushq %rax
    movq %rbx, %rdi
    movq %r12, %rsi
    movq %rbp, %rdx
    call mk                      # node a k b
    movq %rax, %rbx
    popq %rbp
    incq %r12
    decq (%rsp)
    jnz 1b
2:  popq %rax
    movq %rbp, %rdi
    call freeT
    movq %rbx, %rax
    popq %r12
    popq %rbp
    popq %rbx
    ret

copyT:
    testq %rdi, %rdi
    jz 3f
    testl $1, %edi
    jz 1f
    movq -1(%rdi), %rsi
    ALLOC1 %rax
    movq %rsi, (%rax)
    incq %rax
    ret
1:  pushq %rbx
    pushq %rbp
    SCHK
    movq %rdi, %rbx
    ALLOC3 %rbp
    movq 8(%rbx), %rax
    movq %rax, 8(%rbp)
    movq (%rbx), %rdi
    call copyT
    movq %rax, (%rbp)
    movq 16(%rbx), %rdi
    call copyT
    movq %rax, 16(%rbp)
    movq %rbp, %rax
    popq %rbp
    popq %rbx
    ret
3:  xorl %eax, %eax
    ret

# pre-order worklists (%r8 the base); a popped or followed reference may be 0, a twig or a node
freeT:
    movq %rsp, %r8
1:  testq %rdi, %rdi
    jz 3f
    testl $1, %edi
    jnz 5f
    movq 16(%rdi), %rsi
    testq %rsi, %rsi
    jz 2f
    pushq %rsi
    SCHK
2:  movq (%rdi), %rdx
    FREE3 %rdi
    movq %rdx, %rdi
    jmp 1b
5:  FREE1T %rdi
3:  cmpq %r8, %rsp
    je 4f
    popq %rdi
    jmp 1b
4:  ret

sumT:
    movq %rsp, %r8
    xorl %eax, %eax
1:  testq %rdi, %rdi
    jz 3f
    testl $1, %edi
    jnz 5f
    addq 8(%rdi), %rax
    movq 16(%rdi), %rsi
    testq %rsi, %rsi
    jz 2f
    pushq %rsi
    SCHK
2:  movq (%rdi), %rdx
    FREE3 %rdi
    movq %rdx, %rdi
    jmp 1b
5:  addq -1(%rdi), %rax
    FREE1T %rdi
3:  cmpq %r8, %rsp
    je 4f
    popq %rdi
    jmp 1b
4:  ret

sumB:
    movq %rsp, %r8
    xorl %eax, %eax
1:  testq %rdi, %rdi
    jz 3f
    testl $1, %edi
    jnz 5f
    addq 8(%rdi), %rax
    movq 16(%rdi), %rsi
    testq %rsi, %rsi
    jz 2f
    pushq %rsi
    SCHK
2:  movq (%rdi), %rdi
    jmp 1b
5:  addq -1(%rdi), %rax
3:  cmpq %r8, %rsp
    je 4f
    popq %rdi
    jmp 1b
4:  ret

# chkT, owned, post-order recursion over node children only; a twig's value is v itself
.macro CHKCHILD
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 98f
    testl $1, %edi
    jz 97f
    movq -1(%rdi), %rax
    FREE1T %rdi
    jmp 98f
97: call chkT
98:
.endm
chkT:
    pushq %rbx
    pushq %rbp
    SCHK
    movq %rdi, %rbx
    movq (%rdi), %rdi
    CHKCHILD
    leaq (%rax,%rax,2), %rbp
    addq 8(%rbx), %rbp
    movq 16(%rbx), %rdi
    FREE3 %rbx
    CHKCHILD
    imulq $7, %rax, %rax
    addq %rbp, %rax
    popq %rbp
    popq %rbx
    ret
chkR:
    CHKCHILD
    ret

.macro BTAIL
    movq %rax, %rbp
    movq %rbx, %rdi
    call sumT
    imulq $1000, %rax, %rax
    addq %rbp, %rax
    ret
.endm
