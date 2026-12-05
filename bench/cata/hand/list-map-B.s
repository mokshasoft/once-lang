# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# Hand-written ideal x86_64 for bench/cata list-map, variant B:
# IDEAL LAYOUT: nil the null pointer, a cons cell 2 words (payload, link), no tag.
# Code as variant A. -DOWNED: in place; else borrowed (destination passing).
# Registers: %r15 heap bump, %r14 free-list head for 2-word cells.

.extern once_exhausted
.extern once_15Interpretations_5Linux_8Syscalls_4exit

.macro ALLOC2 dst
    movq %r14, \dst
    testq \dst, \dst
    jz 91f
    movq (\dst), %r14
    jmp 92f
91: leaq 16(%r15), %r11
    cmpq %rsp, %r11
    ja once_exhausted
    movq %r15, \dst
    movq %r11, %r15
92:
.endm

.macro FREE2 c
    movq %r14, (\c)
    movq \c, %r14
.endm

.section .text
.globl once_main
once_main:
    xorl %r14d, %r14d
    # ---- build [1..N] ----
    xorl %eax, %eax
    movq $LIST_N, %rcx
1:  ALLOC2 %rdx
    movq %rcx, 0(%rdx)
    movq %rax, 8(%rdx)
    movq %rdx, %rax
    decq %rcx
    jnz 1b

.ifdef OWNED
    # ---- map, owned: in place ----
    movq %rax, %rdx
    testq %rdx, %rdx
    jz 3f
2:  movq (%rdx), %r8
    leaq 1(%r8,%r8,2), %r8
    movq %r8, (%rdx)
    movq 8(%rdx), %rdx
    testq %rdx, %rdx
    jnz 2b
3:  movq %rax, %rdi
    call chk
    movq %rax, %rdi
.else
    # ---- map, borrowed: destination passing ----
    movq %rax, %rbx
    subq $8, %rsp
    movq %rsp, %r9
    movq %rax, %rsi
    testq %rsi, %rsi
    jz 3f
2:  ALLOC2 %rdx
    movq (%rsi), %r8
    leaq 1(%r8,%r8,2), %r8
    movq %r8, (%rdx)
    movq %rdx, (%r9)
    leaq 8(%rdx), %r9
    movq 8(%rsi), %rsi
    testq %rsi, %rsi
    jnz 2b
3:  movq $0, (%r9)
    popq %rdi
    call chk
    movq %rax, %rbp
    # ---- sumL xs: consume ----
    xorl %eax, %eax
    movq %rbx, %rdx
    testq %rdx, %rdx
    jz 5f
4:  addq (%rdx), %rax
    movq 8(%rdx), %rsi
    FREE2 %rdx
    movq %rsi, %rdx
    testq %rdx, %rdx
    jnz 4b
5:  imulq $1000, %rax, %rax
    leaq (%rbp,%rax), %rdi
.endif
    andl $255, %edi
    call once_15Interpretations_5Linux_8Syscalls_4exit

# ---- chkL: consume; links reversed going down, folded and freed coming back ----
chk:
    xorl %esi, %esi
    testq %rdi, %rdi
    jz 2f
1:  movq 8(%rdi), %rdx
    movq %rsi, 8(%rdi)
    movq %rdi, %rsi
    movq %rdx, %rdi
    testq %rdi, %rdi
    jnz 1b
2:  xorl %eax, %eax
    testq %rsi, %rsi
    jz 4f
3:  imulq $31, %rax, %rax
    addq (%rsi), %rax
    movq 8(%rsi), %rdx
    FREE2 %rsi
    movq %rdx, %rsi
    testq %rsi, %rsi
    jnz 3b
4:  ret
