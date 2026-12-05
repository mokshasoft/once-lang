# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/cata/hand/list-common.s — the shared half of the hand-written list rows, IDEAL LAYOUT
# (variant B): nil the null pointer, a cons cell 2 words (payload at 0, link at 8), no tag.
# A row file includes this and defines `run` (in: %rdi the list [1..N]; out: %rax).
#
# Registers: %r15 heap bump, %r14 the 2-word free list. The helpers below clobber
# %rax %rcx %rdx %rsi %rdi %r8 %r9 %r10 %r11; `run` may keep values in %rbx %rbp %r12 %r13.

.extern once_exhausted
.extern once_15Interpretations_5Linux_8Syscalls_4exit

# dst <- a 2-word cell: the free list's head, else the bump with the room check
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

# x <- x % 1009 (gcc's reciprocal; clobbers %rax %rdx)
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
    call build
    movq %rax, %rdi
    call run
    movq %rax, %rdi
    andl $255, %edi
    call once_15Interpretations_5Linux_8Syscalls_4exit

# [1 .. N]: N consed first onto nil (the main's `ana` server loop, fused)
build:
    xorl %eax, %eax
    movq $LIST_N, %rcx
1:  ALLOC2 %rdx
    movq %rcx, (%rdx)
    movq %rax, 8(%rdx)
    movq %rdx, %rax
    decq %rcx
    jnz 1b
    ret

# sumL, owned: front to back, each cell freed
sumL:
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 2f
1:  addq (%rdi), %rax
    movq 8(%rdi), %rsi
    FREE2 %rdi
    movq %rsi, %rdi
    testq %rdi, %rdi
    jnz 1b
2:  ret

# sumL, borrowed: read only
sumB:
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 2f
1:  addq (%rdi), %rax
    movq 8(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
2:  ret

# the list dropped: every cell freed
freeL:
    testq %rdi, %rdi
    jz 2f
1:  movq 8(%rdi), %rsi
    FREE2 %rdi
    movq %rsi, %rdi
    testq %rdi, %rdi
    jnz 1b
2:  ret

# chkL, owned: r = r*31 + v from the end — links reversed going down, folded and freed coming back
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
