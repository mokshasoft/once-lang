# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/cata/hand/list-common.s — the shared half of the hand-written list rows, IDEAL LAYOUT
# (variant B): nil the null pointer, a cons cell 2 words (payload at 0, link at 8), no tag.
# A row file includes this and defines `run` (in: %rdi the list [1..N]; out: %rax).
#
# Registers: %r15 heap bump, %r14 the 2-word free list, %r13 the 3-word one (list-mapw's
# pair cells). The helpers below clobber
# %rax %rcx %rdx %rsi %rdi %r8 %r9 %r10 %r11; `run` may keep values in %rbx %rbp %r12 %r13.

.extern once_exhausted
.extern once_15Interpretations_5Linux_8Syscalls_4exit

# dst <- a 2-word cell: the free list's head, else the bump with the room check. The 2-word
# free list links through offset 8, where a cons cell keeps its link: a consumed list is
# already a free chain, freed whole by one splice (SPLICE2) instead of a store per cell.
.macro ALLOC2 dst
    movq %r14, \dst
    testq \dst, \dst
    jz 91f
    movq 8(\dst), %r14
    jmp 92f
91: leaq 16(%r15), %r11
    cmpq %rsp, %r11
    ja once_exhausted
    movq %r15, \dst
    movq %r11, %r15
92:
.endm

.macro FREE2 c
    movq %r14, 8(\c)
    movq \c, %r14
.endm

# the chain first .. last (linked through offset 8, last's link null) onto the free list
.macro SPLICE2 first last
    movq %r14, 8(\last)
    movq \first, %r14
.endm

.macro ALLOC3 dst
    movq %r13, \dst
    testq \dst, \dst
    jz 91f
    movq (\dst), %r13
    jmp 92f
91: leaq 24(%r15), %r11
    cmpq %rsp, %r11
    ja once_exhausted
    movq %r15, \dst
    movq %r11, %r15
92:
.endm

.macro FREE3 c
    movq %r13, (\c)
    movq \c, %r13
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
.ifndef OWN_MAIN                 # build.s: a once_main of its own (the `ana` row)
.globl once_main
once_main:
    xorl %r14d, %r14d
    xorl %r13d, %r13d
    call build
    movq %rax, %rdi
.ifdef TIMING
    pushq %rdi                   # the row alone: TSC ticks around run, written to fd 3
    lfence
    rdtsc
    lfence
    shlq $32, %rdx
    orq %rax, %rdx
    popq %rdi
    pushq %rdx
    call run
    pushq %rax
    rdtscp
    lfence
    shlq $32, %rdx
    orq %rax, %rdx
    popq %rbx                    # the result
    popq %rax
    subq %rax, %rdx
    pushq %rdx
    movl $1, %eax                # write(3, %rsp, 8)
    movl $3, %edi
    movq %rsp, %rsi
    movl $8, %edx
    syscall
    popq %rdx
    movq %rbx, %rax
.else
    call run
.endif
    movq %rax, %rdi
    andl $255, %edi
    call once_15Interpretations_5Linux_8Syscalls_4exit
.endif

# [1 .. N]: N consed first onto nil (the main's `ana` server loop, fused). A bool-* row sets
# BOOL_Z (the monoid's zero, a `Unit + Unit` tag: 0 for and, 1 for or) before the include: its
# list is N Bools, each the unit (1 - BOOL_Z) except element BOOL_AT (1-based; 0 = none), the zero.
.ifdef BOOL_Z
.ifndef BOOL_AT
.set BOOL_AT, 0
.endif
.endif
build:
    xorl %eax, %eax
    movq $LIST_N, %rcx
    testq %rcx, %rcx
    jz 2f
1:  ALLOC2 %rdx
.ifdef BOOL_Z
    movl $(1 - BOOL_Z), %esi
    movl $BOOL_Z, %r8d
    cmpq $BOOL_AT, %rcx
    cmoveq %r8, %rsi
    movq %rsi, (%rdx)
.else
    movq %rcx, (%rdx)
.endif
    movq %rax, 8(%rdx)
    movq %rdx, %rax
    decq %rcx
    jnz 1b
2:  ret

# sumL, owned: front to back; the list, untouched, spliced onto the free list at the end
sumL:
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 2f
    movq %rdi, %rcx
1:  addq (%rdi), %rax
    movq %rdi, %rsi
    movq 8(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
    SPLICE2 %rcx, %rsi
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

# the list dropped: walked to its last cell, spliced whole
freeL:
    testq %rdi, %rdi
    jz 2f
    movq %rdi, %rcx
1:  movq %rdi, %rsi
    movq 8(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
    SPLICE2 %rcx, %rsi
2:  ret

.ifdef AFFINE
# chkL, owned, AFFINE: the algebra r -> r*31 + v is affine in r, so the fold from the end is the
# forward sum of v_i * 31^(i-1): one walk with a running power, no backward pass; the list,
# untouched, spliced away at the end. The power's chain: shl + sub (2 cycles), not imul.
chk:
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 2f
    movl $1, %ecx                # the power
    movq %rdi, %r8
1:  movq (%rdi), %rdx
    imulq %rcx, %rdx
    addq %rdx, %rax
    movq %rcx, %rdx
    shlq $5, %rcx
    subq %rdx, %rcx
    movq %rdi, %rsi
    movq 8(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
    SPLICE2 %r8, %rsi
2:  ret
.else
# chkL, owned: r = r*31 + v from the end — links reversed going down, folded coming back, the
# reversed chain spliced whole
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
    movq %rsi, %rcx              # the reversed chain: last cell first, the old head last
3:  imulq $31, %rax, %rax
    addq (%rsi), %rax
    movq %rsi, %rdx
    movq 8(%rsi), %rsi
    testq %rsi, %rsi
    jnz 3b
    SPLICE2 %rcx, %rdx
4:  ret
.endif
