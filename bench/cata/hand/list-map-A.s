# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# Hand-written ideal x86_64 for bench/cata list-map, variant A:
# TODAY'S CELL LAYOUT (3 words: tag, payload, link; nil a cell with tag 0),
# ideal code: loops, registers, inlined free-list alloc/free.
# Build with -DOWNED (in place) or without (borrowed: destination passing).
#
# Registers: %r15 heap bump (from _start), %r14 free-list head for 3-word cells.
# Runtime: Host.Linux.o (_start, once_exhausted), Syscalls.o (exit).

.extern once_exhausted
.extern once_15Interpretations_5Linux_8Syscalls_4exit

# dst <- a 3-word cell (free list first, else bump with the room check)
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

# free a 3-word cell
.macro FREE3 c
    movq %r14, (\c)
    movq \c, %r14
.endm

.section .text
.globl once_main
once_main:
    xorl %r14d, %r14d

    # ---- build [1..N]: ana, consing N first onto nil ----
    ALLOC3 %rax
    movq $0, (%rax)
    movq $LIST_N, %rcx
1:  ALLOC3 %rdx
    movq $1, (%rdx)
    movq %rcx, 8(%rdx)
    movq %rax, 16(%rdx)
    movq %rdx, %rax
    decq %rcx
    jnz 1b
    # %rax = xs

.ifdef OWNED
    # ---- map, owned: in place (the algebra rebuilds the same layer) ----
    movq %rax, %rdx
    cmpq $0, (%rdx)
    je 3f
2:  movq 8(%rdx), %r8
    leaq 1(%r8,%r8,2), %r8
    movq %r8, 8(%rdx)
    movq 16(%rdx), %rdx
    cmpq $0, (%rdx)
    jne 2b
3:  movq %rax, %rdi
    call chk
    movq %rax, %rdi
.else
    # ---- map, borrowed: destination passing, a fresh cell per element ----
    movq %rax, %rbx              # xs, kept for sumL
    subq $8, %rsp                # the head's hole
    movq %rsp, %r9               # %r9: the hole
    movq %rax, %rsi              # %rsi: the source
    cmpq $0, (%rsi)
    je 3f
2:  ALLOC3 %rdx
    movq $1, (%rdx)
    movq 8(%rsi), %r8
    leaq 1(%r8,%r8,2), %r8
    movq %r8, 8(%rdx)
    movq %rdx, (%r9)
    leaq 16(%rdx), %r9
    movq 16(%rsi), %rsi
    cmpq $0, (%rsi)
    jne 2b
3:  ALLOC3 %rdx
    movq $0, (%rdx)
    movq %rdx, (%r9)
    popq %rdi                    # the mapped list
    call chk
    movq %rax, %rbp              # chk result
    # ---- sumL xs: consume front to back ----
    xorl %eax, %eax
    movq %rbx, %rdx
    cmpq $0, (%rdx)
    je 5f
4:  addq 8(%rdx), %rax
    movq 16(%rdx), %rsi
    FREE3 %rdx
    movq %rsi, %rdx
    cmpq $0, (%rdx)
    jne 4b
5:  FREE3 %rdx
    imulq $1000, %rax, %rax
    leaq (%rbp,%rax), %rdi
.endif
    andl $255, %edi              # mod 256 (the exit status's byte either way)
    call once_15Interpretations_5Linux_8Syscalls_4exit

# ---- chkL: consume, r = r*31 + v from the end; links reversed on the way down ----
# in: %rdi list; out: %rax
chk:
    xorl %esi, %esi              # prev
    cmpq $0, (%rdi)
    je 2f
1:  movq 16(%rdi), %rdx          # next
    movq %rsi, 16(%rdi)          # link := prev
    movq %rdi, %rsi
    movq %rdx, %rdi
    cmpq $0, (%rdi)
    jne 1b
2:  FREE3 %rdi                   # the nil cell
    xorl %eax, %eax
    testq %rsi, %rsi
    jz 4f
3:  imulq $31, %rax, %rax
    addq 8(%rsi), %rax
    movq 16(%rsi), %rdx
    FREE3 %rsi
    movq %rdx, %rsi
    testq %rsi, %rsi
    jnz 3b
4:  ret
