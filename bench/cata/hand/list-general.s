# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-general (r = (r*r + v) % 1009 from the end; neither associative nor affine): links
# reversed going down; coming back the fold, and owned splices the reversed chain whole at the end while borrowed
# restores its link. No stack, no extra memory.
.include "list-common.s"
run:
    movq %rdi, %rbx
    xorl %esi, %esi              # prev
    testq %rdi, %rdi
    jz 2f
1:  movq 8(%rdi), %rdx
    movq %rsi, 8(%rdi)
    movq %rdi, %rsi
    movq %rdx, %rdi
    testq %rdi, %rdi
    jnz 1b
2:  xorl %ecx, %ecx              # r
    xorl %edi, %edi              # (borrowed) the link to restore
    xorl %r9d, %r9d
    testq %rsi, %rsi
    jz 4f
    movq %rsi, %r9               # (owned) the reversed chain's first cell
3:  imulq %rcx, %rcx
    addq (%rsi), %rcx
    MOD1009 %rcx
    movq 8(%rsi), %r8
.ifdef OWNED
    movq %rsi, %r10              # its last so far
.else
    movq %rdi, 8(%rsi)
    movq %rsi, %rdi
.endif
    movq %r8, %rsi
    testq %rsi, %rsi
    jnz 3b
4:
.ifdef OWNED
    testq %r9, %r9
    jz 5f
    SPLICE2 %r9, %r10
5:  movq %rcx, %rax
    ret
.else
    movq %rcx, %rbp
    movq %rbx, %rdi
    call sumL
    imulq $1000, %rax, %rax
    addq %rbp, %rax
    ret
.endif
