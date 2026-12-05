# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-general, chunked: chunk links reversed going down; coming back each chunk from e-1 down to s, r = (r*r + v) % 1009; owned splices the reversed chain, borrowed restores the links.
.include "chunk-common.s"
run:
    movq %rdi, %rbx
    xorl %esi, %esi
    testq %rdi, %rdi
    jz 2f
1:  movq (%rdi), %rdx
    movq %rsi, (%rdi)
    movq %rdi, %rsi
    movq %rdx, %rdi
    testq %rdi, %rdi
    jnz 1b
2:  xorl %ecx, %ecx              # r
    xorl %edi, %edi              # (borrowed) the link to restore
    movq %rsi, %r12              # (owned) the reversed chain's first chunk
    testq %rsi, %rsi
    jz 4f
3:  movl 8(%rsi), %r9d
    movl 12(%rsi), %r10d
    cmpl %r9d, %r10d
    jbe 5f
6:  decl %r10d
    imulq %rcx, %rcx
    addq 16(%rsi,%r10,8), %rcx
    MOD1009 %rcx
    cmpl %r9d, %r10d
    ja 6b
5:  movq (%rsi), %r8
.ifdef OWNED
    movq %rsi, %r13
.else
    movq %rdi, (%rsi)
    movq %rsi, %rdi
.endif
    movq %r8, %rsi
    testq %rsi, %rsi
    jnz 3b
4:  movq %rcx, %rax
.ifdef OWNED
    testq %r12, %r12
    jz 7f
    SPLICEC %r12, %r13
7:  ret
.else
    BTAIL
.endif
