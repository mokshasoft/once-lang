# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-foldl, chunked: acc = (acc*acc + v) % 1009 forward over each chunk's v[s..e); owned splices the list away.
.include "chunk-common.s"
run:
    movq %rdi, %rbx
    xorl %ecx, %ecx
    testq %rdi, %rdi
    jz 2f
1:  movl 8(%rdi), %r9d
    movl 12(%rdi), %r10d
    cmpl %r10d, %r9d
    jae 5f
6:  imulq %rcx, %rcx
    addq 16(%rdi,%r9,8), %rcx
    MOD1009 %rcx
    incl %r9d
    cmpl %r10d, %r9d
    jb 6b
5:  movq %rdi, %rsi
    movq (%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
2:  movq %rcx, %rax
.ifdef OWNED
    testq %rbx, %rbx
    jz 7f
    SPLICEC %rbx, %rsi
7:  ret
.else
    BTAIL
.endif
