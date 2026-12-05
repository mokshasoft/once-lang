# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-rev, chunked: owned mirrors each chunk in place (v[i] <-> v[K-1-i]; s, e <- K-e, K-s) and reverses the chunk links: 0 alloc; borrowed conses each element onto the accumulator's head chunk, filled backward.
.include "chunk-common.s"
run:
    movq %rdi, %rbx
    xorl %esi, %esi              # the result so far
    testq %rdi, %rdi
    jz 2f
.ifdef OWNED
1:  .set i, 0
    .rept K / 2
    movq 16+8*i(%rdi), %rax
    movq 16+8*(K-1-i)(%rdi), %rdx
    movq %rdx, 16+8*i(%rdi)
    movq %rax, 16+8*(K-1-i)(%rdi)
    .set i, i + 1
    .endr
    movl $K, %ecx
    subl 12(%rdi), %ecx          # s' = K - e
    movl $K, %r8d
    subl 8(%rdi), %r8d           # e' = K - s
    movl %ecx, 8(%rdi)
    movl %r8d, 12(%rdi)
    movq (%rdi), %rdx
    movq %rsi, (%rdi)
    movq %rdi, %rsi
    movq %rdx, %rdi
    testq %rdi, %rdi
    jnz 1b
2:  movq %rsi, %rdi
    jmp chk
.else
1:  movl 8(%rdi), %r9d
    movl 12(%rdi), %r10d
    cmpl %r10d, %r9d
    jae 5f
6:  movq 16(%rdi,%r9,8), %rcx
    testq %rsi, %rsi
    jz 7f
    movl 8(%rsi), %edx
    testl %edx, %edx
    jz 7f
    decl %edx
    movl %edx, 8(%rsi)
    movq %rcx, 16(%rsi,%rdx,8)
    jmp 8f
7:  ALLOCC %rax
    movq %rsi, (%rax)
    movl $K-1, 8(%rax)
    movl $K, 12(%rax)
    movq %rcx, 16+8*(K-1)(%rax)
    movq %rax, %rsi
8:  incl %r9d
    cmpl %r10d, %r9d
    jb 6b
5:  movq (%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
2:  movq %rsi, %rdi
    call chk
    BTAIL
.endif
