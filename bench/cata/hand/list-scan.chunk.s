# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-scan, chunked (scanr (+)): two forward passes — the total T, then each element's suffix sum T - (the prefix before it): + has an inverse, so no backward pass. Owned rewrites the payloads in place; borrowed writes new chunks with the same occupancy. Then T + chkL.
.include "chunk-common.s"
run:
    movq %rdi, %rbx
    call sumB                    # T (reads only)
    movq %rax, %r12
    movq %rbx, %rdi
    xorl %ecx, %ecx              # the prefix
.ifndef OWNED
    subq $8, %rsp
    movq %rsp, %r13              # the hole
.endif
    testq %rdi, %rdi
    jz 3f
1:
.ifdef OWNED
    movq %rdi, %r10              # the chunk written: the same one
.else
    ALLOCC %r10
    movq %r10, (%r13)
    movq %r10, %r13
    movq 8(%rdi), %rax
    movq %rax, 8(%r10)
.endif
    movl 8(%rdi), %esi
    movl 12(%rdi), %edx
    cmpl %edx, %esi
    jae 2f
6:  movq 16(%rdi,%rsi,8), %r8
    movq %r12, %r9
    subq %rcx, %r9
    movq %r9, 16(%r10,%rsi,8)
    addq %r8, %rcx
    incl %esi
    cmpl %edx, %esi
    jb 6b
2:  movq (%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
3:
.ifdef OWNED
    movq %rbx, %rdi
.else
    movq $0, (%r13)
    popq %rdi
.endif
    call chk
    addq %r12, %rax
.ifdef OWNED
    ret
.else
    BTAIL
.endif
