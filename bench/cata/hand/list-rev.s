# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-rev (function carrier building cells, fused): owned rewires the links in place
# (0 alloc); borrowed conses a fresh cell per element onto the accumulator.
.include "list-common.s"
run:
    movq %rdi, %rbx
    xorl %esi, %esi              # acc
    testq %rdi, %rdi
    jz 2f
.ifdef OWNED
1:  movq 8(%rdi), %rdx
    movq %rsi, 8(%rdi)
    movq %rdi, %rsi
    movq %rdx, %rdi
    testq %rdi, %rdi
    jnz 1b
2:  movq %rsi, %rdi
    jmp chk
.else
1:  ALLOC2 %rdx
    movq (%rdi), %r8
    movq %r8, (%rdx)
    movq %rsi, 8(%rdx)
    movq %rdx, %rsi
    movq 8(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
2:  movq %rsi, %rdi
    call chk
    movq %rax, %rbp
    movq %rbx, %rdi
    call sumL
    imulq $1000, %rax, %rax
    addq %rbp, %rax
    ret
.endif
